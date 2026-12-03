"""Run the FIFO formalization in the Lean 4.8.0 kernel and inspect its axiom reports."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess


ESSENTIAL = {
    "FifoOrder.lean": {"fixedReplay_iff_siblingConditions", "queueRun_iff_layerRun", "layerOrder_of_queueRun",
                       "fifoDecoration_unique", "jumpRow_depth", "binarySplit_correct",
                       "projectComparisons_correct", "fixedReplay_iff_binaryProjection",
                       "treeWord_queue_and_index", "treeWord_replay_iff_projection", "witnessFromOrder_iff"},
    "FifoCounting.lean": {"rankInclusionExclusion", "rankOntoIffDistinct", "groupShufflesQuotient",
                          "groupShufflesDistinct", "memGroupShufflesIff", "fifoCountingFormula"},
    "FifoMarkers.lean": {"all_accepted_strict", "accepted_violation", "summarize_bad"},
    "FifoQueries.lean": {"encode_histogram", "decode_encode", "selectBlock_eq_index"},
    "FifoLower.lean": {"fifo_iff_extension_and_leaf_order", "decode_encode", "encode_decode_of_fifo"},
    "FifoFold.lean": {"tally_table_eq_direct", "accepted_weight_eq_direct"},
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", nargs="?", default="lean")
    args = parser.parse_args()
    executable = Path(shutil.which(args.lean) or args.lean).resolve()
    version = subprocess.check_output([executable, "--version"], encoding="utf-8").strip()
    if not re.search(r"version 4\.8\.0\b", version):
        raise SystemExit(f"Expected Lean 4.8.0, got {version}")
    print(version)
    root = Path(__file__).resolve().parent
    count = 0
    for filename, required in ESSENTIAL.items():
        source = (root / filename).read_text(encoding="utf-8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe)\b", source):
            raise SystemExit(f"Unexpected proof escape in {filename}")
        commands = re.findall(r"^#print axioms ([\w.]+)\s*$", source, re.MULTILINE)
        expected = {name.rsplit(".", 1)[-1] for name in commands}
        if not required <= expected or len(expected) != len(commands):
            raise SystemExit(f"Missing or duplicated theorem reports in {filename}")
        proc = subprocess.run([executable, "--trust=0", filename], cwd=root,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        if proc.returncode:
            raise SystemExit(proc.stdout)
        found = set()
        for line in proc.stdout.splitlines():
            match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
            if match is None:
                raise SystemExit(f"Unexpected diagnostic: {line}")
            axioms = {s.strip() for s in (match[2] or "").split(",") if s.strip()}
            if axioms - STANDARD:
                raise SystemExit(f"Nonstandard axiom dependency: {line}")
            found.add(match[1].rsplit(".", 1)[-1])
        if expected != found:
            raise SystemExit(f"Incomplete theorem reports in {filename}")
        count += len(found)
        print(f"{filename}: {len(found)} kernel axiom reports checked")
    print(f"Total: {count}")


if __name__ == "__main__":
    main()
