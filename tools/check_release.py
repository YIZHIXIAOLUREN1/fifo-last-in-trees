"""Test the allowlisted public commit in a temporary, clean Git archive."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter
from zipfile import ZipFile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--reuse", type=Path, help="reuse clean checks with byte-identical module inputs")
    args = parser.parse_args()
    repo = args.repo.resolve()
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    prior = json.loads(args.reuse.read_text(encoding="utf-8")) if args.reuse else None
    if prior:
        subprocess.run(["git", "merge-base", "--is-ancestor", prior["source_commit"], sha], cwd=repo, check=True)
    archive = subprocess.check_output(["git", "archive", "--format=zip", sha], cwd=repo)
    tests = ["README.md", "src/audit_fifo_queries.py", "src/audit_fifo_adversarial.py",
             "src/audit_fifo_diamonds.py", "lean/audit_fifo_lean.py"]
    lean = str(args.lean.resolve())
    with TemporaryDirectory(prefix="fifo-public-replay-") as work:
        root = Path(work)
        with ZipFile(BytesIO(archive)) as src:
            src.extractall(root)
        files = {p.relative_to(root).as_posix(): sha256(p.read_bytes()).hexdigest()
                 for p in sorted(root.rglob("*")) if p.is_file()}

        def run(name):
            if prior and name.startswith("src/") and prior["python"] == platform.python_version():
                previous = next((item for item in prior["tests"] if item["test"] == name), None)
                inputs = {k: v for k, v in files.items() if k.startswith("src/")}
                old_inputs = {k: v for k, v in prior["source_sha256"].items() if k.startswith("src/")}
                if previous and previous["exit_code"] == 0 and inputs == old_inputs:
                    return {**previous, "executed_on_commit": previous.get("executed_on_commit", prior["source_commit"])}
            cmd = [sys.executable, "-E", "-B"]
            if name == "README.md":
                blocks = re.findall(r"^```python\n(.*?)^```$", (root/name).read_text(encoding="utf-8"),
                                    flags=re.MULTILINE | re.DOTALL)
                if len(blocks) != 1:
                    raise ValueError("Expected exactly one runnable Python example in README.md")
                cmd.extend(["-c", blocks[0]])
            else:
                cmd.append(name)
            if name.endswith("_lean.py"):
                cmd.append(lean)
            start = perf_counter()
            check = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            out = check.stdout.replace(b"\r\n", b"\n")
            lines = out.decode("utf-8", errors="replace").splitlines()
            print(name, check.returncode, lines[-1:] if lines else [], flush=True)
            if check.returncode:
                raise RuntimeError("\n".join(lines))
            return {"test": name, "executed_on_commit": sha, "exit_code": check.returncode, "seconds": round(perf_counter()-start, 3),
                    "output_sha256": sha256(out).hexdigest(), "output": lines}

        with ThreadPoolExecutor(max_workers=len(tests)) as pool:
            results = list(pool.map(run, tests))
        rebuild = ("import hashlib, pathlib, typst; from importlib.metadata import version; "
                   "p=pathlib.Path('paper/fifo-last-in'); blob,w=typst.compile_with_warnings(str(p.with_suffix('.typ'))); "
                   "assert not w and blob==p.with_suffix('.pdf').read_bytes(); "
                   "print(version('typst'),hashlib.sha256(blob).hexdigest())")
        built = subprocess.check_output(["uv", "run", "--isolated", "--with", "typst==0.15.2",
                                         "python", "-c", rebuild], cwd=root, encoding="utf-8").strip()
    payload = {"source_commit": sha, "verified_at_utc": datetime.now(timezone.utc).isoformat(),
               "python": platform.python_version(), "system": platform.system(), "tests": results,
               "typst_version_and_rebuilt_pdf_sha256": built, "source_sha256": files}
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
