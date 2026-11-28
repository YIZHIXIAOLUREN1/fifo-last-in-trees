import Init

/- The finite counting identities used in fifo-treewidth.md.
   Counts are taken over explicit finite lists, with integer signs. -/
namespace LastIn.FifoCounting

/-! Signed subset sums and the binomial grouping used for rank counts. -/

private def total (items : List α) (value : α → Int) : Int :=
  match items with
  | [] => 0
  | x :: rest => value x + total rest value

/-- Sum over all subsets of the available labels, with one minus sign per removed
    label. For distinct labels, each subset is visited exactly once. -/
def alternating (labels : List α) (value : List α → Int) : Int :=
  match labels with
  | [] => value []
  | x :: rest => alternating rest value - alternating rest (fun removed => value (x :: removed))

private theorem alternating_zero (labels : List α) :
    alternating labels (fun _ => 0) = 0 := by
  induction labels with
  | nil => rfl
  | cons _ rest ih => simp [alternating, ih]

private theorem alternating_add (labels : List α) (f g : List α → Int) :
    alternating labels (fun xs => f xs + g xs) = alternating labels f + alternating labels g := by
  induction labels generalizing f g with
  | nil => rfl
  | cons x rest ih =>
    simp only [alternating]
    rw [ih f g, ih (fun xs => f (x :: xs)) (fun xs => g (x :: xs))]
    omega

private theorem alternating_total (labels : List α) (objects : List β)
    (value : β → List α → Int) :
    alternating labels (fun removed => total objects (fun w => value w removed)) =
      total objects (fun w => alternating labels (value w)) := by
  induction objects with
  | nil => exact alternating_zero labels
  | cons x rest ih => simp only [total, alternating_add, ih]

/-- Count the acceptable objects that use none of the excluded labels. -/
def avoidingCount (objects : List β) (acceptable : β → Bool)
    (uses : β → α → Bool) (excluded : List α) : Int :=
  total objects (fun w => if acceptable w && excluded.all (fun x => !uses w x) then 1 else 0)

/-- Count the acceptable objects that use every label. -/
def ontoCount (objects : List β) (acceptable : β → Bool)
    (uses : β → α → Bool) (labels : List α) : Int :=
  total objects (fun w => if acceptable w && labels.all (uses w) then 1 else 0)

private theorem alternating_object (labels : List α) (acceptable : Bool) (uses : α → Bool) :
    alternating labels (fun excluded => if acceptable && excluded.all (fun x => !uses x) then 1 else 0) =
      if acceptable && labels.all uses then 1 else 0 := by
  induction labels with
  | nil => rfl
  | cons x rest ih =>
    cases used : uses x
    · rw [alternating]
      simp only [List.all, used, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, if_false, Int.sub_self]
    · rw [alternating]
      simp only [List.all, used, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, if_false, alternating_zero, Int.sub_zero]
      exact ih

/-- Inclusion–exclusion holds for any finite list of objects and any acceptance
    test. For rank assignments, use their image-membership predicate for `uses`. -/
theorem inclusionExclusion (labels : List α) (objects : List β) (acceptable : β → Bool)
    (uses : β → α → Bool) :
    alternating labels (avoidingCount objects acceptable uses) =
      ontoCount objects acceptable uses labels := by
  unfold avoidingCount ontoCount
  rw [alternating_total]
  induction objects with
  | nil => rfl
  | cons x rest ih =>
    simp only [total, alternating_object, ih]

/-- The binomial coefficients, with value zero outside the corresponding row. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Evaluate a sum over indices from zero through the supplied bound. -/
def sumThrough (value : Nat → Int) : Nat → Int
  | 0 => value 0
  | n + 1 => sumThrough value n + value (n + 1)

/-- The coefficient of a term with exactly `k` excluded labels. -/
def signedChoose (n k : Nat) : Int := (-1 : Int) ^ k * (choose n k : Int)

private theorem choose_above {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih => cases k with
    | zero => omega
    | succ k => simp [choose, ih (show n < k by omega), ih (show n < k + 1 by omega)]

private theorem signedChoose_zero (n : Nat) : signedChoose n 0 = 1 := by
  simp [signedChoose, choose]

private theorem signedChoose_above (n : Nat) : signedChoose n (n + 1) = 0 := by
  simp [signedChoose, choose_above (Nat.lt_succ_self n)]

private theorem signedChoose_pascal (n k : Nat) :
    signedChoose (n + 1) (k + 1) = signedChoose n (k + 1) - signedChoose n k := by
  simp only [signedChoose, choose, Int.ofNat_add, Int.pow_succ, Int.mul_neg_one,
    Int.neg_mul, Int.mul_add]
  omega

private theorem sumThrough_shift (f : Nat → Int) (n : Nat) :
    sumThrough f (n + 1) = f 0 + sumThrough (fun k => f (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumThrough] at ih ⊢
    omega

private theorem sumThrough_sub (f g : Nat → Int) (n : Nat) :
    sumThrough (fun k => f k - g k) n = sumThrough f n - sumThrough g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumThrough, ih]
    omega

private theorem sumThrough_pascal (n : Nat) (f : Nat → Int) :
    sumThrough (fun k => signedChoose (n + 1) k * f k) (n + 1) =
      sumThrough (fun k => signedChoose n k * f k) n -
      sumThrough (fun k => signedChoose n k * f (k + 1)) n := by
  let g := fun k => signedChoose n k * f k
  let h := fun k => signedChoose n k * f (k + 1)
  calc
    _ = f 0 + sumThrough (fun k => (signedChoose n (k + 1) - signedChoose n k) * f (k + 1)) n := by
      rw [sumThrough_shift]
      simp only [signedChoose_zero, Int.one_mul, signedChoose_pascal]
    _ = f 0 + (sumThrough (fun k => g (k + 1)) n - sumThrough h n) := by
      simp only [Int.sub_mul, sumThrough_sub, g, h]
    _ = sumThrough g (n + 1) - sumThrough h n := by
      rw [sumThrough_shift]
      have atZero : g 0 = f 0 := by simp [g, signedChoose_zero]
      rw [atZero]
      omega
    _ = sumThrough g n - sumThrough h n := by
      simp [sumThrough, g, signedChoose_above]

/-- Group the signed subset sum by the number of labels removed. -/
theorem alternatingBySize (labels : List α) (f : Nat → Int) :
    alternating labels (fun excluded => f excluded.length) =
      sumThrough (fun k => signedChoose labels.length k * f k) labels.length := by
  induction labels generalizing f with
  | nil => simp [alternating, sumThrough, signedChoose_zero]
  | cons x rest ih =>
    simp only [alternating, List.length_cons]
    rw [ih f, ih (fun k => f (k + 1)), sumThrough_pascal]

/-- An ordered list of exclusions selected from the label list. -/
inductive Exclusions : List α → List α → Prop where
  | nil : Exclusions [] []
  | skip : Exclusions labels excluded → Exclusions (x :: labels) excluded
  | take : Exclusions labels excluded → Exclusions (x :: labels) (x :: excluded)

private theorem alternating_congr (labels : List α) (f g : List α → Int)
    (same : ∀ excluded, Exclusions labels excluded → f excluded = g excluded) :
    alternating labels f = alternating labels g := by
  induction labels generalizing f g with
  | nil => exact same [] Exclusions.nil
  | cons x rest ih =>
    simp only [alternating]
    rw [ih f g (fun excluded h => same excluded (.skip h)),
      ih (fun excluded => f (x :: excluded)) (fun excluded => g (x :: excluded))
        (fun excluded h => same (x :: excluded) (.take h))]

/-! Enumerating the global orders that extend fixed sibling-group orders. -/

/-- A shuffle records the origin of each element as well as its value. -/
def shuffles (left : List α) (right : List β) : List (List (Sum α β)) :=
  match left, right with
  | [], right => [right.map Sum.inr]
  | left, [] => [left.map Sum.inl]
  | a :: left, b :: right =>
    ((shuffles left (b :: right)).map (fun word => Sum.inl a :: word)) ++
    ((shuffles (a :: left) right).map (fun word => Sum.inr b :: word))
termination_by left.length + right.length

/-- Extract the two subsequences in their original order. -/
def projections : List (Sum α β) → List α × List β
  | [] => ([], [])
  | Sum.inl a :: word => (a :: (projections word).1, (projections word).2)
  | Sum.inr b :: word => ((projections word).1, b :: (projections word).2)

private theorem mem_append (word : γ) (first second : List γ) :
    word ∈ first ++ second ↔ word ∈ first ∨ word ∈ second := by
  induction first with
  | nil => simp
  | cons x rest ih => simp only [List.cons_append, List.mem_cons, ih, or_assoc]

private theorem pair_eq (pair : α × β) (left : α) (right : β) :
    pair = (left, right) ↔ pair.1 = left ∧ pair.2 = right :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

private theorem pair_eq_rev (pair : α × β) (left : α) (right : β) :
    (left, right) = pair ↔ pair.1 = left ∧ pair.2 = right :=
  ⟨fun h => (pair_eq pair left right).mp h.symm,
    fun h => ((pair_eq pair left right).mpr h).symm⟩

/-- The enumeration consists precisely of words whose projections are the
    prescribed ordered batches, even if a batch itself repeats values. -/
theorem memShufflesIff (word : List (Sum α β)) (left : List α) (right : List β) :
    word ∈ shuffles left right ↔ projections word = (left, right) := by
  induction word generalizing left right with
  | nil => cases left <;> cases right <;> simp [shuffles, projections, List.map, mem_append]
  | cons x word ih =>
    have onlyLeft (values : List α) :
        word = values.map Sum.inl ↔ projections word = (values, []) := by
      cases values with
      | nil => simpa [shuffles] using ih [] []
      | cons a values => simpa [shuffles] using ih (a :: values) []
    have onlyRight (values : List β) :
        word = values.map Sum.inr ↔ projections word = ([], values) := by
      simpa [shuffles] using ih [] values
    cases x <;> cases left <;> cases right <;>
      simp [shuffles, projections, List.map, mem_append, List.mem_map, ih, onlyLeft,
        onlyRight, pair_eq, pair_eq_rev, eq_comm, and_assoc, and_left_comm, and_comm]

private theorem choose_diagonal (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, choose_above (Nat.lt_succ_self n)]

/-- Two fixed ordered batches have the binomial number of interleavings. -/
theorem shufflesLength (left : List α) (right : List β) :
    (shuffles left right).length = choose (left.length + right.length) left.length := by
  induction left generalizing right with
  | nil => simp [shuffles, choose]
  | cons a left il =>
    induction right with
    | nil => simp [shuffles, choose_diagonal]
    | cons b right ir =>
      rw [shuffles, List.length_append, List.length_map, List.length_map, il, ir]
      simp only [List.length_cons]
      rw [show left.length + (right.length + 1) = left.length + right.length + 1 by omega,
        show left.length + 1 + right.length = left.length + right.length + 1 by omega,
        show left.length + 1 + (right.length + 1) = left.length + right.length + 1 + 1 by omega]
      rfl

/-- A list represents distinct objects if no entry also occurs in its tail. -/
def Distinct : List α → Prop
  | [] => True
  | x :: rest => x ∉ rest ∧ Distinct rest

private theorem distinct_map {f : α → β} (injective : ∀ {a b}, f a = f b → a = b)
    {xs : List α} (unique : Distinct xs) : Distinct (xs.map f) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨?_, ih unique.2⟩
    intro belongs
    rcases List.mem_map.mp belongs with ⟨a, ha, eq⟩
    exact unique.1 (injective eq ▸ ha)

private theorem distinct_append {xs ys : List α} (left : Distinct xs) (right : Distinct ys)
    (disjoint : ∀ {w}, w ∈ xs → w ∉ ys) : Distinct (xs ++ ys) := by
  induction xs with
  | nil => exact right
  | cons x xs ih =>
    refine ⟨?_, ih left.2 (fun p => disjoint (List.mem_cons.mpr (.inr p)))⟩
    intro belongs
    rcases (mem_append x xs ys).mp belongs with tail | other
    · exact left.1 tail
    · exact disjoint (List.mem_cons.mpr (.inl rfl)) other

/-- Origin tags distinguish the two possible first choices at every step. -/
theorem shufflesDistinct (left : List α) (right : List β) : Distinct (shuffles left right) := by
  induction left generalizing right with
  | nil => simp [shuffles, Distinct]
  | cons a left il =>
    induction right with
    | nil => simp [shuffles, Distinct]
    | cons b right ir =>
      rw [shuffles]
      refine distinct_append (distinct_map (fun h => (List.cons.inj h).2) (il (b :: right)))
        (distinct_map (fun h => (List.cons.inj h).2) ir) ?_
      intro word first second
      rcases List.mem_map.mp first with ⟨x, _, hx⟩
      rcases List.mem_map.mp second with ⟨y, _, hy⟩
      cases hx.trans hy.symm

/-- Factorial, including `0! = 1` for an empty sibling group. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

private theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ n) ih

private theorem choose_factorial (n m : Nat) :
    choose (n + m) n * (factorial n * factorial m) = factorial (n + m) := by
  induction n generalizing m with
  | zero => simp [choose, factorial]
  | succ n ih =>
    induction m with
    | zero => simp [choose_diagonal, factorial]
    | succ m im =>
      have left := ih (m + 1)
      have right := im
      rw [show n + (m + 1) = n + m + 1 by omega] at left
      rw [show n + 1 + m = n + m + 1 by omega] at right
      rw [show n + 1 + (m + 1) = n + m + 1 + 1 by omega]
      calc
        _ = (n + 1) * (choose (n + m + 1) n * (factorial n * factorial (m + 1))) +
            (m + 1) * (choose (n + m + 1) (n + 1) * (factorial (n + 1) * factorial m)) := by
          rw [show choose (n + m + 1 + 1) (n + 1) =
            choose (n + m + 1) n + choose (n + m + 1) (n + 1) from rfl, Nat.add_mul]
          simp only [factorial, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = factorial (n + m + 1 + 1) := by
          rw [left, right, ← Nat.add_mul]
          rw [show n + 1 + (m + 1) = n + m + 1 + 1 by omega]
          rfl

/-- Total size of a list of fixed ordered batches. -/
def totalSize : List (List α) → Nat
  | [] => 0
  | batch :: rest => batch.length + totalSize rest

/-- The product of the factorial weights of the batches. -/
def batchWeight : List (List α) → Nat
  | [] => 1
  | batch :: rest => factorial batch.length * batchWeight rest

/-- Repeatedly insert the next batch into all the available positions.
    Each choice interleaves the batch with a previously fixed merged word. -/
def interleavingCount : List (List α) → Nat
  | [] => 1
  | batch :: rest =>
    choose (batch.length + totalSize rest) batch.length * interleavingCount rest

/-- The multinomial factor for fixed orders in arbitrarily many batches. -/
theorem interleavingFactorial (batches : List (List α)) :
    interleavingCount batches * batchWeight batches = factorial (totalSize batches) := by
  induction batches with
  | nil => rfl
  | cons batch rest ih =>
    simp only [interleavingCount, batchWeight, totalSize]
    calc
      _ = choose (batch.length + totalSize rest) batch.length *
          (factorial batch.length * (interleavingCount rest * batchWeight rest)) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = factorial (batch.length + totalSize rest) := by
        rw [ih, choose_factorial]

/-- The ratio in the sibling-group formula is exact. A singleton root batch
    and empty batches leave the denominator unchanged. -/
theorem interleavingQuotient (batches : List (List α)) :
    interleavingCount batches = factorial (totalSize batches) / batchWeight batches := by
  have positive : ∀ (bs : List (List α)), 0 < batchWeight bs := by
    intro bs
    induction bs with
    | nil => exact Nat.zero_lt_succ 0
    | cons batch rest ih => exact Nat.mul_pos (factorial_pos batch.length) ih
  exact (Nat.div_eq_of_eq_mul_left (positive batches) (interleavingFactorial batches).symm).symm

/-- A finite family of batches, retaining the number of origin tags in its type. -/
inductive Batches (α : Type u) : Nat → Type u where
  | nil : Batches α 0
  | cons : List α → Batches α n → Batches α (n + 1)

def Batches.toList : Batches α n → List (List α)
  | .nil => []
  | .cons batch rest => batch :: rest.toList

/-- Each nested sum constructor identifies one distinct batch origin. -/
def Entry (α : Type u) : Nat → Type u
  | 0 => PEmpty
  | n + 1 => Sum α (Entry α n)

private def concatMap (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

private theorem mem_concatMap {f : α → List β} (objects : List α) (word : β) :
    word ∈ concatMap f objects ↔ ∃ x, x ∈ objects ∧ word ∈ f x := by
  induction objects with
  | nil => simp [concatMap]
  | cons x xs ih =>
    simp only [concatMap, mem_append, ih, List.mem_cons]
    constructor
    · rintro (first | later)
      · exact ⟨x, .inl rfl, first⟩
      · rcases later with ⟨y, hy, hw⟩
        exact ⟨y, .inr hy, hw⟩
    · rintro ⟨y, same | hy, hw⟩
      · subst y; exact .inl hw
      · exact .inr ⟨y, hy, hw⟩

private theorem concatMap_length {f : α → List β} (objects : List α) (size : Nat)
    (constant : ∀ x, x ∈ objects → (f x).length = size) :
    (concatMap f objects).length = size * objects.length := by
  induction objects with
  | nil => simp [concatMap]
  | cons x xs ih =>
    have current := constant x (List.mem_cons.mpr (.inl rfl))
    have remaining := ih (fun y hy => constant y (List.mem_cons.mpr (.inr hy)))
    simp only [concatMap, List.length_append, List.length_cons, current, remaining,
      Nat.mul_succ, Nat.add_comm]

private theorem concatMap_distinct {f : α → List β} {objects : List α}
    (unique : Distinct objects) (outputs : ∀ x, Distinct (f x))
    (determined : ∀ {a b w}, w ∈ f a → w ∈ f b → a = b) :
    Distinct (concatMap f objects) := by
  induction objects with
  | nil => exact True.intro
  | cons x xs ih =>
    change Distinct (f x ++ concatMap f xs)
    apply distinct_append (outputs x) (ih unique.2)
    intro word first later
    rcases (mem_concatMap xs word).mp later with ⟨other, memberOfTail, hw⟩
    have same := determined first hw
    exact unique.1 (same.symm ▸ memberOfTail)

/-- Enumerate all merges of any finite family of prescribed batch orders. -/
def groupShuffles (batches : Batches α n) : List (List (Entry α n)) :=
  match batches with
  | .nil => [[]]
  | .cons batch rest => concatMap (shuffles batch) (groupShuffles rest)

/-- Each batch must project to its prescribed word. -/
def matchesBatches (batches : Batches α n) (word : List (Entry α n)) : Prop :=
  match batches with
  | .nil => word = []
  | .cons batch rest =>
    (projections word).1 = batch ∧ matchesBatches rest (projections word).2

/-- Merged words are equivalent to all the prescribed local orders, with no
    assumption on the lengths of the batches. -/
theorem memGroupShufflesIff (batches : Batches α n) (word : List (Entry α n)) :
    word ∈ groupShuffles batches ↔ matchesBatches batches word := by
  induction batches with
  | nil => simp [groupShuffles, matchesBatches]
  | cons batch rest ih =>
    rw [groupShuffles, mem_concatMap, matchesBatches]
    constructor
    · rintro ⟨tail, ht, hw⟩
      have projected := (memShufflesIff word batch tail).mp hw
      have ⟨first, second⟩ := (pair_eq _ _ _).mp projected
      exact ⟨first, second.symm ▸ (ih tail).mp ht⟩
    · rintro ⟨first, second⟩
      refine ⟨(projections word).2, (ih _).mpr second, ?_⟩
      exact (memShufflesIff word batch _).mpr ((pair_eq _ _ _).mpr ⟨first, rfl⟩)

/-- Every batch-respecting merged word occurs exactly once. -/
theorem groupShufflesDistinct (batches : Batches α n) : Distinct (groupShuffles batches) := by
  induction batches with
  | nil => simp [groupShuffles, Distinct]
  | cons batch rest ih =>
    simp only [groupShuffles]
    apply concatMap_distinct ih (shufflesDistinct batch)
    intro a b word first second
    have ha := congrArg Prod.snd ((memShufflesIff word batch a).mp first)
    have hb := congrArg Prod.snd ((memShufflesIff word batch b).mp second)
    exact ha.symm.trans hb

private theorem projections_length (word : List (Sum α β)) :
    (projections word).1.length + (projections word).2.length = word.length := by
  induction word with
  | nil => rfl
  | cons x word ih =>
    cases x <;> simp only [projections, List.length_cons] <;> omega

private theorem matchesBatches_length (batches : Batches α n) (word : List (Entry α n))
    (h : matchesBatches batches word) : word.length = totalSize batches.toList := by
  induction batches with
  | nil => simp only [matchesBatches] at h; subst word; rfl
  | cons batch rest ih =>
    simp only [matchesBatches] at h
    have size := projections_length word
    rw [h.1, ih (projections word).2 h.2] at size
    exact size.symm

/-- The concrete enumeration realizes the successive binomial coefficients. -/
theorem groupShufflesLength (batches : Batches α n) :
    (groupShuffles batches).length = interleavingCount batches.toList := by
  induction batches with
  | nil => rfl
  | cons batch rest ih =>
    simp only [groupShuffles, interleavingCount, Batches.toList, ← ih]
    apply concatMap_length
    intro tail belongs
    rw [shufflesLength, matchesBatches_length rest tail ((memGroupShufflesIff rest tail).mp belongs)]

/-- The number of distinct merged orders is the factorial quotient in §3. -/
theorem groupShufflesQuotient (batches : Batches α n) :
    (groupShuffles batches).length = factorial (totalSize batches.toList) / batchWeight batches.toList := by
  rw [groupShufflesLength, interleavingQuotient]

#print axioms memGroupShufflesIff
#print axioms groupShufflesDistinct
#print axioms groupShufflesLength
#print axioms groupShufflesQuotient

#print axioms shufflesDistinct
#print axioms interleavingFactorial
#print axioms interleavingQuotient

#print axioms memShufflesIff
#print axioms shufflesLength

/-- If an avoiding count depends only on the number of labels excluded, the
    signed binomial sum counts the acceptable surjections. The premise is the
    order-preserving relabeling step when counting rank assignments. -/
theorem inclusionExclusionBySize (labels : List α) (objects : List β)
    (acceptable : β → Bool) (uses : β → α → Bool) (restrictedCount : Nat → Int)
    (relabel : ∀ excluded, Exclusions labels excluded → avoidingCount objects acceptable uses excluded =
      restrictedCount excluded.length) :
    sumThrough (fun k => signedChoose labels.length k * restrictedCount k) labels.length =
      ontoCount objects acceptable uses labels := by
  rw [← alternatingBySize]
  rw [alternating_congr labels _ _ (fun excluded h => (relabel excluded h).symm), inclusionExclusion]

/-! Concrete rank assignments and order-preserving relabeling. -/

/-- Rank assignments are words in vertex-index order. The labels are the
    allowed ranks, while `vertices` specifies the number of indices. -/
def rankWords (labels : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | vertices + 1 =>
    concatMap (fun rank => (rankWords labels vertices).map (fun word => rank :: word)) labels

/-- Check the strict inequalities on the directed sibling arcs. An index
    outside the represented vertex set makes its comparison fail. -/
def rankChecks (arcs : List (Nat × Nat)) (word : List Nat) : Bool :=
  arcs.all (fun (s, t) =>
    match word.get? s, word.get? t with
    | some a, some b => decide (a < b)
    | _, _ => false)

def usesRank (word : List Nat) (rank : Nat) : Bool := decide (rank ∈ word)

private def countRanks (arcs : List (Nat × Nat)) (word : List Nat) : Int :=
  if rankChecks arcs word then 1 else 0

/-- The model's count of rank assignments for a chosen finite set of labels. -/
def rankCount (arcs : List (Nat × Nat)) (vertices : Nat) (labels : List Nat) : Int :=
  total (rankWords labels vertices) (countRanks arcs)

/-- The canonical chain of labels `0, …, q−1`. -/
def initialRanks : Nat → List Nat
  | 0 => []
  | q + 1 => 0 :: (initialRanks q).map (· + 1)

/-- A strictly increasing rank label list represents a finite ordered subset,
    without repeated labels. -/
def Increasing : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → x < y) ∧ Increasing xs

private theorem total_zero (objects : List α) : total objects (fun _ => 0) = 0 := by
  induction objects with
  | nil => rfl
  | cons _ xs ih => simp [total, ih]

private theorem total_map (f : α → β) (objects : List α) (value : β → Int) :
    total (objects.map f) value = total objects (fun x => value (f x)) := by
  induction objects with
  | nil => rfl
  | cons x xs ih => simp only [List.map, total, ih]

private theorem total_congr (objects : List α) (f g : α → Int)
    (same : ∀ x, x ∈ objects → f x = g x) : total objects f = total objects g := by
  induction objects with
  | nil => rfl
  | cons x xs ih =>
    simp only [total]
    rw [same x (List.mem_cons.mpr (.inl rfl)), ih (fun y hy => same y (List.mem_cons.mpr (.inr hy)))]

private theorem total_append (xs ys : List α) (f : α → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x + total (xs ++ ys) f = (f x + total xs f) + total ys f
    rw [ih, Int.add_assoc]

private theorem total_concatMap (objects : List α) (f : α → List β) (value : β → Int) :
    total (concatMap f objects) value = total objects (fun x => total (f x) value) := by
  induction objects with
  | nil => rfl
  | cons x xs ih => simp only [concatMap, total_append, total, ih]

private theorem total_filter (objects : List α) (p : α → Bool) (value : α → Int) :
    total (objects.filter p) value = total objects (fun x => if p x then value x else 0) := by
  induction objects with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [List.filter_cons, hx, total, ih]

private theorem total_rankWords_filter (labels : List Nat) (vertices : Nat)
    (p : Nat → Bool) (value : List Nat → Int) :
    total (rankWords labels vertices) (fun word => if word.all p then value word else 0) =
      total (rankWords (labels.filter p) vertices) value := by
  induction vertices generalizing value with
  | zero => rfl
  | succ n ih =>
    simp only [rankWords, total_concatMap, total_map, total_filter]
    apply total_congr
    intro rank _
    cases canUse : p rank
    · simp [List.all, canUse, total_zero]
    · simpa [List.all, canUse] using ih (fun word => value (rank :: word))

private def keptRanks (labels excluded : List Nat) : List Nat :=
  labels.filter (fun rank => !usesRank excluded rank)

private theorem avoids_iff (word excluded : List Nat) :
    excluded.all (fun rank => !usesRank word rank) =
      word.all (fun rank => !usesRank excluded rank) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.not_eq_true', usesRank, decide_eq_false_iff_not]
  constructor
  · intro h rank inWord inExcluded
    exact h rank inExcluded inWord
  · intro h rank inExcluded inWord
    exact h rank inWord inExcluded

private theorem avoidingRankCount (arcs : List (Nat × Nat)) (vertices : Nat)
    (labels excluded : List Nat) :
    avoidingCount (rankWords labels vertices) (rankChecks arcs) usesRank excluded =
      rankCount arcs vertices (keptRanks labels excluded) := by
  unfold avoidingCount rankCount keptRanks
  rw [← total_rankWords_filter]
  apply total_congr
  intro word _
  rw [avoids_iff]
  cases first : rankChecks arcs word <;> cases second : List.all word (fun rank => !usesRank excluded rank) <;>
    simp [first, second, countRanks]

private theorem filter_congr (labels : List α) (p q : α → Bool)
    (same : ∀ x, x ∈ labels → p x = q x) : labels.filter p = labels.filter q := by
  induction labels with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, same x (List.mem_cons.mpr (.inl rfl)),
      ih (fun y hy => same y (List.mem_cons.mpr (.inr hy)))]

private theorem exclusions_subset {labels excluded : List Nat} (h : Exclusions labels excluded) :
    ∀ x, x ∈ excluded → x ∈ labels := by
  induction h with
  | nil => simp
  | skip _ ih =>
    intro x hx
    exact List.mem_cons.mpr (.inr (ih x hx))
  | take _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with here | tail
    · exact List.mem_cons.mpr (.inl here)
    · exact List.mem_cons.mpr (.inr (ih x tail))

private theorem keptRanks_length {labels excluded : List Nat} (h : Exclusions labels excluded)
    (increasing : Increasing labels) :
    (keptRanks labels excluded).length + excluded.length = labels.length := by
  induction h with
  | nil => rfl
  | @skip labels excluded x exclusions ih =>
    have notTail : x ∉ labels := fun hx => Nat.lt_irrefl _ (increasing.1 x hx)
    have notExcluded : x ∉ excluded := fun hx => notTail (exclusions_subset exclusions x hx)
    have permitted : usesRank excluded x = false := (decide_eq_false_iff_not _).mpr notExcluded
    have tail := ih increasing.2
    unfold keptRanks at tail ⊢
    simp only [List.filter_cons, permitted, Bool.not_false, if_true, List.length_cons]
    omega
  | @take labels excluded x _ ih =>
    have unchanged : keptRanks labels (x :: excluded) = keptRanks labels excluded := by
      unfold keptRanks
      apply filter_congr
      intro y hy
      have different : y ≠ x := by have := increasing.1 y hy; omega
      simp [usesRank, List.mem_cons, different]
    have tail := ih increasing.2
    change ((x :: labels).filter (fun rank => !usesRank (x :: excluded) rank)).length +
      (x :: excluded).length = (x :: labels).length
    rw [List.filter_cons]
    have excludedHead : usesRank (x :: excluded) x = true := by simp [usesRank]
    simp only [excludedHead, Bool.not_true, Bool.false_eq_true, if_false, List.length_cons]
    change (keptRanks labels (x :: excluded)).length + (excluded.length + 1) = labels.length + 1
    rw [unchanged]
    omega

private theorem increasing_filter (labels : List Nat) (p : Nat → Bool)
    (h : Increasing labels) : Increasing (labels.filter p) := by
  induction labels with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · exact ⟨fun y hy => h.1 y (List.mem_filter.mp hy).1, ih h.2⟩
    · exact ih h.2

private theorem increasing_succ (labels : List Nat) (h : Increasing labels) :
    Increasing (labels.map (· + 1)) := by
  induction labels with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨?_, ih h.2⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, ha, eq⟩
    change a + 1 = y at eq
    exact eq ▸ Nat.succ_lt_succ (h.1 a ha)

theorem initialRanks_increasing (q : Nat) : Increasing (initialRanks q) := by
  induction q with
  | zero => exact True.intro
  | succ q ih =>
    refine ⟨?_, increasing_succ (initialRanks q) ih⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, _, eq⟩
    omega

theorem initialRanks_length (q : Nat) : (initialRanks q).length = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [initialRanks, List.length_map, ih]

theorem memInitialRanks (q i : Nat) : i ∈ initialRanks q ↔ i < q := by
  induction q generalizing i with
  | zero => simp [initialRanks]
  | succ q ih =>
    cases i with
    | zero => simp [initialRanks]
    | succ i => simp [initialRanks, List.mem_map, ih, Nat.succ_lt_succ_iff]

/-- Recover a label by its zero-based position in the ordered subset. -/
def rankLabel (labels : List Nat) (index : Nat) : Nat := labels.getD index 0

theorem enumerateRankLabels (labels : List Nat) :
    (initialRanks labels.length).map (rankLabel labels) = labels := by
  induction labels with
  | nil => rfl
  | cons x xs ih =>
    simpa [initialRanks, rankLabel, List.map_map, Function.comp_def, List.getD_cons_succ] using
      congrArg (List.cons x) ih

private theorem rankLabel_mem (labels : List Nat) {index : Nat} (valid : index < labels.length) :
    rankLabel labels index ∈ labels := by
  have found : rankLabel labels index ∈ (initialRanks labels.length).map (rankLabel labels) :=
    List.mem_map.mpr ⟨index, (memInitialRanks _ _).mpr valid, rfl⟩
  simpa [enumerateRankLabels] using found

private theorem rankLabel_strict (labels : List Nat) (h : Increasing labels) (i j : Nat)
    (lt : i < j) (valid : j < labels.length) : rankLabel labels i < rankLabel labels j := by
  induction labels generalizing i j with
  | nil => exact False.elim ((Nat.not_lt_zero _) valid)
  | cons x xs ih =>
    cases i <;> cases j
    · omega
    · simp only [rankLabel, List.getD_cons_zero, List.getD_cons_succ]
      exact h.1 _ (rankLabel_mem xs (Nat.lt_of_succ_lt_succ valid))
    · omega
    · simp only [rankLabel, List.getD_cons_succ]
      exact ih h.2 _ _ (Nat.lt_of_succ_lt_succ lt) (Nat.lt_of_succ_lt_succ valid)

/-- Indexing any increasing label subset preserves and reflects all strict
    comparisons on valid compact ranks. -/
theorem rankLabelOrder (labels : List Nat) (h : Increasing labels) {i j : Nat}
    (validI : i < labels.length) (validJ : j < labels.length) :
    i < j ↔ rankLabel labels i < rankLabel labels j := by
  refine ⟨fun lt => rankLabel_strict labels h i j lt validJ, ?_⟩
  intro lt
  by_cases isLess : i < j
  · exact isLess
  · by_cases equal : i = j
    · subst j
      exact False.elim (Nat.lt_irrefl _ lt)
    · have rev := rankLabel_strict labels h j i (by omega) validI
      omega

/-- An assignment is enumerated exactly when it has one label per vertex
    and all its labels are allowed. -/
theorem memRankWordsIff (labels : List Nat) (vertices : Nat) (word : List Nat) :
    word ∈ rankWords labels vertices ↔ word.length = vertices ∧
      (∀ rank, rank ∈ word → rank ∈ labels) := by
  induction vertices generalizing word with
  | zero => cases word <;> simp [rankWords]
  | succ n ih =>
    rw [rankWords, mem_concatMap]
    constructor
    · rintro ⟨rank, hrank, hm⟩
      rcases List.mem_map.mp hm with ⟨tail, htail, rfl⟩
      have ht := (ih tail).mp htail
      constructor
      · simp [ht.1]
      · intro r h
        rcases List.mem_cons.mp h with here | later
        · exact here.symm ▸ hrank
        · exact ht.2 r later
    · cases word with
      | nil => simp
      | cons rank tail =>
        rintro ⟨size, support⟩
        refine ⟨rank, support rank (List.mem_cons.mpr (.inl rfl)), List.mem_map.mpr ?_⟩
        refine ⟨tail, (ih tail).mpr ⟨Nat.succ.inj size, ?_⟩, rfl⟩
        exact fun r h => support r (List.mem_cons.mpr (.inr h))

private theorem map_concatMap (values : List α) (f : α → List β) (g : β → γ) :
    (concatMap f values).map g = concatMap (fun x => (f x).map g) values := by
  induction values with
  | nil => rfl
  | cons x xs ih => simp only [concatMap, List.map_append, ih]

private theorem concatMap_over_map (values : List α) (f : α → β) (g : β → List γ) :
    concatMap g (values.map f) = concatMap (fun x => g (f x)) values := by
  induction values with
  | nil => rfl
  | cons x xs ih => simp only [List.map, concatMap, ih]

private theorem rankWords_map (labels : List Nat) (f : Nat → Nat) (vertices : Nat) :
    rankWords (labels.map f) vertices = (rankWords labels vertices).map (List.map f) := by
  induction vertices with
  | zero => rfl
  | succ n ih =>
    simp only [rankWords, map_concatMap, concatMap_over_map, ih, List.map_map,
      Function.comp_def, List.map]

private theorem getOption_mem {word : List Nat} {index rank : Nat}
    (atIndex : word.get? index = some rank) : rank ∈ word := by
  rcases List.get?_eq_some.mp atIndex with ⟨valid, eq⟩
  exact List.mem_iff_get.mpr ⟨⟨index, valid⟩, eq⟩

private theorem rankChecks_map (arcs : List (Nat × Nat)) (labels word : List Nat)
    (f : Nat → Nat) (support : ∀ rank, rank ∈ word → rank ∈ labels)
    (respectsOrder : ∀ a, a ∈ labels → ∀ b, b ∈ labels → (a < b ↔ f a < f b)) :
    rankChecks arcs (word.map f) = rankChecks arcs word := by
  unfold rankChecks
  congr 1
  funext arc
  rcases arc with ⟨s, t⟩
  simp only [List.get?_map]
  cases hs : word.get? s with
  | none => rfl
  | some a =>
    cases ht : word.get? t with
    | none => rfl
    | some b =>
      change decide (f a < f b) = decide (a < b)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_iff]
      exact (respectsOrder a (support a (getOption_mem hs)) b (support b (getOption_mem ht))).symm

/-- Repeated ranks are allowed. The number of assignments that meet every
    strict arc depends on the size of the chain, not its labels. -/
theorem rankCountCompress (arcs : List (Nat × Nat)) (vertices : Nat)
    (labels : List Nat) (h : Increasing labels) :
    rankCount arcs vertices labels = rankCount arcs vertices (initialRanks labels.length) := by
  let compact := initialRanks labels.length
  calc
    _ = rankCount arcs vertices (compact.map (rankLabel labels)) :=
      congrArg (rankCount arcs vertices) (enumerateRankLabels labels).symm
    _ = rankCount arcs vertices compact := by
      unfold rankCount
      rw [rankWords_map, total_map]
      apply total_congr
      intro word hw
      have support := ((memRankWordsIff compact vertices word).mp hw).2
      have comparisons : ∀ a, a ∈ compact → ∀ b, b ∈ compact →
          (a < b ↔ rankLabel labels a < rankLabel labels b) :=
        fun a ha b hb => rankLabelOrder labels h ((memInitialRanks _ a).mp ha) ((memInitialRanks _ b).mp hb)
      unfold countRanks
      rw [rankChecks_map arcs compact word (rankLabel labels) support comparisons]

/-- Inclusion–exclusion for strict sibling arcs on a finite vertex set.
    The summation index counts removed values, so the surviving chain has
    size `vertices - removed`. This is the paper's sum in reverse index order. -/
theorem rankInclusionExclusion (arcs : List (Nat × Nat)) (vertices : Nat) :
    sumThrough (fun removed => signedChoose vertices removed *
      rankCount arcs vertices (initialRanks (vertices - removed))) vertices =
    ontoCount (rankWords (initialRanks vertices) vertices) (rankChecks arcs) usesRank
      (initialRanks vertices) := by
  let labels := initialRanks vertices
  have hLength : labels.length = vertices := initialRanks_length vertices
  have hSorted : Increasing labels := initialRanks_increasing vertices
  have hRestrict : ∀ excluded, Exclusions labels excluded →
      avoidingCount (rankWords labels vertices) (rankChecks arcs) usesRank excluded =
        rankCount arcs vertices (initialRanks (vertices - excluded.length)) := by
    intro excluded isSubset
    have complementary := keptRanks_length isSubset hSorted
    have remaining : (keptRanks labels excluded).length = vertices - excluded.length := by omega
    have sorted := increasing_filter labels (fun rank => !usesRank excluded rank) hSorted
    rw [avoidingRankCount, rankCountCompress arcs vertices (keptRanks labels excluded) sorted, remaining]
  have identity := inclusionExclusionBySize labels (rankWords labels vertices) (rankChecks arcs)
    usesRank (fun removed => rankCount arcs vertices (initialRanks (vertices - removed))) hRestrict
  simpa only [hLength] using identity

private theorem increasing_distinct {labels : List Nat} (h : Increasing labels) : Distinct labels := by
  induction labels with
  | nil => exact True.intro
  | cons rank rest ih =>
    exact ⟨fun hm => Nat.lt_irrefl _ (h.1 rank hm), ih h.2⟩

/-- Actual rank assignments are enumerated exactly once for a label set. -/
theorem rankWordsDistinct (labels : List Nat) (h : Increasing labels) (vertices : Nat) :
    Distinct (rankWords labels vertices) := by
  induction vertices with
  | zero => exact ⟨by simp, True.intro⟩
  | succ n ih =>
    rw [rankWords]
    refine concatMap_distinct (increasing_distinct h)
      (fun rank => distinct_map (fun eq => (List.cons.inj eq).2) ih) ?_
    intro a b word first second
    rcases List.mem_map.mp first with ⟨x, _, hx⟩
    rcases List.mem_map.mp second with ⟨y, _, hy⟩
    exact (List.cons.inj (hx.trans hy.symm)).1

private def omitValue [DecidableEq α] (excluded : α) (labels : List α) : List α :=
  labels.filter (fun value => !decide (value = excluded))

private theorem mem_omitValue [DecidableEq α] {labels : List α} {value excluded : α} :
    value ∈ omitValue excluded labels ↔ value ∈ labels ∧ value ≠ excluded := by
  simp only [omitValue, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

private theorem distinct_omitValue [DecidableEq α] (excluded : α) {labels : List α}
    (h : Distinct labels) : Distinct (omitValue excluded labels) := by
  induction labels with
  | nil => exact True.intro
  | cons y ys ih =>
    unfold omitValue
    rw [List.filter_cons]
    split
    · exact ⟨fun missing => h.1 (mem_omitValue.mp missing).1, ih h.2⟩
    · exact ih h.2

private theorem omitValue_length [DecidableEq α] {excluded : α} {labels : List α}
    (unique : Distinct labels) (member : excluded ∈ labels) :
    (omitValue excluded labels).length + 1 = labels.length := by
  induction labels with
  | nil => cases member
  | cons x xs ih =>
    by_cases equal : x = excluded
    · subst x
      have unchanged : omitValue excluded xs = xs := by
        unfold omitValue
        rw [filter_congr xs _ (fun _ => true) (fun y hy => by
          have different : y ≠ excluded := fun eq => unique.1 (eq ▸ hy)
          simp [different])]
        have allKept : ∀ (rest : List α), rest.filter (fun _ => true) = rest := by
          intro rest
          induction rest with
          | nil => rfl
          | cons _ tail ih => simp [List.filter_cons, ih]
        exact allKept xs
      change ((excluded :: xs).filter (fun rank => !decide (rank = excluded))).length + 1 =
        xs.length + 1
      simp only [List.filter_cons, decide_True, Bool.not_true, Bool.false_eq_true, if_false]
      change (omitValue excluded xs).length + 1 = xs.length + 1
      rw [unchanged]
    · have inTail : excluded ∈ xs := by
        rcases List.mem_cons.mp member with here | tail
        · exact False.elim (equal here.symm)
        · exact tail
      have rest := ih unique.2 inTail
      change ((x :: xs).filter (fun rank => !decide (rank = excluded))).length + 1 = xs.length + 1
      simp only [List.filter_cons, equal, decide_False, Bool.not_false, if_true, List.length_cons]
      change (omitValue excluded xs).length + 1 + 1 = xs.length + 1
      rw [rest]

private theorem coverage_cardinality [DecidableEq α] (labels word : List α) (unique : Distinct labels)
    (covers : ∀ rank, rank ∈ labels → rank ∈ word) :
    labels.length ≤ word.length ∧ (labels.length = word.length → Distinct word) := by
  induction word generalizing labels with
  | nil =>
    cases labels with
    | nil => exact ⟨Nat.le_refl _, fun _ => True.intro⟩
    | cons rank rest => cases covers rank (List.mem_cons.mpr (.inl rfl))
  | cons rank rest ih =>
    simp only [List.length_cons]
    by_cases included : rank ∈ labels
    · have restCover : ∀ r, r ∈ omitValue rank labels → r ∈ rest := by
        intro r hr
        have kept := mem_omitValue.mp hr
        rcases List.mem_cons.mp (covers r kept.1) with here | later
        · exact False.elim (kept.2 here)
        · exact later
      have restUnique := distinct_omitValue rank unique
      have restSize := omitValue_length unique included
      have bounds := ih (omitValue rank labels) restUnique restCover
      refine ⟨by omega, ?_⟩
      intro exactSize
      refine ⟨?_, bounds.2 (by omega)⟩
      intro duplicate
      have allInTail : ∀ r, r ∈ labels → r ∈ rest := by
        intro r hr
        rcases List.mem_cons.mp (covers r hr) with here | later
        · exact here.symm ▸ duplicate
        · exact later
      have lower := (ih labels unique allInTail).1
      omega
    · have allInTail : ∀ r, r ∈ labels → r ∈ rest := by
        intro r hr
        rcases List.mem_cons.mp (covers r hr) with here | later
        · exact False.elim (included (here ▸ hr))
        · exact later
      have lower := (ih labels unique allInTail).1
      exact ⟨by omega, fun eq => False.elim (by omega)⟩

/-- Over as many labels as vertices, an enumerated rank assignment is onto
    exactly when it uses no label twice. Thus the surjections in §3 are
    precisely global orders. -/
theorem rankOntoIffDistinct (labels word : List Nat) (h : Increasing labels)
    (assigned : word ∈ rankWords labels labels.length) :
    labels.all (usesRank word) = true ↔ Distinct word := by
  have good := (memRankWordsIff labels labels.length word).mp assigned
  simp only [List.all_eq_true, usesRank, decide_eq_true_iff]
  constructor
  · intro allUsed
    exact (coverage_cardinality labels word (increasing_distinct h) allUsed).2 good.1.symm
  · intro unique rank inLabels
    by_cases used : rank ∈ word
    · exact used
    · have coversSmaller : ∀ r, r ∈ word → r ∈ omitValue rank labels := by
        intro r hr
        exact mem_omitValue.mpr ⟨good.2 r hr, fun eq => used (eq ▸ hr)⟩
      have lower := (coverage_cardinality word (omitValue rank labels) unique coversSmaller).1
      have cardinality := omitValue_length (increasing_distinct h) inLabels
      omega

#print axioms rankWordsDistinct
#print axioms rankOntoIffDistinct

#print axioms rankLabelOrder
#print axioms memRankWordsIff
#print axioms rankCountCompress
#print axioms rankInclusionExclusion

#print axioms inclusionExclusion
#print axioms alternatingBySize
#print axioms inclusionExclusionBySize

/-! Assemble the signed rank counts and the shuffle fibers over decorations. -/

/-- Read off the local orders of a tagged global order. -/
def projectedBatches (α : Type u) (groups : Nat) : List (Entry α groups) → Batches α groups :=
  match groups with
  | 0 => fun _ => .nil
  | g + 1 => fun word =>
    .cons (projections word).1 (projectedBatches α g (projections word).2)

theorem shuffleFiber (localOrder : Batches α groups) (word : List (Entry α groups))
    (merged : word ∈ groupShuffles localOrder) :
    projectedBatches α groups word = localOrder := by
  have matching := (memGroupShufflesIff localOrder word).mp merged
  clear merged
  induction localOrder with
  | nil => rfl
  | cons batch rest ih =>
    have ⟨head, tail⟩ := matching
    simp only [projectedBatches, head, ih (projections word).2 tail]

/-- Enumerate every global order that realizes a listed local-order tuple. -/
def mergedOrders (orders : List (Batches α groups)) : List (List (Entry α groups)) :=
  concatMap groupShuffles orders

theorem memMergedOrdersIff (orders : List (Batches α groups)) (word : List (Entry α groups)) :
    word ∈ mergedOrders orders ↔
      ∃ localOrder, localOrder ∈ orders ∧ word ∈ groupShuffles localOrder :=
  mem_concatMap orders word

/-- Within the global enumeration, the fiber of the local projection is
    exactly the shuffle list of that local tuple. -/
theorem shuffleFiberIff (orders : List (Batches α groups)) (word : List (Entry α groups))
    (member : word ∈ mergedOrders orders) (localOrder : Batches α groups) :
    projectedBatches α groups word = localOrder ↔ word ∈ groupShuffles localOrder := by
  constructor
  · intro same
    rcases (memMergedOrdersIff orders word).mp member with ⟨owner, _, inOwner⟩
    have equal := same.symm.trans (shuffleFiber owner word inOwner)
    rw [equal]
    exact inOwner
  · exact shuffleFiber localOrder word

theorem mergedOrdersDistinct (orders : List (Batches α groups)) (h : Distinct orders) :
    Distinct (mergedOrders orders) := by
  apply concatMap_distinct h groupShufflesDistinct
  intro first second word hf hs
  exact (shuffleFiber first word hf).symm.trans (shuffleFiber second word hs)

private theorem size_and_weight_of_profile (first second : List (List α))
    (sameSizes : first.map List.length = second.map List.length) :
    totalSize first = totalSize second ∧ batchWeight first = batchWeight second := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => cases sameSizes
  | cons batch rest ih =>
    cases second with
    | nil => cases sameSizes
    | cons other tail =>
      have ⟨head, remain⟩ := List.cons.inj sameSizes
      have ⟨size, weight⟩ := ih tail remain
      simp only [totalSize, batchWeight, head, size, weight, and_self]

/-- For fixed batch lengths, all feasible local-order tuples have the same
    shuffle fiber size. No global order can contribute to two distinct tuples. -/
theorem mergedOrdersWeight (reference : Batches α groups) (orders : List (Batches α groups))
    (sameSizes : ∀ order, order ∈ orders →
      order.toList.map List.length = reference.toList.map List.length) :
    (mergedOrders orders).length * batchWeight reference.toList =
      factorial (totalSize reference.toList) * orders.length := by
  have constant : ∀ order, order ∈ orders →
      (groupShuffles order).length = interleavingCount reference.toList := by
    intro order member
    have ⟨sameTotal, sameWeight⟩ := size_and_weight_of_profile _ _ (sameSizes order member)
    rw [groupShufflesQuotient, interleavingQuotient, sameTotal, sameWeight]
  unfold mergedOrders
  rw [concatMap_length orders _ constant]
  calc
    _ = (interleavingCount reference.toList * batchWeight reference.toList) * orders.length := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = _ := by rw [interleavingFactorial]

private theorem total_left_mul (objects : List α) (weight : Int) (value : α → Int) :
    total objects (fun x => weight * value x) = weight * total objects value := by
  induction objects with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Int.mul_add]

private theorem sumThrough_add (f g : Nat → Int) (n : Nat) :
    sumThrough (fun i => f i + g i) n = sumThrough f n + sumThrough g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumThrough, ih]; omega

private theorem sumThrough_zero (n : Nat) : sumThrough (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumThrough, ih, Int.add_zero]

private theorem sumThrough_total (objects : List α) (value : α → Nat → Int) (n : Nat) :
    sumThrough (fun k => total objects (fun x => value x k)) n =
      total objects (fun x => sumThrough (value x) n) := by
  induction objects with
  | nil => exact sumThrough_zero n
  | cons x xs ih =>
    simp only [total]
    rw [sumThrough_add (value x) (fun k => total xs (fun y => value y k)) n, ih]

private theorem sumThrough_left_mul (weight : Int) (value : Nat → Int) (n : Nat) :
    sumThrough (fun k => weight * value k) n = weight * sumThrough value n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumThrough, ih, Int.mul_add]

/-- Sum rank assignments over all decorations before applying inclusion–exclusion. -/
def weightedRankCount (decorations : List δ) (arcs : δ → List (Nat × Nat)) (weight : δ → Int)
    (vertices q : Nat) : Int :=
  total decorations (fun d => weight d * rankCount (arcs d) vertices (initialRanks q))

/-- Taking the signed binomial transform after summing over decorations
    yields the weighted count of each decoration's global orders. -/
theorem weightedRankInclusionExclusion (decorations : List δ) (arcs : δ → List (Nat × Nat))
    (weight : δ → Int) (vertices : Nat) :
    sumThrough (fun k => signedChoose vertices k *
      weightedRankCount decorations arcs weight vertices (vertices - k)) vertices =
    total decorations (fun d => weight d *
      ontoCount (rankWords (initialRanks vertices) vertices) (rankChecks (arcs d)) usesRank
        (initialRanks vertices)) := by
  calc
    _ = sumThrough (fun k => total decorations (fun d => weight d *
          (signedChoose vertices k * rankCount (arcs d) vertices (initialRanks (vertices - k)))))
          vertices := by
      congr 1
      funext k
      unfold weightedRankCount
      rw [← total_left_mul]
      apply total_congr
      intro d _
      simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    _ = _ := by
      rw [sumThrough_total]
      apply total_congr
      intro d _
      rw [sumThrough_left_mul, rankInclusionExclusion]

#print axioms shuffleFiber
#print axioms shuffleFiberIff
#print axioms mergedOrdersDistinct
#print axioms mergedOrdersWeight
#print axioms weightedRankInclusionExclusion

/-- The accepted global orders in their vertex-indexed bijective-rank encoding. -/
def acceptedRankOrders (arcs : List (Nat × Nat)) (vertices : Nat) : List (List Nat) :=
  let labels := initialRanks vertices
  (rankWords labels vertices).filter (fun word => rankChecks arcs word && labels.all (usesRank word))

private theorem total_indicator (objects : List α) (p : α → Bool) :
    total objects (fun x => if p x then 1 else 0) = ((objects.filter p).length : Int) := by
  induction objects with
  | nil => rfl
  | cons x xs ih =>
    cases test : p x <;> simp [total, List.filter_cons, test, ih, Int.ofNat_add, Int.add_comm]

private theorem ontoCount_eq_order_length (arcs : List (Nat × Nat)) (vertices : Nat) :
    ontoCount (rankWords (initialRanks vertices) vertices) (rankChecks arcs) usesRank
      (initialRanks vertices) = ((acceptedRankOrders arcs vertices).length : Int) :=
  total_indicator _ _

private theorem distinct_filter (objects : List α) (test : α → Bool) (h : Distinct objects) :
    Distinct (objects.filter test) := by
  induction objects with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · exact ⟨fun hx => h.1 (List.mem_filter.mp hx).1, ih h.2⟩
    · exact ih h.2

private theorem distinct_map_on (f : α → β) (objects : List α) (unique : Distinct objects)
    (injective : ∀ a, a ∈ objects → ∀ b, b ∈ objects → f a = f b → a = b) :
    Distinct (objects.map f) := by
  induction objects with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨?_, ih unique.2 ?_⟩
    · intro repeated
      rcases List.mem_map.mp repeated with ⟨y, inTail, equal⟩
      have same := injective y (List.mem_cons.mpr (.inr inTail))
        x (List.mem_cons.mpr (.inl rfl)) equal
      exact unique.1 (same ▸ inTail)
    · intro a ha b hb eq
      exact injective a (List.mem_cons.mpr (.inr ha)) b (List.mem_cons.mpr (.inr hb)) eq

/-- Certificate inputs for one allowed choice of first-discovery tree and
    same-layer orientations. The graph layer supplies the order correspondence
    as membership and injectivity, without supplying any counting identity. -/
structure CountingDecoration (vertices : Nat) where
  groups : Nat
  arcs : List (Nat × Nat)
  reference : Batches Nat groups
  localOrders : List (Batches Nat groups)
  rankOf : List (Entry Nat groups) → List Nat
  size : totalSize reference.toList = vertices
  localDistinct : Distinct localOrders
  sameSizes : ∀ order, order ∈ localOrders →
    order.toList.map List.length = reference.toList.map List.length
  rankInjective : ∀ a, a ∈ mergedOrders localOrders → ∀ b, b ∈ mergedOrders localOrders →
    rankOf a = rankOf b → a = b
  rankExact : ∀ word, word ∈ acceptedRankOrders arcs vertices ↔
    ∃ merged, merged ∈ mergedOrders localOrders ∧ rankOf merged = word

/-- The product of the factorials of this decoration's group sizes. -/
def CountingDecoration.weight (d : CountingDecoration vertices) : Int :=
  (batchWeight d.reference.toList : Int)

private theorem CountingDecoration.rankLength (d : CountingDecoration vertices) :
    (acceptedRankOrders d.arcs vertices).length = (mergedOrders d.localOrders).length := by
  let accepted := acceptedRankOrders d.arcs vertices
  let merged := mergedOrders d.localOrders
  let images := merged.map d.rankOf
  have acceptedDistinct : Distinct accepted :=
    distinct_filter _ _ (rankWordsDistinct _ (initialRanks_increasing vertices) _)
  have imageDistinct : Distinct images :=
    distinct_map_on d.rankOf merged (mergedOrdersDistinct d.localOrders d.localDistinct) d.rankInjective
  have inBoth : ∀ word, word ∈ accepted ↔ word ∈ images := by
    intro word
    exact (d.rankExact word).trans List.mem_map.symm
  have upper := (coverage_cardinality accepted images acceptedDistinct (fun word => (inBoth word).mp)).1
  have lower := (coverage_cardinality images accepted imageDistinct (fun word => (inBoth word).mpr)).1
  have same := Nat.le_antisymm upper lower
  simpa only [accepted, images, merged, List.length_map] using same

/-- The factorial weight converts the global-order count to the same scale
    for every decoration, even when their batch profiles differ. -/
theorem CountingDecoration.weightedOrderCount (d : CountingDecoration vertices) :
    d.weight * ((acceptedRankOrders d.arcs vertices).length : Int) =
      (factorial vertices : Int) * (d.localOrders.length : Int) := by
  unfold CountingDecoration.weight
  rw [d.rankLength, Int.mul_comm (batchWeight d.reference.toList : Int),
    ← Int.ofNat_mul, ← Int.ofNat_mul]
  rw [mergedOrdersWeight d.reference d.localOrders d.sameSizes, d.size]

/-- The sum of the distinct local-order counts, one count per decoration. -/
def localOrderCount (decorations : List (CountingDecoration vertices)) : Int :=
  total decorations (fun d => (d.localOrders.length : Int))

/-- Section 3 with the finite graph-to-order correspondence supplied per
    decoration. The left side first sums the weighted rank counts for each
    label-set size, then performs inclusion–exclusion. The right side is
    exactly `vertices!` times the sum of the local FIFO order counts. -/
theorem weightedFifoCounting (decorations : List (CountingDecoration vertices)) :
    sumThrough (fun k => signedChoose vertices k *
      weightedRankCount decorations CountingDecoration.arcs CountingDecoration.weight
        vertices (vertices - k)) vertices =
    (factorial vertices : Int) * localOrderCount decorations := by
  rw [weightedRankInclusionExclusion]
  unfold localOrderCount
  rw [← total_left_mul]
  apply total_congr
  intro d _
  rw [ontoCount_eq_order_length, d.weightedOrderCount]

/-- The final factorial division is exact. -/
theorem fifoCountingFormula (decorations : List (CountingDecoration vertices)) :
    (sumThrough (fun k => signedChoose vertices k *
      weightedRankCount decorations CountingDecoration.arcs CountingDecoration.weight
        vertices (vertices - k)) vertices) / (factorial vertices : Int) =
    localOrderCount decorations := by
  rw [weightedFifoCounting]
  exact Int.mul_ediv_cancel_left _ (fun zero => Nat.ne_of_gt (factorial_pos vertices)
    (Int.ofNat_eq_zero.mp zero))

#print axioms CountingDecoration.weightedOrderCount
#print axioms weightedFifoCounting
#print axioms fifoCountingFormula

end LastIn.FifoCounting
