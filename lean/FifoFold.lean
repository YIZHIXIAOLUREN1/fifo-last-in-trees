import Init

/- Exact weighted summation by state on terms of arity at most two. -/
namespace FifoFold

universe u v

inductive Term (Label : Type u) where
  | leaf (choices : List Label)
  | unary (choices : List Label) (child : Term Label)
  | binary (choices : List Label) (left right : Term Label)

inductive Decoration (Label : Type u) where
  | leaf (label : Label)
  | unary (label : Label) (child : Decoration Label)
  | binary (label : Label) (left right : Decoration Label)

structure Machine (Label : Type u) (State : Type v) where
  leaf : Label → State
  unary : Label → State → State
  binary : Label → State → State → State
  leafWeight : Label → Nat
  unaryWeight : Label → State → Nat
  binaryWeight : Label → State → State → Nat

abbrev Table (State : Type v) := List (State × Nat)

/-- Each entry of a node's choices list is one possible decoration. -/
def enumerate : Term Label → List (Decoration Label)
  | .leaf choices => choices.map Decoration.leaf
  | .unary choices child => choices.bind (fun s => (enumerate child).map (Decoration.unary s))
  | .binary choices left right => choices.bind (fun s =>
      (enumerate left).bind (fun x => (enumerate right).map (Decoration.binary s x)))

/-- Evaluate one full decoration and multiply its local weights. -/
def evaluate (m : Machine Label State) : Decoration Label → State × Nat
  | .leaf s => (m.leaf s, m.leafWeight s)
  | .unary s child =>
    let x := evaluate m child
    (m.unary s x.1, x.2 * m.unaryWeight s x.1)
  | .binary s left right =>
    let x := evaluate m left
    let y := evaluate m right
    (m.binary s x.1 y.1, y.2 * (x.2 * m.binaryWeight s x.1 y.1))

def addEntry [DecidableEq State] (s : State) (weight : Nat) : Table State → Table State
  | [] => [(s, weight)]
  | (t, w) :: rest =>
    if s = t then (t, weight + w) :: rest else (t, w) :: addEntry s weight rest

def merge [DecidableEq State] : Table State → Table State
  | [] => []
  | (s, w) :: rest => addEntry s w (merge rest)

private def lift (next : State → State) (factor : State → Nat) (xs : Table State) : Table State :=
  xs.map (fun (s, w) => (next s, w * factor s))

private def rows (next : State → State → State) (factor : State → State → Nat)
    (left right : Table State) : Table State :=
  left.bind (fun (s, w) => lift (next s) (fun t => w * factor s t) right)

/-- Recurse on merged child tables and merge each newly produced state. -/
def table [DecidableEq State] (m : Machine Label State) : Term Label → Table State
  | .leaf choices => merge (choices.map (fun s => (m.leaf s, m.leafWeight s)))
  | .unary choices child =>
    let xs := table m child
    merge (choices.bind (fun s => lift (m.unary s) (m.unaryWeight s) xs))
  | .binary choices left right =>
    let xs := table m left
    let ys := table m right
    merge (choices.bind (fun s => rows (m.binary s) (m.binaryWeight s) xs ys))

def UniqueStates : Table State → Prop
  | [] => True
  | (s, _) :: rest => s ∉ rest.map Prod.fst ∧ UniqueStates rest

private theorem mem_addEntry [DecidableEq State] (s x : State) (weight : Nat) (xs : Table State) :
    x ∈ (addEntry s weight xs).map Prod.fst ↔ x = s ∨ x ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [addEntry, List.mem_cons]
  | cons entry rest ih =>
    rcases entry with ⟨t, w⟩
    by_cases h : s = t
    · subst t
      simp [addEntry, List.mem_cons, ← or_assoc]
    · simp [addEntry, h, List.mem_cons, ih, or_left_comm]

private theorem addEntry_unique [DecidableEq State] (s : State) (weight : Nat) (xs : Table State)
    (clean : UniqueStates xs) : UniqueStates (addEntry s weight xs) := by
  induction xs with
  | nil => simp [addEntry, UniqueStates]
  | cons entry rest ih =>
    rcases entry with ⟨t, w⟩
    by_cases h : s = t
    · subst t
      simpa [UniqueStates, addEntry] using clean
    · simp only [addEntry, h, if_false, UniqueStates]
      constructor
      · intro found
        rcases (mem_addEntry s t weight rest).mp found with equal | prior
        · exact h equal.symm
        · exact clean.1 prior
      · exact ih clean.2

private theorem merge_unique [DecidableEq State] (xs : Table State) : UniqueStates (merge xs) := by
  induction xs with
  | nil => trivial
  | cons entry rest ih =>
    rcases entry with ⟨s, w⟩
    exact addEntry_unique s w (merge rest) ih

theorem table_unique_states [DecidableEq State] (m : Machine Label State) (term : Term Label) :
    UniqueStates (table m term) := by
  cases term <;> exact merge_unique _

def sumBy (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: rest => f a + sumBy f rest

def tally (score : State → Nat) (xs : Table State) : Nat :=
  sumBy (fun (s, w) => w * score s) xs

def direct (m : Machine Label State) (score : State → Nat) (term : Term Label) : Nat :=
  sumBy (fun d => let result := evaluate m d; result.2 * score result.1) (enumerate term)

private theorem sumBy_congr {f g : A → Nat} (agree : ∀ a, f a = g a) (xs : List A) :
    sumBy f xs = sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [sumBy, agree, ih]

private theorem sumBy_append (f : A → Nat) (xs ys : List A) :
    sumBy f (xs ++ ys) = sumBy f xs + sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons a rest ih => simp [List.cons_append, sumBy, ih, Nat.add_assoc]

private theorem sumBy_map (f : B → Nat) (g : A → B) (xs : List A) :
    sumBy f (xs.map g) = sumBy (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [sumBy, ih]

private theorem sumBy_bind (f : B → Nat) (g : A → List B) (xs : List A) :
    sumBy f (xs.bind g) = sumBy (fun a => sumBy f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [show List.bind (a :: rest) g = g a ++ rest.bind g from rfl, sumBy_append, ih]
    rfl

private theorem sumBy_mul (k : Nat) (f : A → Nat) (xs : List A) :
    sumBy (fun a => k * f a) xs = k * sumBy f xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons a rest ih => simp [sumBy, ih, Nat.mul_add]

theorem tally_addEntry [DecidableEq State] (score : State → Nat) (s : State) (weight : Nat)
    (xs : Table State) : tally score (addEntry s weight xs) = weight * score s + tally score xs := by
  induction xs with
  | nil => simp [addEntry, tally, sumBy]
  | cons entry rest ih =>
    rcases entry with ⟨t, w⟩
    by_cases h : s = t
    · subst t
      simp [addEntry, tally, sumBy, Nat.add_mul, Nat.add_assoc]
    · rw [addEntry, if_neg h]
      change w * score t + tally score (addEntry s weight rest) = weight * score s + (w * score t + tally score rest)
      rw [ih, Nat.add_left_comm]

theorem tally_merge [DecidableEq State] (score : State → Nat) (xs : Table State) :
    tally score (merge xs) = tally score xs := by
  induction xs with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨s, w⟩
    rw [merge, tally_addEntry, ih]
    rfl

private theorem tally_bind (score : State → Nat) (f : A → Table State) (xs : List A) :
    tally score (xs.bind f) = sumBy (fun a => tally score (f a)) xs :=
  sumBy_bind _ _ _

private theorem tally_lift (score : State → Nat) (next : State → State) (factor : State → Nat)
    (xs : Table State) : tally score (lift next factor xs) = tally (fun s => factor s * score (next s)) xs := by
  rw [tally, lift, sumBy_map]
  apply sumBy_congr _ xs
  rintro ⟨s, w⟩
  exact Nat.mul_assoc ..

private theorem tally_mul_score (k : Nat) (score : State → Nat) (xs : Table State) :
    tally (fun s => k * score s) xs = k * tally score xs := by
  unfold tally
  calc
    _ = sumBy (fun (s, w) => k * (w * score s)) xs := by
      apply sumBy_congr _ xs
      rintro ⟨s, w⟩
      exact Nat.mul_left_comm ..
    _ = _ := sumBy_mul _ _ _

private theorem tally_rows (score : State → Nat) (next : State → State → State) (factor : State → State → Nat)
    (left right : Table State) :
    tally score (rows next factor left right) =
    tally (fun s => tally (fun t => factor s t * score (next s t)) right) left := by
  rw [rows, tally_bind]
  apply sumBy_congr _ left
  rintro ⟨s, w⟩
  simp only [tally_lift, Nat.mul_assoc, tally_mul_score]

private theorem direct_leaf (m : Machine Label State) (score : State → Nat) (choices : List Label) :
    direct m score (.leaf choices) = tally score (choices.map (fun s => (m.leaf s, m.leafWeight s))) := by
  simp only [direct, enumerate, tally, sumBy_map, evaluate]

private theorem direct_unary (m : Machine Label State) (score : State → Nat) (choices : List Label)
    (child : Term Label) :
    direct m score (.unary choices child) =
    sumBy (fun s => direct m (fun x => m.unaryWeight s x * score (m.unary s x)) child) choices := by
  simp only [direct, enumerate, sumBy_bind, sumBy_map]
  apply sumBy_congr _ choices
  intro s
  apply sumBy_congr _ (enumerate child)
  intro d
  simp [evaluate, Nat.mul_assoc]

private theorem direct_binary (m : Machine Label State) (score : State → Nat) (choices : List Label)
    (left right : Term Label) :
    direct m score (.binary choices left right) =
    sumBy (fun s => direct m (fun x =>
      direct m (fun y => m.binaryWeight s x y * score (m.binary s x y)) right) left) choices := by
  simp only [direct, enumerate, sumBy_bind, sumBy_map]
  apply sumBy_congr _ choices
  intro s
  apply sumBy_congr _ (enumerate left)
  intro x
  rw [← sumBy_mul]
  apply sumBy_congr _ (enumerate right)
  intro y
  simp only [evaluate, Nat.mul_assoc]
  exact Nat.mul_left_comm ..

/-- Equality holds for every root-state score, enabling substitution at each child. -/
theorem tally_table_eq_direct [DecidableEq State] (m : Machine Label State)
    (term : Term Label) (score : State → Nat) : tally score (table m term) = direct m score term := by
  induction term generalizing score with
  | leaf choices => rw [table, tally_merge, direct_leaf]
  | unary choices child ih =>
    simp only [table, tally_merge, tally_bind, tally_lift, direct_unary, ih]
  | binary choices left right ihL ihR =>
    simp only [table, tally_merge, tally_bind, tally_rows, direct_binary, ihL, ihR]

def acceptingWeight (accept : State → Bool) (xs : Table State) : Nat :=
  tally (fun s => if accept s then 1 else 0) xs

/-- The accepted table weight equals the weight of the accepted full decorations. -/
theorem accepted_weight_eq_direct [DecidableEq State] (m : Machine Label State)
    (term : Term Label) (accept : State → Bool) :
    acceptingWeight accept (table m term) =
    sumBy (fun d => if accept (evaluate m d).1 then (evaluate m d).2 else 0) (enumerate term) := by
  rw [acceptingWeight, tally_table_eq_direct, direct]
  apply sumBy_congr _ (enumerate term)
  intro d
  cases h : accept (evaluate m d).1 <;> simp [h]

theorem accepted_predicate_weight_eq_direct [DecidableEq State] (m : Machine Label State)
    (term : Term Label) (accept : State → Prop) [DecidablePred accept] :
    acceptingWeight (fun s => decide (accept s)) (table m term) =
    sumBy (fun d => if accept (evaluate m d).1 then (evaluate m d).2 else 0) (enumerate term) := by
  rw [accepted_weight_eq_direct]
  apply sumBy_congr _ (enumerate term)
  intro d
  by_cases h : accept (evaluate m d).1 <;> simp [h]

private def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

private def exampleMachine : Machine Nat Nat where
  leaf := id
  unary := Nat.add
  binary := fun s x y => s + x + y
  leafWeight := fun _ => 1
  unaryWeight := fun _ x => factorial x
  binaryWeight := fun _ x y => factorial (x + y)

-- Duplicate leaf choices are counted separately even when their states agree.
example : acceptingWeight (fun s => s == 4) (table exampleMachine
    (.binary [0,1] (.leaf [1,1,2]) (.unary [1] (.leaf [1,2])))) = 132 := by decide

example : acceptingWeight (fun _ => true) (table exampleMachine
    (.unary [1] (.leaf []))) = 0 := by decide

end FifoFold

#print axioms FifoFold.tally_table_eq_direct
#print axioms FifoFold.table_unique_states
#print axioms FifoFold.accepted_weight_eq_direct
#print axioms FifoFold.accepted_predicate_weight_eq_direct
