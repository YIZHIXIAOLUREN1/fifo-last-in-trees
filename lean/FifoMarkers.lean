import Init

/- A finite-state summary for two ordered markers on ranked binary terms. -/
namespace FifoMarkers

universe u v

inductive Tree (Label : Type u) where
  | leaf (label : Label) (rank : Option Nat)
  | branch (label : Label) (rank : Option Nat) (left right : Tree Label)

structure Automaton (Label : Type u) (State : Type v) where
  leaf : Label → Fin 4 → State
  branch : Label → Fin 4 → State → State → State

abbrev Here (rank : Option Nat) := { n : Nat // rank = some n }

/-- The possible mark positions. The two marks may choose the same position. -/
def Point : Tree Label → Type
  | .leaf _ rank => Here rank
  | .branch _ rank left right => Here rank ⊕ (Point left ⊕ Point right)

def value : (t : Tree Label) → Point t → Nat
  | .leaf _ _, p => p.val
  | .branch _ _ _ _, .inl p => p.val
  | .branch _ _ l _, .inr (.inl p) => value l p
  | .branch _ _ _ r, .inr (.inr p) => value r p

def plain (a : Automaton Label State) : Tree Label → State
  | .leaf label _ => a.leaf label 0
  | .branch label _ l r => a.branch label 0 (plain a l) (plain a r)

private def mark (first : Bool) : Fin 4 := if first then 1 else 2

/-- Literal evaluation with exactly one mark. -/
def single (a : Automaton Label State) (first : Bool) : (t : Tree Label) → Point t → State
  | .leaf label _, _ => a.leaf label (mark first)
  | .branch label _ l r, .inl _ => a.branch label (mark first) (plain a l) (plain a r)
  | .branch label _ l r, .inr (.inl p) => a.branch label 0 (single a first l p) (plain a r)
  | .branch label _ l r, .inr (.inr p) => a.branch label 0 (plain a l) (single a first r p)

/-- Literal evaluation with an ordered pair of mark positions. -/
def double (a : Automaton Label State) : (t : Tree Label) → Point t → Point t → State
  | .leaf label _, _, _ => a.leaf label 3
  | .branch label _ l r, .inl _, .inl _ => a.branch label 3 (plain a l) (plain a r)
  | .branch label _ l r, .inl _, .inr (.inl q) => a.branch label 1 (single a false l q) (plain a r)
  | .branch label _ l r, .inl _, .inr (.inr q) => a.branch label 1 (plain a l) (single a false r q)
  | .branch label _ l r, .inr (.inl p), .inl _ => a.branch label 2 (single a true l p) (plain a r)
  | .branch label _ l r, .inr (.inr p), .inl _ => a.branch label 2 (plain a l) (single a true r p)
  | .branch label _ l r, .inr (.inl p), .inr (.inl q) => a.branch label 0 (double a l p q) (plain a r)
  | .branch label _ l r, .inr (.inr p), .inr (.inr q) => a.branch label 0 (plain a l) (double a r p q)
  | .branch label _ l r, .inr (.inl p), .inr (.inr q) => a.branch label 0 (single a true l p) (single a false r q)
  | .branch label _ l r, .inr (.inr p), .inr (.inl q) => a.branch label 0 (single a false l q) (single a true r p)

private theorem mem_append {xs ys : List α} : x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp
  | cons y xs ih => simp [List.cons_append, List.mem_cons, ih, or_assoc]

private theorem mem_bind {xs : List α} {f : α → List β} : y ∈ xs.bind f ↔ ∃ x ∈ xs, y ∈ f x := by
  induction xs with
  | nil => simp [List.bind]
  | cons x xs ih =>
    rw [show List.bind (x :: xs) f = f x ++ xs.bind f from rfl, mem_append, ih]
    constructor
    · rintro (h | ⟨z, hz, hy⟩)
      · exact ⟨x, List.mem_cons_self .., h⟩
      · exact ⟨z, List.mem_cons_of_mem _ hz, hy⟩
    · rintro ⟨z, hz, hy⟩
      rcases (List.mem_cons.mp hz) with e | h
      · subst z; exact Or.inl hy
      · exact Or.inr ⟨z, h, hy⟩

private def qualifies (first : Bool) (bound n : Nat) : Prop :=
  if first then bound ≤ n else n ≤ bound

private def select (first : Bool) (x y : Nat) : Nat :=
  if x ≤ y then (if first then y else x) else (if first then x else y)

private theorem qualifies_select (first : Bool) (bound x y : Nat) :
    qualifies first bound (select first x y) ↔ qualifies first bound x ∨ qualifies first bound y := by
  cases first
  · by_cases h : x ≤ y
    · simp [qualifies, select, h]
      exact Nat.le_trans h
    · simp [qualifies, select, h]
      have hyx := (Nat.le_total x y).resolve_left h
      exact Nat.le_trans hyx
  · by_cases h : x ≤ y
    · simp [qualifies, select, h]
      exact fun le => Nat.le_trans le h
    · simp [qualifies, select, h]
      have hyx := (Nat.le_total x y).resolve_left h
      exact fun le => Nat.le_trans le hyx

private def goodOption (first : Bool) (bound : Nat) (x : Option Nat) : Prop :=
  ∃ n, x = some n ∧ qualifies first bound n

private def addRank (first : Bool) (n : Nat) : Option Nat → Option Nat
  | none => some n
  | some prev => some (select first n prev)

private theorem good_addRank (first : Bool) (bound n : Nat) (prev : Option Nat) :
    goodOption first bound (addRank first n prev) ↔ qualifies first bound n ∨ goodOption first bound prev := by
  cases prev <;> simp [goodOption, addRank, qualifies_select]

private def Holds (first : Bool) (pairs : List (State × Nat)) (s : State) (bound : Nat) : Prop :=
  ∃ n, (s, n) ∈ pairs ∧ qualifies first bound n

private theorem holds_cons {s t : State} {bound n : Nat} {xs : List (State × Nat)} :
    Holds first ((t,n) :: xs) s bound ↔ (s = t ∧ qualifies first bound n) ∨ Holds first xs s bound := by
  constructor
  · rintro ⟨k, hk, h⟩
    rcases List.mem_cons.mp hk with eq | rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨k, rest, h⟩
  · rintro (⟨rfl, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨n, List.mem_cons_self .., h⟩
    · exact ⟨k, List.mem_cons_of_mem _ hk, h⟩

private theorem holds_append {xs ys : List (State × Nat)} {s : State} :
    Holds first (xs ++ ys) s bound ↔ Holds first xs s bound ∨ Holds first ys s bound := by
  constructor
  · rintro ⟨n, h, hn⟩
    rcases mem_append.mp h with h | h
    · exact Or.inl ⟨n, h, hn⟩
    · exact Or.inr ⟨n, h, hn⟩
  · rintro (⟨n, h, hn⟩ | ⟨n, h, hn⟩)
    · exact ⟨n, mem_append.mpr (Or.inl h), hn⟩
    · exact ⟨n, mem_append.mpr (Or.inr h), hn⟩

private def extreme [DecidableEq State] (first : Bool) (s : State) : List (State × Nat) → Option Nat
  | [] => none
  | (t,n) :: xs => if s = t then addRank first n (extreme first s xs) else extreme first s xs

private theorem extreme_correct [DecidableEq State] (first : Bool) (s : State) (bound : Nat)
    (xs : List (State × Nat)) : goodOption first bound (extreme first s xs) ↔ Holds first xs s bound := by
  induction xs with
  | nil => simp [extreme, goodOption, Holds]
  | cons entry xs ih =>
    rcases entry with ⟨t,n⟩
    by_cases h : s = t
    · subst t; simp [extreme, good_addRank, holds_cons, ih]
    · simp [extreme, h, holds_cons, ih]

private def tabulate (f : State → Option Nat) : List State → List (State × Nat)
  | [] => []
  | s :: rest => match f s with
    | none => tabulate f rest
    | some n => (s,n) :: tabulate f rest

private theorem mem_tabulate (f : State → Option Nat) (states : List State) (s : State) (n : Nat) :
    (s,n) ∈ tabulate f states ↔ s ∈ states ∧ f s = some n := by
  induction states with
  | nil => simp [tabulate]
  | cons t rest ih =>
    cases h : f t with
    | none =>
      simp only [tabulate, h, ih, List.mem_cons]
      constructor
      · rintro ⟨hs, hn⟩; exact ⟨Or.inr hs, hn⟩
      · rintro ⟨rfl | hm, hn⟩
        · simp [h] at hn
        · exact ⟨hm, hn⟩
    | some k =>
      simp only [tabulate, h, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hm, hn⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hm, hn⟩
      · rintro ⟨rfl | hm, hn⟩
        · exact Or.inl ⟨rfl, Option.some.inj (hn.symm.trans h)⟩
        · exact Or.inr ⟨hm, hn⟩

private def compress [DecidableEq State] (states : List State) (first : Bool) (pairs : List (State × Nat)) :=
  tabulate (fun s => extreme first s pairs) states

private theorem holds_compress [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (first : Bool) (pairs : List (State × Nat)) (s : State) (bound : Nat) :
    Holds first (compress states first pairs) s bound ↔ Holds first pairs s bound := by
  change (∃ n, (s,n) ∈ tabulate (fun s => extreme first s pairs) states ∧ _) ↔ _
  simp only [mem_tabulate, all, true_and]
  exact extreme_correct first s bound pairs

private def localRank (s : State) : Option Nat → List (State × Nat)
  | none => []
  | some n => [(s,n)]

private def Exact (first : Bool) (atState : P → State) (atRank : P → Nat) (s : State) (bound : Nat) :=
  ∃ p, atState p = s ∧ qualifies first bound (atRank p)

private theorem holds_local (first : Bool) (rank : Option Nat) (t s : State) (bound : Nat) :
    Holds first (localRank t rank) s bound ↔ Exact first (fun _ : Here rank => t) Subtype.val s bound := by
  cases rank with
  | none =>
    constructor
    · simp [localRank, Holds]
    · rintro ⟨⟨n, h⟩, _⟩; cases h
  | some n =>
    simp only [localRank, holds_cons]
    constructor
    · rintro (⟨e, h⟩ | ⟨j, hj, _⟩)
      · exact ⟨⟨n, rfl⟩, e.symm, h⟩
      · cases hj
    · rintro ⟨⟨j, e⟩, h, k⟩
      cases e
      exact Or.inl ⟨h.symm, k⟩

private def lift (f : State → State) (xs : List (State × Nat)) :=
  xs.map (fun (s,n) => (f s,n))

private theorem holds_lift (f : State → State) (xs : List (State × Nat)) (s : State) :
    Holds first (lift f xs) s bound ↔ ∃ t, f t = s ∧ Holds first xs t bound := by
  constructor
  · rintro ⟨n,h,le⟩
    rcases List.mem_map.mp h with ⟨⟨t,j⟩,ht,eq⟩
    change (f t,j) = (s,n) at eq
    have est : f t = s := congrArg Prod.fst eq
    have enj : j = n := congrArg Prod.snd eq
    subst j
    exact ⟨t, est, n, ht, le⟩
  · rintro ⟨t,rfl,n,ht,le⟩
    exact ⟨n, List.mem_map.mpr ⟨(t,n), ht, rfl⟩, le⟩

private def cross (f : State → State → State) (hi lo : List (State × Nat)) : List State :=
  hi.bind (fun (s,a) => lo.bind (fun (t,b) => if b ≤ a then [f s t] else []))

private theorem mem_cross (f : State → State → State) (hi lo : List (State × Nat)) (s : State) :
    s ∈ cross f hi lo ↔ ∃ i j k, f i j = s ∧ Holds true hi i k ∧ Holds false lo j k := by
  constructor
  · intro h
    rcases mem_bind.mp h with ⟨⟨i,a⟩, ha, h⟩
    rcases mem_bind.mp h with ⟨⟨j,b⟩, hb, h⟩
    change s ∈ (if b ≤ a then [f i j] else []) at h
    by_cases le : b ≤ a
    · have eq : s = f i j := by simpa [le, List.mem_cons] using h
      exact ⟨i,j,b,eq.symm,⟨a,ha,le⟩,⟨b,hb,Nat.le_refl b⟩⟩
    · simp [le] at h
  · rintro ⟨i,j,k,rfl,⟨a,ha,ka⟩,⟨b,hb,bk⟩⟩
    have le : b ≤ a := Nat.le_trans bk ka
    apply mem_bind.mpr
    refine ⟨(i,a),ha,mem_bind.mpr ⟨(j,b),hb,?_⟩⟩
    simp [le]

private theorem cross_exact (f : State → State → State) (hi lo : List (State × Nat))
    (fp : P → State) (fq : Q → State) (hp : P → Nat) (hq : Q → Nat)
    (first : ∀ s k, Holds true hi s k ↔ Exact true fp hp s k)
    (second : ∀ s k, Holds false lo s k ↔ Exact false fq hq s k) (s : State) :
    s ∈ cross f hi lo ↔ ∃ p q, f (fp p) (fq q) = s ∧ hq q ≤ hp p := by
  rw [mem_cross]
  constructor
  · rintro ⟨i,j,k,eq,ha,hb⟩
    rcases (first i k).mp ha with ⟨p,rfl,ka⟩
    rcases (second j k).mp hb with ⟨q,rfl,bk⟩
    exact ⟨p,q,eq,Nat.le_trans bk ka⟩
  · rintro ⟨p,q,rfl,le⟩
    exact ⟨fp p,fq q,hq q,rfl,(first _ _).mpr ⟨p,rfl,le⟩,(second _ _).mpr ⟨q,rfl,Nat.le_refl _⟩⟩

structure Summary (State : Type v) where
  unmarked : State
  one : Bool → List (State × Nat)
  bad : List State

private def nodeBad (atBoth : State) (rank : Option Nat) :=
  match rank with
  | none => []
  | some _ => [atBoth]

private theorem mem_nodeBad (target s : State) (rank : Option Nat) :
    s ∈ nodeBad target rank ↔ ∃ _ : Here rank, target = s := by
  cases rank with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨⟨n,h⟩,_⟩; cases h
  | some n =>
    constructor
    · intro h
      have eq : s = target := by simpa [nodeBad, List.mem_cons] using h
      exact ⟨⟨n,rfl⟩,eq.symm⟩
    · rintro ⟨_,rfl⟩
      exact List.mem_cons_self ..

private def stateSet [DecidableEq State] (xs : List State) : List State → List State
  | [] => []
  | s :: rest => if s ∈ xs then s :: stateSet xs rest else stateSet xs rest

private theorem mem_stateSet [DecidableEq State] (xs states : List State) (s : State) :
    s ∈ stateSet xs states ↔ s ∈ states ∧ s ∈ xs := by
  induction states with
  | nil => simp [stateSet]
  | cons t rest ih =>
    by_cases h : t ∈ xs
    · simp only [stateSet, h, if_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hr,hx⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hr,hx⟩
      · rintro ⟨rfl | hr, hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hr,hx⟩
    · simp only [stateSet, h, if_false, List.mem_cons, ih]
      constructor
      · rintro ⟨hr,hx⟩; exact ⟨Or.inr hr,hx⟩
      · rintro ⟨rfl | hr,hx⟩
        · exact False.elim (h hx)
        · exact ⟨hr,hx⟩

private def leafSummary (a : Automaton Label State) (label : Label) (rank : Option Nat) : Summary State :=
  ⟨a.leaf label 0, fun which => localRank (a.leaf label (mark which)) rank, nodeBad (a.leaf label 3) rank⟩

private def merge [DecidableEq State] (states : List State) (a : Automaton Label State)
    (label : Label) (rank : Option Nat) (l r : Summary State) : Summary State :=
  let cell := a.branch label
  let left := fun m s => cell m s r.unmarked
  let right := fun m s => cell m l.unmarked s
  let anchor := localRank l.unmarked rank
  ⟨cell 0 l.unmarked r.unmarked,
    fun which => compress states which (localRank (cell (mark which) l.unmarked r.unmarked) rank ++
      lift (left 0) (l.one which) ++ lift (right 0) (r.one which)),
    stateSet (nodeBad (cell 3 l.unmarked r.unmarked) rank ++
    l.bad.map (left 0) ++ r.bad.map (right 0) ++
    cross (fun s t => cell 0 s t) (l.one true) (r.one false) ++
    cross (fun s t => cell 0 t s) (r.one true) (l.one false) ++
    cross (fun _ t => left 1 t) anchor (l.one false) ++
    cross (fun _ t => right 1 t) anchor (r.one false) ++
    cross (fun s _ => left 2 s) (l.one true) anchor ++
    cross (fun s _ => right 2 s) (r.one true) anchor) states⟩

def summarize [DecidableEq State] (states : List State) (a : Automaton Label State) : Tree Label → Summary State
  | .leaf label rank => leafSummary a label rank
  | .branch label rank l r => merge states a label rank (summarize states a l) (summarize states a r)

@[simp] theorem summarize_plain [DecidableEq State] (states : List State) (a : Automaton Label State)
    (t : Tree Label) : (summarize states a t).unmarked = plain a t := by
  induction t with
  | leaf label rank => rfl
  | branch label rank l r ihL ihR => simp [summarize, merge, plain, ihL, ihR]

private theorem summarize_one [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (a : Automaton Label State) (which : Bool) (t : Tree Label) (s : State) (bound : Nat) :
    Holds which ((summarize states a t).one which) s bound ↔ Exact which (single a which t) (value t) s bound := by
  induction t generalizing s with
  | leaf label rank =>
    exact holds_local which rank (a.leaf label (mark which)) s bound
  | branch label rank l r ihL ihR =>
    simp only [summarize, merge, summarize_plain, holds_compress states all, holds_append, holds_local,
      holds_lift, ihL, ihR, or_assoc]
    constructor
    · rintro (⟨p,e,h⟩ | ⟨t,e,p,rfl,h⟩ | ⟨t,e,p,rfl,h⟩)
      · exact ⟨Sum.inl p,e,h⟩
      · exact ⟨Sum.inr (Sum.inl p),e,h⟩
      · exact ⟨Sum.inr (Sum.inr p),e,h⟩
    · rintro ⟨p,e,h⟩
      rcases p with p | (p | p)
      · exact Or.inl ⟨p,e,h⟩
      · exact Or.inr (Or.inl ⟨_,e,p,rfl,h⟩)
      · exact Or.inr (Or.inr ⟨_,e,p,rfl,h⟩)

theorem first_threshold [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (a : Automaton Label State) (t : Tree Label) (s : State) (bound : Nat) :
    (∃ n, (s,n) ∈ (summarize states a t).one true ∧ bound ≤ n) ↔
    (∃ p : Point t, single a true t p = s ∧ bound ≤ value t p) :=
  summarize_one states all a true t s bound

theorem second_threshold [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (a : Automaton Label State) (t : Tree Label) (s : State) (bound : Nat) :
    (∃ n, (s,n) ∈ (summarize states a t).one false ∧ n ≤ bound) ↔
    (∃ p : Point t, single a false t p = s ∧ value t p ≤ bound) :=
  summarize_one states all a false t s bound

private theorem stored_rank_unique [DecidableEq State] (states : List State)
    (a : Automaton Label State) (t : Tree Label) (which : Bool) (s : State) {n m : Nat}
    (hn : (s,n) ∈ (summarize states a t).one which) (hm : (s,m) ∈ (summarize states a t).one which) : n = m := by
  cases t with
  | leaf label rank =>
    cases rank with
    | none => cases hn
    | some k =>
      simp [summarize, leafSummary, localRank, List.mem_cons] at hn hm
      exact hn.2.trans hm.2.symm
  | branch label rank l r =>
    simp only [summarize, merge, compress, mem_tabulate] at hn hm
    exact Option.some.inj (hn.2.symm.trans hm.2)

theorem stored_first_maximum [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (a : Automaton Label State) (t : Tree Label) (s : State) (n : Nat)
    (stored : (s,n) ∈ (summarize states a t).one true) :
    (∃ p : Point t, single a true t p = s ∧ value t p = n) ∧
    (∀ p : Point t, single a true t p = s → value t p ≤ n) := by
  have upper : ∀ p : Point t, single a true t p = s → value t p ≤ n := by
    intro p eq
    rcases (first_threshold states all a t s (value t p)).mpr ⟨p,eq,Nat.le_refl _⟩ with ⟨m,hm,le⟩
    have same := stored_rank_unique states a t true s stored hm
    subst m
    exact le
  rcases (first_threshold states all a t s n).mp ⟨n,stored,Nat.le_refl _⟩ with ⟨p,eq,le⟩
  exact ⟨⟨p,eq,Nat.le_antisymm (upper p eq) le⟩,upper⟩

theorem stored_second_minimum [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (a : Automaton Label State) (t : Tree Label) (s : State) (n : Nat)
    (stored : (s,n) ∈ (summarize states a t).one false) :
    (∃ p : Point t, single a false t p = s ∧ value t p = n) ∧
    (∀ p : Point t, single a false t p = s → n ≤ value t p) := by
  have lower : ∀ p : Point t, single a false t p = s → n ≤ value t p := by
    intro p eq
    rcases (second_threshold states all a t s (value t p)).mpr ⟨p,eq,Nat.le_refl _⟩ with ⟨m,hm,le⟩
    have same := stored_rank_unique states a t false s stored hm
    subst m
    exact le
  rcases (second_threshold states all a t s n).mp ⟨n,stored,Nat.le_refl _⟩ with ⟨p,eq,le⟩
  exact ⟨⟨p,eq,Nat.le_antisymm le (lower p eq)⟩,lower⟩

def ViolatingState (a : Automaton Label State) (t : Tree Label) (s : State) : Prop :=
  ∃ p q : Point t, double a t p q = s ∧ value t q ≤ value t p

theorem summarize_bad [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (a : Automaton Label State) (t : Tree Label) (s : State) :
    s ∈ (summarize states a t).bad ↔ ViolatingState a t s := by
  induction t generalizing s with
  | leaf label rank =>
    simp only [summarize, leafSummary, mem_nodeBad, ViolatingState]
    constructor
    · rintro ⟨p,e⟩; exact ⟨p,p,e,Nat.le_refl _⟩
    · rintro ⟨p,_,e,_⟩; exact ⟨p,e⟩
  | branch label rank l r ihL ihR =>
    have oneL := fun which => summarize_one states all a which l
    have oneR := fun which => summarize_one states all a which r
    have root := fun which s bound => holds_local which rank (plain a l) s bound
    simp only [summarize, merge, summarize_plain, mem_stateSet, all, true_and, mem_append, mem_nodeBad, or_assoc,
      List.mem_map, ihL, ihR, ViolatingState,
      cross_exact _ _ _ _ _ _ _ (oneL true) (oneR false),
      cross_exact _ _ _ _ _ _ _ (oneR true) (oneL false),
      cross_exact _ _ _ _ _ _ _ (root true) (oneL false),
      cross_exact _ _ _ _ _ _ _ (root true) (oneR false),
      cross_exact _ _ _ _ _ _ _ (oneL true) (root false),
      cross_exact _ _ _ _ _ _ _ (oneR true) (root false)]
    constructor
    · rintro (⟨p,e⟩ | ⟨_,⟨p,q,rfl,h⟩,e⟩ | ⟨_,⟨p,q,rfl,h⟩,e⟩ | ⟨p,q,e,h⟩ | ⟨p,q,e,h⟩ |
        ⟨p,q,e,h⟩ | ⟨p,q,e,h⟩ | ⟨p,q,e,h⟩ | ⟨p,q,e,h⟩)
      · exact ⟨.inl p,.inl p,e,Nat.le_refl _⟩
      · exact ⟨.inr (.inl p),.inr (.inl q),e,h⟩
      · exact ⟨.inr (.inr p),.inr (.inr q),e,h⟩
      · exact ⟨.inr (.inl p),.inr (.inr q),e,h⟩
      · exact ⟨.inr (.inr p),.inr (.inl q),e,h⟩
      · exact ⟨.inl p,.inr (.inl q),e,h⟩
      · exact ⟨.inl p,.inr (.inr q),e,h⟩
      · exact ⟨.inr (.inl p),.inl q,e,h⟩
      · exact ⟨.inr (.inr p),.inl q,e,h⟩
    · rintro ⟨p,q,e,h⟩
      rcases p with p | (p | p) <;> rcases q with q | (q | q)
      · exact Or.inl ⟨p,e⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,e,h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,e,h⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,e,h⟩)))))))
      · exact Or.inr (Or.inl ⟨_,⟨p,q,rfl,h⟩,e⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,e,h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p,q,e,h⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,e,h⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨_,⟨p,q,rfl,h⟩,e⟩))

/-- The computed root test finds an accepted violation exactly when one exists. -/
theorem accepted_violation [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (a : Automaton Label State) (t : Tree Label) (accept : State → Bool) :
    (summarize states a t).bad.any accept = true ↔
    ∃ p q : Point t, accept (double a t p q) = true ∧ value t q ≤ value t p := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s,mem,h⟩
    rcases (summarize_bad states all a t s).mp mem with ⟨p,q,rfl,le⟩
    exact ⟨p,q,h,le⟩
  · rintro ⟨p,q,h,le⟩
    exact ⟨double a t p q,(summarize_bad states all a t _).mpr ⟨p,q,rfl,le⟩,h⟩

theorem all_accepted_strict [DecidableEq State] (states : List State) (all : ∀ s : State, s ∈ states)
    (a : Automaton Label State) (t : Tree Label) (accept : State → Bool) :
    (summarize states a t).bad.any accept = false ↔
    ∀ p q : Point t, accept (double a t p q) = true → value t p < value t q := by
  constructor
  · intro noBad p q accepted
    by_cases h : value t p < value t q
    · exact h
    · have bad := (accepted_violation states all a t accept).mpr ⟨p,q,accepted,Nat.le_of_not_gt h⟩
      rw [noBad] at bad
      cases bad
  · intro strict
    cases h : (summarize states a t).bad.any accept with
    | false => rfl
    | true =>
      obtain ⟨p,q,accepted,le⟩ := (accepted_violation states all a t accept).mp h
      exact False.elim (Nat.not_lt_of_ge le (strict p q accepted))

end FifoMarkers

#print axioms FifoMarkers.stored_first_maximum
#print axioms FifoMarkers.stored_second_minimum
#print axioms FifoMarkers.summarize_bad
#print axioms FifoMarkers.accepted_violation
#print axioms FifoMarkers.all_accepted_strict
