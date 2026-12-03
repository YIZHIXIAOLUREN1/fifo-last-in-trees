import Init

/-! FIFO last-in orders for a fixed discovery map and same-layer orientation.
    This formalizes the queue and comparison equivalences in §1 of
    `fifo-treewidth.md`. The input consists of graph adjacency, layer labels,
    the two parent maps, and an output indexed by its order. -/

namespace LastIn.Fifo

variable {V : Type}

/-- Concatenate batches in the order in which their parents are dequeued. -/
def expand (batch : V → List V) : List V → List V
  | [] => []
  | u :: front => batch u ++ expand batch front

theorem expand_append (batch : V → List V) (xs ys : List V) :
    expand batch (xs ++ ys) = expand batch xs ++ expand batch ys := by
  induction xs with
  | nil => rfl
  | cons u xs ih => simp [expand, ih, List.append_assoc]

/-- A FIFO run removes the head and appends its discovery batch at the tail. -/
inductive QueueRun (batch : V → List V) : List V → List V → Prop
  | done : QueueRun batch [] []
  | step {u rest output} : QueueRun batch (rest ++ batch u) output →
      QueueRun batch (u :: rest) (u :: output)

/-- Draining an existing front enqueues its batches behind everything pending. -/
theorem drainFront (batch : V → List V) (front back output : List V) :
    QueueRun batch (front ++ back) output ↔
    ∃ tail, output = front ++ tail ∧ QueueRun batch (back ++ expand batch front) tail := by
  induction front generalizing back output with
  | nil =>
    simp only [List.nil_append, expand, List.append_nil]
    constructor
    · intro run
      exact ⟨output, rfl, run⟩
    · rintro ⟨tail, rfl, run⟩
      exact run
  | cons u front ih =>
    constructor
    · intro run
      cases run with
      | step next =>
        change QueueRun batch ((front ++ back) ++ batch u) _ at next
        rw [List.append_assoc] at next
        obtain ⟨tail, eq, suffix⟩ := (ih (back ++ batch u) _).mp next
        refine ⟨tail, congrArg (List.cons u) eq, ?_⟩
        simpa [expand, List.append_assoc] using suffix
    · rintro ⟨tail, rfl, suffix⟩
      apply QueueRun.step
      change QueueRun batch ((front ++ back) ++ batch u) _
      rw [List.append_assoc]
      exact (ih (back ++ batch u) _).mpr
        ⟨tail, rfl, by simpa [expand, List.append_assoc] using suffix⟩

/-- A complete layer consists of exactly the batches from the preceding one. -/
inductive LayerRun (batch : V → List V) : List V → List (List V) → Prop
  | done : LayerRun batch [] []
  | wave {front waves} : front ≠ [] → LayerRun batch (expand batch front) waves →
      LayerRun batch front (front :: waves)

def flatten : List (List V) → List V
  | [] => []
  | front :: rest => front ++ flatten rest

theorem queueRun_iff_layerRun {batch : V → List V} {initial output : List V} :
    QueueRun batch initial output ↔
    ∃ waves, LayerRun batch initial waves ∧ flatten waves = output := by
  constructor
  · intro run
    have build : ∀ n (initial output : List V), output.length = n →
        QueueRun batch initial output →
        ∃ waves, LayerRun batch initial waves ∧ flatten waves = output := by
      intro n
      induction n using Nat.strongInductionOn with
      | ind n ih =>
        intro initial output len run
        cases initial with
        | nil =>
          cases run
          exact ⟨[], LayerRun.done, rfl⟩
        | cons u front =>
          have pending : QueueRun batch ((u :: front) ++ []) output := by simpa using run
          obtain ⟨tail, eq, suffix⟩ := (drainFront batch (u :: front) [] output).mp pending
          have shorter : tail.length < n := by
            rw [eq, List.length_append] at len
            simp only [List.length_cons] at len
            omega
          obtain ⟨waves, rest, waveEq⟩ := ih tail.length shorter (expand batch (u :: front))
            tail rfl (by simpa using suffix)
          refine ⟨(u :: front) :: waves, LayerRun.wave (by intro h; cases h) rest, ?_⟩
          rw [flatten, waveEq, eq]
    exact build output.length initial output rfl run
  · rintro ⟨waves, layers, rfl⟩
    induction layers with
    | done => exact QueueRun.done
    | @wave front waves _ _ ih =>
      have run := (drainFront batch front [] (front ++ flatten waves)).mpr
        ⟨flatten waves, rfl, by simpa using ih⟩
      simpa [flatten] using run

/-- Relative order witnessed by two distinct occurrences in a list. -/
def Before (u v : V) (xs : List V) : Prop :=
  ∃ pre middle suffix, xs = pre ++ (u :: (middle ++ v :: suffix))

private theorem split_of_mem {x : V} {xs : List V} (mem : x ∈ xs) :
    ∃ first last, xs = first ++ x :: last := by
  induction xs with
  | nil => cases mem
  | cons u tail ih =>
    rcases List.mem_cons.mp mem with eq | rest
    · subst u
      exact ⟨[], tail, rfl⟩
    · obtain ⟨first, last, h⟩ := ih rest
      exact ⟨u :: first, last, congrArg (List.cons u) h⟩

theorem childBefore_of_parentBefore {batch : V → List V} {front : List V} {p q x y : V}
    (order : Before p q front) (hx : x ∈ batch p) (hy : y ∈ batch q) :
    Before x y (expand batch front) := by
  obtain ⟨pre, middle, suffix, rfl⟩ := order
  obtain ⟨px, sx, bx⟩ := split_of_mem hx
  obtain ⟨py, sy, by'⟩ := split_of_mem hy
  refine ⟨expand batch pre ++ px, sx ++ expand batch middle ++ py,
    sy ++ expand batch suffix, ?_⟩
  simp only [expand_append, expand, bx, by']
  simp [List.append_assoc]

structure Indexed (rank : V → Nat) (output : List V) : Prop where
  covers : ∀ v, v ∈ output
  before : ∀ u v, Before u v output ↔ rank u < rank v

private theorem mem_append_iff {v : V} {xs ys : List V} :
    v ∈ xs ++ ys ↔ v ∈ xs ∨ v ∈ ys := by
  induction xs with
  | nil => simp
  | cons u rest ih => simp [List.mem_cons, ih, or_assoc]

private theorem prefix_iff_rank {rank : V → Nat} {output pre tail : List V} {u : V}
    (indexed : Indexed rank output) (split : output = pre ++ u :: tail) (v : V) :
    v ∈ pre ↔ rank v < rank u := by
  constructor
  · intro mem
    obtain ⟨left, right, eq⟩ := split_of_mem mem
    apply (indexed.before v u).mp
    exact ⟨left, right, tail, by rw [split, eq]; simp [List.append_assoc]⟩
  · intro early
    have mem := indexed.covers v
    rw [split] at mem
    rcases mem_append_iff.mp mem with done | unprocessed
    · exact done
    · rcases List.mem_cons.mp unprocessed with eq | later
      · rw [eq] at early
        exact False.elim (Nat.lt_irrefl _ early)
      · obtain ⟨left, right, eq⟩ := split_of_mem later
        have before := (indexed.before u v).mp ⟨pre, left, right, by rw [split, eq]⟩
        omega

def FreshScanned (edge : V → V → Prop) (root : V) (scanned : List V) (u v : V) : Prop :=
  edge u v ∧ v ≠ root ∧ ∀ w, w ∈ scanned → ¬ edge w v

def FreshAt (edge : V → V → Prop) (root : V) (rank : V → Nat) (u v : V) : Prop :=
  edge u v ∧ v ≠ root ∧ ∀ w, rank w < rank u → ¬ edge w v

theorem freshAt_unique {edge : V → V → Prop} {root u w v : V} {rank : V → Nat}
    (injective : ∀ {x y}, rank x = rank y → x = y)
    (one : FreshAt edge root rank u v) (other : FreshAt edge root rank w v) : u = w := by
  by_cases same : rank u = rank w
  · exact injective same
  · rcases Nat.lt_or_gt_of_ne same with before | after
    · exact False.elim (other.2.2 u before one.1)
    · exact False.elim (one.2.2 w after other.1)

private theorem freshScanned_iff_freshAt {edge : V → V → Prop} {root u v : V}
    {rank : V → Nat} {output pre tail : List V} (indexed : Indexed rank output)
    (split : output = pre ++ u :: tail) :
    FreshScanned edge root pre u v ↔ FreshAt edge root rank u v := by
  constructor
  · rintro ⟨adj, nr, fresh⟩
    exact ⟨adj, nr, fun w early => fresh w ((prefix_iff_rank indexed split w).mpr early)⟩
  · rintro ⟨adj, nr, fresh⟩
    exact ⟨adj, nr, fun w mem => fresh w ((prefix_iff_rank indexed split w).mp mem)⟩

/-- Graph replay: `scanned` is the processed prefix, and the root is already
    discovered. Each batch is a list of precisely the fresh neighbors. -/
inductive GraphQueueRun (edge : V → V → Prop) (root : V) (batch : V → List V) :
    List V → List V → List V → Prop
  | done {scanned} : GraphQueueRun edge root batch scanned [] []
  | step {scanned u rest output} :
      (∀ v, v ∈ batch u ↔ FreshScanned edge root scanned u v) →
      (∀ v, ¬ Before v v (batch u)) →
      GraphQueueRun edge root batch (scanned ++ [u]) (rest ++ batch u) output →
      GraphQueueRun edge root batch scanned (u :: rest) (u :: output)

theorem graphQueue_iff_freshAt {edge : V → V → Prop} {root : V} {batch : V → List V}
    {rank : V → Nat} {output : List V} (indexed : Indexed rank output)
    (queue : QueueRun batch [root] output) (clean : ∀ u v, ¬ Before v v (batch u)) :
    GraphQueueRun edge root batch [] [root] output ↔
    ∀ u v, v ∈ batch u ↔ FreshAt edge root rank u v := by
  constructor
  · intro replay
    have seek : ∀ pre next rest, GraphQueueRun edge root batch pre next rest →
        output = pre ++ rest → ∀ u, u ∈ rest → ∀ v, v ∈ batch u ↔ FreshAt edge root rank u v := by
      intro pre next rest run
      induction run with
      | done =>
        intro _ _ mem
        cases mem
      | @step pre cur _ rest fresh _ _ ih =>
        intro eq u mem v
        rcases List.mem_cons.mp mem with head | later
        · subst u
          exact (fresh v).trans (freshScanned_iff_freshAt indexed eq)
        · apply ih _ u later v
          simpa [List.append_assoc] using eq
    exact fun u v => seek [] [root] output replay rfl u (indexed.covers u) v
  · intro fresh
    have build : ∀ next rest, QueueRun batch next rest → ∀ pre,
        output = pre ++ rest → GraphQueueRun edge root batch pre next rest := by
      intro next rest run
      induction run with
      | done => exact fun _ _ => GraphQueueRun.done
      | @step cur next rest _ ih =>
        intro pre eq
        refine GraphQueueRun.step (fun v => (fresh cur v).trans
          (freshScanned_iff_freshAt indexed eq).symm) (clean cur) (ih (pre ++ [cur]) ?_)
        simpa [List.append_assoc] using eq
    exact build [root] output queue [] rfl

structure BFSLevels (root : V) (edge : V → V → Prop) (level : V → Nat) : Prop where
  rootZero : level root = 0
  onlyRoot : ∀ v, level v = 0 → v = root
  edgeStep : ∀ u v, edge u v → level v ≤ level u + 1

structure LayeredRanks (level rank : V → Nat) : Prop where
  injective : ∀ {u v}, rank u = rank v → u = v
  shallowFirst : ∀ u v, level u < level v → rank u < rank v

/-- The candidate discovery parent of a nonroot lies in the previous layer. -/
def PreviousParent (root : V) (edge : V → V → Prop) (level : V → Nat) (first : V → V) : Prop :=
  ∀ v, v ≠ root → edge (first v) v ∧ level (first v) + 1 = level v

def FirstComparisons (root : V) (edge : V → V → Prop) (level rank : V → Nat)
    (first : V → V) : Prop :=
  ∀ v u, v ≠ root → edge u v → level u + 1 = level v → u ≠ first v → rank (first v) < rank u

theorem freshAt_iff_firstComparisons {root : V} {edge : V → V → Prop} {level rank : V → Nat}
    {first : V → V} (levels : BFSLevels root edge level) (ordered : LayeredRanks level rank)
    (parent : PreviousParent root edge level first) :
    (∀ u v, FreshAt edge root rank u v ↔ v ≠ root ∧ first v = u) ↔
    FirstComparisons root edge level rank first := by
  constructor
  · intro exactFirst v u nr adj _ diff
    have fresh := (exactFirst (first v) v).mpr ⟨nr, rfl⟩
    have neq : rank (first v) ≠ rank u := fun eq => diff (ordered.injective eq).symm
    rcases Nat.lt_or_gt_of_ne neq with good | bad
    · exact good
    · exact False.elim (fresh.2.2 u bad adj)
  · intro before u v
    constructor
    · rintro ⟨adj, nr, fresh⟩
      refine ⟨nr, ?_⟩
      by_cases eq : u = first v
      · exact eq.symm
      · have f := parent v nr
        have early : rank (first v) < rank u := by
          by_cases prev : level u + 1 = level v
          · exact before v u nr adj prev eq
          · apply ordered.shallowFirst
            have bound := levels.edgeStep u v adj
            omega
        exact False.elim (fresh (first v) early f.1)
    · rintro ⟨nr, rfl⟩
      have f := parent v nr
      refine ⟨f.1, nr, ?_⟩
      intro w early adj
      have bound := levels.edgeStep w v adj
      have atLevel := f.2
      have le : level w ≤ level (first v) := by
        by_cases lt : level (first v) < level w
        · have bad := ordered.shallowFirst (first v) w lt
          omega
        · omega
      have diff : w ≠ first v := by
        intro eq
        rw [eq] at early
        exact Nat.lt_irrefl _ early
      have bad := before v w nr adj (by omega) diff
      omega

structure Directions (edge : V → V → Prop) (level : V → Nat) (direction : V → V → Prop) : Prop where
  supported : ∀ u v, direction u v → edge u v ∧ level u = level v
  covered : ∀ u v, edge u v → level u = level v → direction u v ∨ direction v u

def DirectionComparisons (direction : V → V → Prop) (rank : V → Nat) : Prop :=
  ∀ u v, direction u v → rank u < rank v

def Incoming (edge : V → V → Prop) (level : V → Nat) (direction : V → V → Prop)
    (u v : V) : Prop := (edge u v ∧ level u < level v) ∨ direction u v

theorem incoming_iff_earlier {edge direction : V → V → Prop} {level rank : V → Nat}
    (ordered : LayeredRanks level rank) (choice : Directions edge level direction)
    (fixed : DirectionComparisons direction rank) (u v : V) :
    Incoming edge level direction u v ↔ edge u v ∧ rank u < rank v := by
  constructor
  · intro h
    rcases h with ⟨adj, lt⟩ | dir
    · exact ⟨adj, ordered.shallowFirst u v lt⟩
    · exact ⟨(choice.supported u v dir).1, fixed u v dir⟩
  · rintro ⟨adj, early⟩
    by_cases lt : level u < level v
    · exact Or.inl ⟨adj, lt⟩
    · have le : level u ≤ level v := by
        by_cases reverse : level v < level u
        · have := ordered.shallowFirst v u reverse
          omega
        · omega
      rcases choice.covered u v adj (by omega) with dir | reverse
      · exact Or.inr dir
      · have := fixed v u reverse
        omega

theorem sameLayerDirection_iff_earlier {edge direction : V → V → Prop} {level rank : V → Nat}
    (ordered : LayeredRanks level rank) (choice : Directions edge level direction)
    (fixed : DirectionComparisons direction rank) {u v : V} (same : level u = level v) :
    direction u v ↔ edge u v ∧ rank u < rank v := by
  constructor
  · intro dir
    exact ⟨(choice.supported u v dir).1, fixed u v dir⟩
  · intro earlier
    rcases (incoming_iff_earlier ordered choice fixed u v).mpr earlier with shallow | horizontal
    · exact False.elim (Nat.lt_irrefl _ (same ▸ shallow.2))
    · exact horizontal

def LastNeighbor (root : V) (edge : V → V → Prop) (rank : V → Nat) (parent : V → V) : Prop :=
  ∀ v, v ≠ root → edge (parent v) v ∧ rank (parent v) < rank v ∧
    ∀ u, edge u v → rank u < rank v → u ≠ parent v → rank u < rank (parent v)

def LastComparisons (root : V) (edge : V → V → Prop) (level rank : V → Nat)
    (direction : V → V → Prop) (parent : V → V) : Prop :=
  ∀ v, v ≠ root → Incoming edge level direction (parent v) v ∧ rank (parent v) < rank v ∧
    ∀ u, Incoming edge level direction u v → u ≠ parent v → rank u < rank (parent v)

theorem lastNeighbor_iff_lastComparisons {root : V} {edge direction : V → V → Prop} {level rank : V → Nat}
    {parent : V → V} (ordered : LayeredRanks level rank) (choice : Directions edge level direction)
    (fixed : DirectionComparisons direction rank) :
    LastNeighbor root edge rank parent ↔ LastComparisons root edge level rank direction parent := by
  constructor
  · intro last v nr
    obtain ⟨adj, earlier, maximal⟩ := last v nr
    refine ⟨(incoming_iff_earlier ordered choice fixed _ _).mpr ⟨adj, earlier⟩, earlier, ?_⟩
    intro u incoming diff
    obtain ⟨e, lt⟩ := (incoming_iff_earlier ordered choice fixed u v).mp incoming
    exact maximal u e lt diff
  · intro last v nr
    obtain ⟨incoming, earlier, maximal⟩ := last v nr
    have adj := ((incoming_iff_earlier ordered choice fixed _ _).mp incoming).1
    exact ⟨adj, earlier, fun u e lt diff =>
      maximal u ((incoming_iff_earlier ordered choice fixed _ _).mpr ⟨e, lt⟩) diff⟩

theorem fixedReplay_iff_localComparisons {root : V} {edge direction : V → V → Prop}
    {level rank : V → Nat} {first last : V → V} {batch : V → List V} {output : List V}
    (levels : BFSLevels root edge level) (ordered : LayeredRanks level rank)
    (discovery : PreviousParent root edge level first) (directions : Directions edge level direction)
    (indexed : Indexed rank output) (queue : QueueRun batch [root] output)
    (clean : ∀ u v, ¬ Before v v (batch u))
    (owners : ∀ u v, v ∈ batch u ↔ v ≠ root ∧ first v = u) :
    (GraphQueueRun edge root batch [] [root] output ∧ DirectionComparisons direction rank ∧
      LastNeighbor root edge rank last) ↔
    (FirstComparisons root edge level rank first ∧ DirectionComparisons direction rank ∧
      LastComparisons root edge level rank direction last) := by
  have actual := graphQueue_iff_freshAt (edge := edge) indexed queue clean
  have firstIff := freshAt_iff_firstComparisons levels ordered discovery
  constructor
  · rintro ⟨graph, direction, lastOk⟩
    have matching := actual.mp graph
    exact ⟨firstIff.mp fun u v => (matching u v).symm.trans (owners u v), direction,
      (lastNeighbor_iff_lastComparisons ordered directions direction).mp lastOk⟩
  · rintro ⟨firstOk, direction, lastOk⟩
    have matching := firstIff.mpr firstOk
    exact ⟨actual.mpr fun u v => (owners u v).trans (matching u v).symm, direction,
      (lastNeighbor_iff_lastComparisons ordered directions direction).mpr lastOk⟩

private theorem notRoot_of_distinct_same_layer {root : V} {edge : V → V → Prop} {level : V → Nat}
    (levels : BFSLevels root edge level) {u v : V} (same : level u = level v) (diff : u ≠ v) :
    u ≠ root := by
  intro eq
  subst u
  exact diff (levels.onlyRoot v (same.symm.trans levels.rootZero)).symm

/-- At equal depths, children of distinct parents occupy ordered blocks. -/
def ParentBlocks (level rank : V → Nat) (first : V → V) : Prop :=
  ∀ u v, level u = level v → first u ≠ first v →
    (rank u < rank v ↔ rank (first u) < rank (first v))

theorem parentBlocks_of_layerExpansion {root : V} {edge : V → V → Prop} {level rank : V → Nat}
    {first : V → V} {batch : V → List V} (layers : Nat → List V)
    (levels : BFSLevels root edge level) (ordered : LayeredRanks level rank)
    (discovery : PreviousParent root edge level first)
    (nextLayer : ∀ d, layers (d + 1) = expand batch (layers d))
    (position : ∀ u v, level u = level v → (Before u v (layers (level u)) ↔ rank u < rank v))
    (child : ∀ v, v ≠ root → v ∈ batch (first v)) : ParentBlocks level rank first := by
  have lift : ∀ u v, level u = level v → u ≠ v → rank (first u) < rank (first v) → rank u < rank v := by
    intro u v same diff parentsBefore
    have hu := notRoot_of_distinct_same_layer levels same diff
    have hv := notRoot_of_distinct_same_layer levels same.symm diff.symm
    have du := (discovery u hu).2
    have dv := (discovery v hv).2
    have parentsSame : level (first u) = level (first v) := by omega
    have inList := (position (first u) (first v) parentsSame).mpr parentsBefore
    apply (position u v same).mp
    rw [← du, nextLayer]
    exact childBefore_of_parentBefore inList (child u hu) (child v hv)
  intro u v same different
  have diff : u ≠ v := fun h => different (congrArg first h)
  constructor
  · intro early
    have neq : rank (first u) ≠ rank (first v) := fun h => different (ordered.injective h)
    rcases Nat.lt_or_gt_of_ne neq with forward | backward
    · exact forward
    · have := lift v u same.symm diff.symm backward
      omega
  · exact lift u v same diff

private def Uniform (level : V → Nat) (depth : Nat) (front : List V) : Prop :=
  ∀ v, v ∈ front → level v = depth

private def UniformWaves (level : V → Nat) (depth : Nat) : List (List V) → Prop
  | [] => True
  | front :: waves => Uniform level depth front ∧ UniformWaves level (depth + 1) waves

private def waveAt : List (List V) → Nat → List V
  | [], _ => []
  | front :: _, 0 => front
  | _ :: waves, d + 1 => waveAt waves d

private theorem expand_mem {batch : V → List V} {front : List V} {v : V}
    (mem : v ∈ expand batch front) : ∃ p, p ∈ front ∧ v ∈ batch p := by
  induction front with
  | nil => cases mem
  | cons p rest ih =>
    change v ∈ batch p ++ expand batch rest at mem
    rcases mem_append_iff.mp mem with first | later
    · exact ⟨p, List.mem_cons.mpr (Or.inl rfl), first⟩
    · obtain ⟨parent, present, child⟩ := ih later
      exact ⟨parent, List.mem_cons.mpr (Or.inr present), child⟩

private theorem layerRun_uniform {batch : V → List V} {level : V → Nat}
    (down : ∀ u v, v ∈ batch u → level v = level u + 1) {initial : List V} {waves : List (List V)}
    (run : LayerRun batch initial waves) (depth : Nat) (uniform : Uniform level depth initial) :
    UniformWaves level depth waves := by
  induction run generalizing depth with
  | done => trivial
  | wave _ _ ih =>
    refine ⟨uniform, ih (depth + 1) ?_⟩
    intro v mem
    obtain ⟨p, here, child⟩ := expand_mem mem
    rw [down p v child, uniform p here]

private theorem layerRun_waveAt {batch : V → List V} {initial : List V} {waves : List (List V)}
    (run : LayerRun batch initial waves) :
    waveAt waves 0 = initial ∧ ∀ d, waveAt waves (d + 1) = expand batch (waveAt waves d) := by
  induction run with
  | done => exact ⟨rfl, fun _ => rfl⟩
  | wave _ _ ih =>
    refine ⟨rfl, ?_⟩
    intro d
    cases d with
    | zero => exact ih.1
    | succ d => exact ih.2 d

private theorem before_append_left {u v : V} {xs ys : List V} (before : Before u v xs) :
    Before u v (xs ++ ys) := by
  obtain ⟨pre, mid, post, rfl⟩ := before
  exact ⟨pre, mid, post ++ ys, by simp [List.append_assoc]⟩

private theorem before_append_right {u v : V} {xs ys : List V} (before : Before u v ys) :
    Before u v (xs ++ ys) := by
  obtain ⟨pre, mid, post, rfl⟩ := before
  exact ⟨xs ++ pre, mid, post, by simp [List.append_assoc]⟩

private theorem before_waveAt {u v : V} {waves : List (List V)} {d : Nat}
    (before : Before u v (waveAt waves d)) : Before u v (flatten waves) := by
  induction waves generalizing d with
  | nil => exact before
  | cons front rest ih =>
    cases d with
    | zero => exact before_append_left before
    | succ d => exact before_append_right (ih before)

private theorem in_waveAt {level : V → Nat} {waves : List (List V)} {d : Nat} {v : V}
    (uniform : UniformWaves level d waves) (mem : v ∈ flatten waves) :
    d ≤ level v ∧ v ∈ waveAt waves (level v - d) := by
  induction waves generalizing d with
  | nil => cases mem
  | cons front rest ih =>
    change v ∈ front ++ flatten rest at mem
    rcases mem_append_iff.mp mem with now | later
    · have depth := uniform.1 v now
      rw [depth, Nat.sub_self]
      exact ⟨Nat.le_refl _, now⟩
    · obtain ⟨le, child⟩ := ih uniform.2 later
      have difference : level v - d = (level v - (d + 1)) + 1 := by omega
      rw [difference]
      exact ⟨by omega, child⟩

private theorem before_or_before {u v : V} {xs : List V} (diff : u ≠ v)
    (hu : u ∈ xs) (hv : v ∈ xs) : Before u v xs ∨ Before v u xs := by
  induction xs with
  | nil => cases hu
  | cons head rest ih =>
    rcases List.mem_cons.mp hu with uhead | urest <;> rcases List.mem_cons.mp hv with vhead | vrest
    · exact False.elim (diff (uhead.trans vhead.symm))
    · subst head
      obtain ⟨mid, post, h⟩ := split_of_mem vrest
      exact Or.inl ⟨[], mid, post, by rw [h]; rfl⟩
    · subst head
      obtain ⟨mid, post, h⟩ := split_of_mem urest
      exact Or.inr ⟨[], mid, post, by rw [h]; rfl⟩
    · rcases ih urest vrest with early | late
      · exact Or.inl (before_append_right (xs := [head]) early)
      · exact Or.inr (before_append_right (xs := [head]) late)

private theorem beforeOfShallow {level : V → Nat} {waves : List (List V)} {d : Nat} {u v : V}
    (uniform : UniformWaves level d waves) (hu : u ∈ flatten waves) (hv : v ∈ flatten waves)
    (shallower : level u < level v) : Before u v (flatten waves) := by
  induction waves generalizing d with
  | nil => cases hu
  | cons front rest ih =>
    change u ∈ front ++ flatten rest at hu
    change v ∈ front ++ flatten rest at hv
    rcases mem_append_iff.mp hu with uhere | ulater <;> rcases mem_append_iff.mp hv with vhere | vlater
    · have lu := uniform.1 u uhere
      have lv := uniform.1 v vhere
      omega
    · obtain ⟨pre, tail, splitU⟩ := split_of_mem uhere
      obtain ⟨mid, post, splitV⟩ := split_of_mem vlater
      refine ⟨pre, tail ++ mid, post, ?_⟩
      change front ++ flatten rest = _
      rw [splitU, splitV]
      simp [List.append_assoc]
    · have lower := (in_waveAt uniform.2 ulater).1
      have lv := uniform.1 v vhere
      omega
    · exact before_append_right (ih uniform.2 ulater vlater)

/-- The queue on the chosen discovery tree induces stratification and first-branch order. -/
theorem layerOrder_of_queueRun {root : V} {edge : V → V → Prop} {level rank : V → Nat}
    {first : V → V} {batch : V → List V} {output : List V}
    (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    (indexed : Indexed rank output) (queue : QueueRun batch [root] output)
    (owners : ∀ u v, v ∈ batch u ↔ v ≠ root ∧ first v = u) :
    LayeredRanks level rank ∧ ParentBlocks level rank first := by
  obtain ⟨waves, run, rfl⟩ := queueRun_iff_layerRun.mp queue
  have step : ∀ u v, v ∈ batch u → level v = level u + 1 := by
    intro u v mem
    obtain ⟨nr, rfl⟩ := (owners u v).mp mem
    exact (discovery v nr).2.symm
  have initial : Uniform level 0 [root] := by
    intro v mem
    rcases List.mem_cons.mp mem with eq | bad
    · rw [eq, levels.rootZero]
    · cases bad
  have uniform := layerRun_uniform step run 0 initial
  have ordered : LayeredRanks level rank := by
    constructor
    · intro u v eq
      by_cases same : u = v
      · exact same
      · rcases before_or_before same (indexed.covers u) (indexed.covers v) with before | after
        · have := (indexed.before u v).mp before
          omega
        · have := (indexed.before v u).mp after
          omega
    · intro u v shallow
      exact (indexed.before u v).mp (beforeOfShallow uniform (indexed.covers u) (indexed.covers v) shallow)
  have position : ∀ u v, level u = level v → (Before u v (waveAt waves (level u)) ↔ rank u < rank v) := by
    intro u v same
    constructor
    · intro before
      exact (indexed.before u v).mp (before_waveAt before)
    · intro early
      have diff : u ≠ v := by
        intro eq
        rw [eq] at early
        exact Nat.lt_irrefl _ early
      have hu := (in_waveAt uniform (indexed.covers u)).2
      have hv := (in_waveAt uniform (indexed.covers v)).2
      rw [Nat.sub_zero] at hu hv
      rw [← same] at hv
      rcases before_or_before diff hu hv with before | after
      · exact before
      · have := (indexed.before v u).mp (before_waveAt after)
        omega
  exact ⟨ordered, parentBlocks_of_layerExpansion (waveAt waves) levels ordered discovery
    (layerRun_waveAt run).2 position (fun v nr => (owners (first v) v).mpr ⟨nr, rfl⟩)⟩

/-- Descend past equal parent positions until the two branches separate.
    Equivalently, climb both paths until their distinct children have the same parent. -/
inductive FirstSplit (first : V → V) : V → V → V → V → Prop
  | siblings {u v} : first u = first v → u ≠ v → FirstSplit first u v u v
  | deeper {u v s t} : first u ≠ first v → FirstSplit first (first u) (first v) s t →
      FirstSplit first u v s t

theorem firstSplit_exists {root : V} {edge : V → V → Prop} {level : V → Nat} {first : V → V}
    (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    {u v : V} (same : level u = level v) (diff : u ≠ v) : ∃ s t, FirstSplit first u v s t := by
  have find : ∀ d u v, level u = d → level u = level v → u ≠ v → ∃ s t, FirstSplit first u v s t := by
    intro d
    induction d using Nat.strongInductionOn with
    | ind d ih =>
      intro u v depth eq diff
      by_cases parentsSame : first u = first v
      · exact ⟨u, v, FirstSplit.siblings parentsSame diff⟩
      · have hu := notRoot_of_distinct_same_layer levels eq diff
        have hv := notRoot_of_distinct_same_layer levels eq.symm diff.symm
        have du := (discovery u hu).2
        have dv := (discovery v hv).2
        obtain ⟨s, t, split⟩ := ih (level (first u)) (by omega) (first u) (first v)
          rfl (by omega) parentsSame
        exact ⟨s, t, FirstSplit.deeper parentsSame split⟩
  exact find (level u) u v rfl same diff

theorem firstSplit_siblings {first : V → V} {u v s t : V} (split : FirstSplit first u v s t) :
    first s = first t ∧ s ≠ t := by
  induction split with
  | siblings eq diff => exact ⟨eq, diff⟩
  | deeper _ _ ih => exact ih

theorem firstSplit_unique {first : V → V} {u v a b s t : V}
    (one : FirstSplit first u v a b) (other : FirstSplit first u v s t) : a = s ∧ b = t := by
  induction one generalizing s t with
  | siblings same _ =>
    cases other with
    | siblings _ _ => exact ⟨rfl, rfl⟩
    | deeper diff _ => exact False.elim (diff same)
  | deeper diff _ ih =>
    cases other with
    | siblings same _ => exact False.elim (diff same)
    | deeper _ tail => exact ih tail

theorem order_iff_at_firstSplit {root : V} {edge : V → V → Prop} {level rank : V → Nat} {first : V → V}
    (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    (blocks : ParentBlocks level rank first) {u v s t : V}
    (same : level u = level v) (split : FirstSplit first u v s t) :
    rank u < rank v ↔ rank s < rank t := by
  induction split with
  | siblings _ _ => rfl
  | @deeper u v s t different _ ih =>
    have diff : u ≠ v := fun h => different (congrArg first h)
    have hu := notRoot_of_distinct_same_layer levels same diff
    have hv := notRoot_of_distinct_same_layer levels same.symm diff.symm
    have du := (discovery u hu).2
    have dv := (discovery v hv).2
    exact (blocks u v same different).trans (ih (by omega))

def Extends (arcs : V → V → Prop) (rank : V → Nat) : Prop :=
  ∀ u v, arcs u v → rank u < rank v

def LayerCompatible (arcs : V → V → Prop) (level : V → Nat) : Prop :=
  ∀ u v, arcs u v → u ≠ v ∧ level u ≤ level v

def SiblingArc (arcs : V → V → Prop) (level : V → Nat) (first : V → V) (s t : V) : Prop :=
  ∃ u v, arcs u v ∧ level u = level v ∧ FirstSplit first u v s t

theorem extends_iff_siblingArcs {root : V} {edge arcs : V → V → Prop} {level rank : V → Nat}
    {first : V → V} (levels : BFSLevels root edge level) (ordered : LayeredRanks level rank)
    (discovery : PreviousParent root edge level first) (blocks : ParentBlocks level rank first) :
    Extends arcs rank ↔ LayerCompatible arcs level ∧ Extends (SiblingArc arcs level first) rank := by
  constructor
  · intro cmp
    constructor
    · intro u v arc
      have lt := cmp u v arc
      refine ⟨fun eq => Nat.lt_irrefl _ (eq ▸ lt), ?_⟩
      by_cases opposite : level v < level u
      · have := ordered.shallowFirst v u opposite
        omega
      · omega
    · rintro s t ⟨u, v, arc, same, split⟩
      exact (order_iff_at_firstSplit levels discovery blocks same split).mp (cmp u v arc)
  · rintro ⟨compatible, sibling⟩ u v arc
    obtain ⟨diff, le⟩ := compatible u v arc
    by_cases shallow : level u < level v
    · exact ordered.shallowFirst u v shallow
    · have same : level u = level v := by omega
      obtain ⟨s, t, split⟩ := firstSplit_exists levels discovery same diff
      exact (order_iff_at_firstSplit levels discovery blocks same split).mpr
        (sibling s t ⟨u, v, arc, same, split⟩)

/-- The four rank comparisons from §1. `ParentIncoming` retains the separate
    condition that the designated parent belongs to the oriented in-neighborhood. -/
inductive LocalArc (root : V) (edge direction : V → V → Prop) (level : V → Nat)
    (first last : V → V) : V → V → Prop
  | direction {u v} : direction u v → LocalArc root edge direction level first last u v
  | earlierDiscovery {u v} : v ≠ root → edge u v → level u + 1 = level v → u ≠ first v →
      LocalArc root edge direction level first last (first v) u
  | treeParent {v} : v ≠ root → LocalArc root edge direction level first last (last v) v
  | earlierNeighbor {u v} : v ≠ root → Incoming edge level direction u v → u ≠ last v →
      LocalArc root edge direction level first last u (last v)

def ParentIncoming (root : V) (edge direction : V → V → Prop) (level : V → Nat) (last : V → V) : Prop :=
  ∀ v, v ≠ root → Incoming edge level direction (last v) v

theorem localComparisons_iff_extends {root : V} {edge direction : V → V → Prop} {level rank : V → Nat}
    {first last : V → V} :
    (FirstComparisons root edge level rank first ∧ DirectionComparisons direction rank ∧
      LastComparisons root edge level rank direction last) ↔
    (ParentIncoming root edge direction level last ∧ Extends (LocalArc root edge direction level first last) rank) := by
  constructor
  · rintro ⟨fc, dc, lc⟩
    refine ⟨fun v hv => (lc v hv).1, ?_⟩
    intro u v arc
    cases arc with
    | direction dir => exact dc _ _ dir
    | earlierDiscovery nr adj lev diff => exact fc _ _ nr adj lev diff
    | treeParent nr => exact (lc _ nr).2.1
    | earlierNeighbor nr incoming diff => exact (lc _ nr).2.2 _ incoming diff
  · rintro ⟨incoming, cmp⟩
    exact ⟨fun _ _ nr adj lev diff => cmp _ _ (.earlierDiscovery nr adj lev diff),
      fun _ _ dir => cmp _ _ (.direction dir),
      fun v nr => ⟨incoming v nr, cmp _ _ (.treeParent nr),
        fun _ before diff => cmp _ _ (.earlierNeighbor nr before diff)⟩⟩

theorem fixedReplay_iff_siblingConditions {root : V} {edge direction : V → V → Prop}
    {level rank : V → Nat} {first last : V → V} {batch : V → List V} {output : List V}
    (levels : BFSLevels root edge level)
    (discovery : PreviousParent root edge level first) (directions : Directions edge level direction)
    (indexed : Indexed rank output) (queue : QueueRun batch [root] output)
    (clean : ∀ u v, ¬ Before v v (batch u))
    (owners : ∀ u v, v ∈ batch u ↔ v ≠ root ∧ first v = u) :
    (GraphQueueRun edge root batch [] [root] output ∧ DirectionComparisons direction rank ∧
      LastNeighbor root edge rank last) ↔
    (ParentIncoming root edge direction level last ∧
      LayerCompatible (LocalArc root edge direction level first last) level ∧
      Extends (SiblingArc (LocalArc root edge direction level first last) level first) rank) := by
  obtain ⟨ordered, blocks⟩ := layerOrder_of_queueRun levels discovery indexed queue owners
  have replay := fixedReplay_iff_localComparisons (last := last) levels ordered discovery directions indexed queue clean owners
  exact (replay.trans localComparisons_iff_extends).trans
    (and_congr_right fun _ => extends_iff_siblingArcs levels ordered discovery blocks)

private theorem graphReplayFacts {edge : V → V → Prop} {root : V} {batch : V → List V}
    {scanned pending output : List V} (run : GraphQueueRun edge root batch scanned pending output) :
    QueueRun batch pending output ∧ ∀ u, u ∈ output → ∀ v, ¬ Before v v (batch u) := by
  induction run with
  | done => exact ⟨QueueRun.done, by intro _ mem; cases mem⟩
  | step _ clean _ ih =>
    refine ⟨QueueRun.step ih.1, ?_⟩
    intro u mem v
    rcases List.mem_cons.mp mem with eq | tail
    · subst u
      exact clean v
    · exact ih.2 u tail v

private theorem queueOutput_has_pending_prefix {batch : V → List V} {pending output : List V}
    (run : QueueRun batch pending output) : ∃ tail, output = pending ++ tail := by
  obtain ⟨tail, eq, _⟩ := (drainFront batch pending [] output).mp (by simpa using run)
  exact ⟨tail, eq⟩

private theorem append_cancel_left {pre left right : List V} (eq : pre ++ left = pre ++ right) :
    left = right := by
  induction pre with
  | nil => exact eq
  | cons u pre ih => exact ih (List.cons.inj eq).2

private theorem head_not_in_tail {a : V} {xs : List V} (clean : ∀ v, ¬ Before v v (a :: xs)) :
    a ∉ xs := by
  intro mem
  obtain ⟨pre, post, eq⟩ := split_of_mem mem
  exact clean a ⟨[], pre, post, congrArg (List.cons a) eq⟩

private theorem prefixes_eq_of_same_members {xs ys left right : List V}
    (eq : xs ++ left = ys ++ right) (same : ∀ v, v ∈ xs ↔ v ∈ ys)
    (cleanX : ∀ v, ¬ Before v v xs) (cleanY : ∀ v, ¬ Before v v ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b rest =>
      have bad := (same b).mpr (List.mem_cons.mpr (Or.inl rfl))
      cases bad
  | cons a xs ih =>
    cases ys with
    | nil =>
      have bad := (same a).mp (List.mem_cons.mpr (Or.inl rfl))
      cases bad
    | cons b ys =>
      change a :: (xs ++ left) = b :: (ys ++ right) at eq
      obtain ⟨head, tail⟩ := List.cons.inj eq
      subst b
      have sameTail : ∀ v, v ∈ xs ↔ v ∈ ys := by
        intro v
        constructor
        · intro mem
          have both := (same v).mp (List.mem_cons.mpr (Or.inr mem))
          rcases List.mem_cons.mp both with head | rest
          · subst v
            exact False.elim (head_not_in_tail cleanX mem)
          · exact rest
        · intro mem
          have both := (same v).mpr (List.mem_cons.mpr (Or.inr mem))
          rcases List.mem_cons.mp both with head | rest
          · subst v
            exact False.elim (head_not_in_tail cleanY mem)
          · exact rest
      exact congrArg (List.cons a) (ih tail sameTail
        (fun v h => cleanX v (before_append_right (xs := [a]) h))
        (fun v h => cleanY v (before_append_right (xs := [a]) h)))

/-- The pending queue and the output after a scan fix the order inside its
    batch: each replay's batch is a prefix after the same pending vertices. -/
theorem graphReplay_batches_unique {edge : V → V → Prop} {root : V} {batch₁ batch₂ : V → List V}
    {scanned pending output : List V} (run₁ : GraphQueueRun edge root batch₁ scanned pending output)
    (run₂ : GraphQueueRun edge root batch₂ scanned pending output) :
    ∀ u, u ∈ output → batch₁ u = batch₂ u := by
  induction run₁ with
  | done => intro _ mem; cases mem
  | @step scanned u pending output fresh₁ clean₁ next₁ ih =>
    intro v mem
    cases run₂ with
    | step fresh₂ clean₂ next₂ =>
      obtain ⟨tail₁, eq₁⟩ := queueOutput_has_pending_prefix (graphReplayFacts next₁).1
      obtain ⟨tail₂, eq₂⟩ := queueOutput_has_pending_prefix (graphReplayFacts next₂).1
      have combined := eq₁.symm.trans eq₂
      rw [List.append_assoc, List.append_assoc] at combined
      have batchEq := prefixes_eq_of_same_members (append_cancel_left combined)
        (fun w => (fresh₁ w).trans (fresh₂ w).symm) clean₁ clean₂
      rcases List.mem_cons.mp mem with head | rest
      · subst v
        exact batchEq
      · exact ih (batchEq.symm ▸ next₂) v rest

/-- A complete indexed FIFO output determines all nonroot discovery parents,
    the horizontal direction predicate, and the ordered discovery batches. -/
theorem fifoDecoration_unique {root : V} {edge direction₁ direction₂ : V → V → Prop}
    {level rank : V → Nat} {first₁ first₂ : V → V} {batch₁ batch₂ : V → List V}
    {output : List V} (levels : BFSLevels root edge level) (indexed : Indexed rank output)
    (discovery₁ : PreviousParent root edge level first₁) (discovery₂ : PreviousParent root edge level first₂)
    (choices₁ : Directions edge level direction₁) (choices₂ : Directions edge level direction₂)
    (orientation₁ : DirectionComparisons direction₁ rank) (orientation₂ : DirectionComparisons direction₂ rank)
    (owners₁ : ∀ u v, v ∈ batch₁ u ↔ v ≠ root ∧ first₁ v = u)
    (owners₂ : ∀ u v, v ∈ batch₂ u ↔ v ≠ root ∧ first₂ v = u)
    (run₁ : GraphQueueRun edge root batch₁ [] [root] output)
    (run₂ : GraphQueueRun edge root batch₂ [] [root] output) :
    (∀ v, v ≠ root → first₁ v = first₂ v) ∧ direction₁ = direction₂ ∧ batch₁ = batch₂ := by
  obtain ⟨queue₁, clean₁⟩ := graphReplayFacts run₁
  obtain ⟨queue₂, clean₂⟩ := graphReplayFacts run₂
  have ordered₁ := (layerOrder_of_queueRun levels discovery₁ indexed queue₁ owners₁).1
  have ordered₂ := (layerOrder_of_queueRun levels discovery₂ indexed queue₂ owners₂).1
  have fresh₁ := (graphQueue_iff_freshAt indexed queue₁ (fun u => clean₁ u (indexed.covers u))).mp run₁
  have fresh₂ := (graphQueue_iff_freshAt indexed queue₂ (fun u => clean₂ u (indexed.covers u))).mp run₂
  refine ⟨?_, ?_, ?_⟩
  · intro v nonroot
    exact freshAt_unique ordered₁.injective
      ((fresh₁ (first₁ v) v).mp ((owners₁ (first₁ v) v).mpr ⟨nonroot, rfl⟩))
      ((fresh₂ (first₂ v) v).mp ((owners₂ (first₂ v) v).mpr ⟨nonroot, rfl⟩))
  · funext u v
    apply propext
    constructor
    · intro dir
      have ⟨adj, same⟩ := choices₁.supported u v dir
      exact (sameLayerDirection_iff_earlier ordered₂ choices₂ orientation₂ same).mpr
        ⟨adj, orientation₁ u v dir⟩
    · intro dir
      have ⟨adj, same⟩ := choices₂.supported u v dir
      exact (sameLayerDirection_iff_earlier ordered₁ choices₁ orientation₁ same).mpr
        ⟨adj, orientation₂ u v dir⟩
  · funext u
    exact graphReplay_batches_unique run₁ run₂ u (indexed.covers u)

/-- Row i of the binary lifting table. Each new row indexes its predecessor twice. -/
def jumpRow (first : V → V) : Nat → V → V
  | 0 => first
  | i + 1 => fun v => jumpRow first i (jumpRow first i v)

/-- The rows in lookup order, from largest jump to smallest. -/
def jumpRows (first : V → V) : Nat → List (V → V)
  | 0 => []
  | i + 1 => jumpRow first i :: jumpRows first i

def scanRows [DecidableEq V] : List (V → V) → V → V → V × V
  | [], u, v => (u, v)
  | row :: rows, u, v =>
    if row u = row v then scanRows rows u v else scanRows rows (row u) (row v)

theorem jumpRow_depth {root : V} {edge : V → V → Prop} {level : V → Nat} {first : V → V}
    (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    (atRoot : first root = root) (i : Nat) (v : V) :
    level (jumpRow first i v) = level v - 2 ^ i := by
  induction i generalizing v with
  | zero =>
    simp only [jumpRow, Nat.pow_zero]
    by_cases h : v = root
    · subst v
      rw [atRoot, levels.rootZero]
    · have := (discovery v h).2
      omega
  | succ i ih =>
    simp only [jumpRow, ih, Nat.pow_succ, Nat.mul_two]
    omega

private theorem split_before_jump {first : V → V} (i : Nat) {u v s t : V}
    (different : jumpRow first i u ≠ jumpRow first i v)
    (split : FirstSplit first (jumpRow first i u) (jumpRow first i v) s t) :
    FirstSplit first u v s t := by
  induction i generalizing u v with
  | zero => exact .deeper different split
  | succ i ih =>
    have firstDifferent : jumpRow first i u ≠ jumpRow first i v :=
      fun eq => different (congrArg (jumpRow first i) eq)
    exact ih firstDifferent (ih different split)

private theorem scanRows_split [DecidableEq V] {first : V → V} (n : Nat) {u v : V}
    (different : u ≠ v) (meet : jumpRow first n u = jumpRow first n v) :
    FirstSplit first u v (scanRows (jumpRows first n) u v).1
      (scanRows (jumpRows first n) u v).2 := by
  induction n generalizing u v with
  | zero => exact .siblings meet different
  | succ n ih =>
    simp only [jumpRows, scanRows]
    by_cases eq : jumpRow first n u = jumpRow first n v
    · rw [if_pos eq]
      exact ih different eq
    · rw [if_neg eq]
      exact split_before_jump n eq (ih eq meet)

/-- At a depth bound of 2^n both paths have reached the self-parented root.
    Descending row lookup therefore returns the unique separating siblings. -/
theorem binarySplit_correct [DecidableEq V] {root : V} {edge : V → V → Prop} {level : V → Nat}
    {first : V → V} (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    (atRoot : first root = root) (n : Nat) {u v : V} (same : level u = level v)
    (different : u ≠ v) (depth : level u ≤ 2 ^ n) :
    FirstSplit first u v (scanRows (jumpRows first n) u v).1 (scanRows (jumpRows first n) u v).2 := by
  apply scanRows_split n different
  have toRoot (w : V) (bound : level w ≤ 2 ^ n) : jumpRow first n w = root :=
    levels.onlyRoot _ ((jumpRow_depth levels discovery atRoot n w).trans (Nat.sub_eq_zero_of_le bound))
  exact (toRoot u depth).trans (toRoot v (same ▸ depth)).symm

/-- Mirror the three cases of the concrete comparison projector. Repeated
    arcs may be retained because every occurrence imposes the same inequality. -/
def projectComparisons [DecidableEq V] (level : V → Nat) (rows : List (V → V)) :
    List (V × V) → Option (List (V × V))
  | [] => some []
  | (u, v) :: rest =>
    if u = v ∨ level v < level u then none
    else if level u = level v then
      (projectComparisons level rows rest).map (List.cons (scanRows rows u v))
    else projectComparisons level rows rest

def honors (rank : V → Nat) (pairs : List (V × V)) : Prop :=
  ∀ p ∈ pairs, rank p.1 < rank p.2

def honorsProjection (rank : V → Nat) : Option (List (V × V)) → Prop
  | none => False
  | some pairs => honors rank pairs

private theorem honors_cons (rank : V → Nat) (p : V × V) (ps : List (V × V)) :
    honors rank (p :: ps) ↔ rank p.1 < rank p.2 ∧ honors rank ps := by
  simp [honors, List.mem_cons, forall_eq_or_imp]

private theorem honors_prepend (rank : V → Nat) (p : V × V) (ps : Option (List (V × V))) :
    honorsProjection rank (ps.map (List.cons p)) ↔ rank p.1 < rank p.2 ∧ honorsProjection rank ps := by
  cases ps with
  | none => simp [honorsProjection]
  | some ps => exact honors_cons rank p ps

theorem projectComparisons_correct [DecidableEq V] {root : V} {edge : V → V → Prop}
    {level rank : V → Nat} {first : V → V} (levels : BFSLevels root edge level)
    (discovery : PreviousParent root edge level first) (atRoot : first root = root)
    (ordered : LayeredRanks level rank) (blocks : ParentBlocks level rank first)
    (n : Nat) (depth : ∀ v, level v ≤ 2 ^ n) (pairs : List (V × V)) :
    honorsProjection rank (projectComparisons level (jumpRows first n) pairs) ↔ honors rank pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨u, v⟩ := p
    rw [honors_cons, projectComparisons]
    by_cases bad : u = v ∨ level v < level u
    · rw [if_pos bad]
      change False ↔ rank u < rank v ∧ _
      constructor
      · exact False.elim
      · rintro ⟨early, _⟩
        rcases bad with rfl | reversed
        · exact Nat.lt_irrefl _ early
        · exact Nat.lt_asymm early (ordered.shallowFirst _ _ reversed)
    · rw [if_neg bad]
      by_cases same : level u = level v
      · rw [if_pos same, honors_prepend, ih]
        have split := binarySplit_correct levels discovery atRoot n same (fun eq => bad (Or.inl eq)) (depth u)
        exact and_congr (order_iff_at_firstSplit levels discovery blocks same split).symm Iff.rfl
      · rw [if_neg same, ih]
        have forward : level u < level v := by
          have := fun h => bad (Or.inr h)
          omega
        exact ⟨fun h => ⟨ordered.shallowFirst u v forward, h⟩, And.right⟩

/-- The actual row lookup and list projection can replace the abstract
    sibling relation when checking a candidate discovery-tree queue. -/
theorem fixedReplay_iff_binaryProjection [DecidableEq V] {root : V} {edge direction : V → V → Prop}
    {level rank : V → Nat} {first last : V → V} {batch : V → List V} {output : List V}
    (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    (atRoot : first root = root) (directions : Directions edge level direction)
    (indexed : Indexed rank output) (queue : QueueRun batch [root] output)
    (clean : ∀ u v, ¬ Before v v (batch u)) (owners : ∀ u v, v ∈ batch u ↔ v ≠ root ∧ first v = u)
    (n : Nat) (depth : ∀ v, level v ≤ 2 ^ n) (pairs : List (V × V))
    (listed : ∀ u v, (u, v) ∈ pairs ↔ LocalArc root edge direction level first last u v) :
    (GraphQueueRun edge root batch [] [root] output ∧ DirectionComparisons direction rank ∧
      LastNeighbor root edge rank last) ↔
    (ParentIncoming root edge direction level last ∧
      honorsProjection rank (projectComparisons level (jumpRows first n) pairs)) := by
  obtain ⟨ordered, blocks⟩ := layerOrder_of_queueRun levels discovery indexed queue owners
  rw [projectComparisons_correct levels discovery atRoot ordered blocks n depth]
  apply (fixedReplay_iff_localComparisons levels ordered discovery directions indexed queue clean owners).trans
  apply localComparisons_iff_extends.trans
  apply and_congr_right
  intro _
  exact ⟨fun h p mem => h _ _ ((listed p.1 p.2).mp mem),
    fun h u v arc => h (u, v) ((listed u v).mpr arc)⟩

/-- Number of occurrences and first position in a finite word. -/
def occurrences [DecidableEq V] (v : V) : List V → Nat
  | [] => 0
  | u :: xs => (if v = u then 1 else 0) + occurrences v xs

def position [DecidableEq V] (v : V) : List V → Nat
  | [] => 0
  | u :: xs => if v = u then 0 else position v xs + 1

private theorem occurrences_append [DecidableEq V] (v : V) (xs ys : List V) :
    occurrences v (xs ++ ys) = occurrences v xs + occurrences v ys := by
  induction xs with
  | nil => simp [occurrences]
  | cons u xs ih => simp [occurrences, ih, Nat.add_assoc]

private theorem occurrences_pos_iff [DecidableEq V] (v : V) (xs : List V) :
    0 < occurrences v xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [occurrences]
  | cons u xs ih =>
    by_cases h : v = u <;> simp [occurrences, h, List.mem_cons, ih] <;> omega

private theorem position_after [DecidableEq V] (v : V) (xs tail : List V)
    (absent : occurrences v xs = 0) : position v (xs ++ v :: tail) = xs.length := by
  induction xs with
  | nil => simp [position]
  | cons u xs ih =>
    by_cases h : v = u
    · simp [occurrences, h] at absent
      omega
    · simp [occurrences, h] at absent
      simp [position, h, ih absent]

private theorem earlier_position [DecidableEq V] {xs : List V} {u v : V}
    (unique : ∀ w, occurrences w xs ≤ 1) (h : Before u v xs) :
    position u xs < position v xs := by
  obtain ⟨pre, mid, post, rfl⟩ := h
  have onceU := unique u
  have onceV := unique v
  simp only [occurrences_append, occurrences, eq_self, if_true] at onceU onceV
  have firstU := position_after u pre (mid ++ v :: post) (by omega)
  have firstV := position_after v (pre ++ u :: mid) post (by
    simp only [occurrences_append, occurrences]
    omega)
  simp only [List.append_assoc, List.cons_append] at firstV
  rw [firstU, firstV, List.length_append, List.length_cons]
  omega

private theorem indexed_of_once [DecidableEq V] {xs : List V} (once : ∀ v, occurrences v xs = 1) :
    Indexed (fun v => position v xs) xs := by
  have covers (v : V) := (occurrences_pos_iff v xs).mp (by rw [once]; decide)
  have early := fun {u v : V} => earlier_position (xs := xs) (u := u) (v := v) (fun w => Nat.le_of_eq (once w))
  refine ⟨covers, fun u v => ⟨early, ?_⟩⟩
  intro lt
  have diff : u ≠ v := fun eq => Nat.lt_irrefl _ (eq ▸ lt)
  rcases before_or_before diff (covers u) (covers v) with forward | back
  · exact forward
  · exact False.elim (Nat.lt_asymm lt (early back))

/-- Each nonroot occurs once in its own parent's batch and nowhere else. -/
def ExactBatches [DecidableEq V] (root : V) (first : V → V) (batch : V → List V) : Prop :=
  ∀ p v, occurrences v (batch p) = if v ≠ root ∧ first v = p then 1 else 0

private theorem expanded_occurrences [DecidableEq V] {root : V} {first : V → V} {batch : V → List V}
    (exactB : ExactBatches root first batch) (front : List V) (v : V) :
    occurrences v (expand batch front) = if v = root then 0 else occurrences (first v) front := by
  induction front with
  | nil => simp [expand, occurrences]
  | cons p front ih =>
    rw [expand, occurrences_append, exactB, ih]
    by_cases nr : v = root <;> simp [nr, occurrences]

/-- Read one complete FIFO layer, and start the next with the ordered batches
    of this one. The published input supplies a finite maximum depth. -/
def treeWord (batch : V → List V) : Nat → List V → List V
  | 0, _ => []
  | fuel + 1, front => front ++ treeWord batch fuel (expand batch front)

private theorem treeWord_invariant [DecidableEq V] {root : V} {edge : V → V → Prop}
    {level : V → Nat} {first : V → V} {batch : V → List V}
    (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    (exactB : ExactBatches root first batch) (fuel d : Nat) (front : List V)
    (bound : ∀ v, level v < d + fuel)
    (wave : ∀ v, occurrences v front = if level v = d then 1 else 0) :
    QueueRun batch front (treeWord batch fuel front) ∧
      ∀ v, occurrences v (treeWord batch fuel front) = if d ≤ level v then 1 else 0 := by
  induction fuel generalizing d front with
  | zero =>
    have empty : front = [] := by
      cases front with
      | nil => rfl
      | cons v rest =>
        have short := bound v
        have h := wave v
        simp [occurrences, show level v ≠ d by omega] at h
        omega
    subst front
    refine ⟨QueueRun.done, fun v => ?_⟩
    have := bound v
    simp [treeWord, occurrences, show ¬ d ≤ level v by omega]
  | succ fuel ih =>
    have next (v : V) : occurrences v (expand batch front) = if level v = d + 1 then 1 else 0 := by
      rw [expanded_occurrences exactB]
      by_cases nr : v = root
      · subst v
        simp [levels.rootZero]
      · rw [if_neg nr, wave]
        have step := (discovery v nr).2
        by_cases h : level (first v) = d <;> simp [h, show (level v = d + 1) ↔ (level (first v) = d) by omega]
    obtain ⟨run, count⟩ := ih (d + 1) (expand batch front) (fun v => by have := bound v; omega) next
    constructor
    · have drained := (drainFront batch front [] (treeWord batch (fuel+1) front)).mpr
        ⟨_, rfl, by simpa using run⟩
      simpa using drained
    · intro v
      rw [treeWord, occurrences_append, wave, count]
      split <;> split <;> split <;> omega

theorem treeWord_queue_and_index [DecidableEq V] {root : V} {edge : V → V → Prop}
    {level : V → Nat} {first : V → V} {batch : V → List V}
    (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    (exactB : ExactBatches root first batch) (height : Nat) (bound : ∀ v, level v ≤ height) :
    let word := treeWord batch (height + 1) [root]
    QueueRun batch [root] word ∧ Indexed (fun v => position v word) word := by
  have initial (v : V) : occurrences v [root] = if level v = 0 then 1 else 0 := by
    by_cases h : v = root
    · simp [occurrences, h, levels.rootZero]
    · have nz : level v ≠ 0 := fun eq => h (levels.onlyRoot v eq)
      simp [occurrences, h, nz]
  obtain ⟨run, once⟩ := treeWord_invariant levels discovery exactB (height+1) 0 [root]
    (fun v => by have := bound v; omega) initial
  exact ⟨run, indexed_of_once (fun v => by simpa using once v)⟩

theorem treeWord_replay_iff_projection [DecidableEq V] {root : V} {edge direction : V → V → Prop}
    {level : V → Nat} {first last : V → V} {batch : V → List V}
    (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    (atRoot : first root = root) (directions : Directions edge level direction)
    (exactB : ExactBatches root first batch) (height n : Nat) (bound : ∀ v, level v ≤ height)
    (rowsCover : height ≤ 2 ^ n) (pairs : List (V × V))
    (listed : ∀ u v, (u, v) ∈ pairs ↔ LocalArc root edge direction level first last u v) :
    let word := treeWord batch (height + 1) [root]
    let rank := fun v => position v word
    (GraphQueueRun edge root batch [] [root] word ∧ DirectionComparisons direction rank ∧
      LastNeighbor root edge rank last) ↔
    (ParentIncoming root edge direction level last ∧
      honorsProjection rank (projectComparisons level (jumpRows first n) pairs)) := by
  obtain ⟨queue, indexed⟩ := treeWord_queue_and_index levels discovery exactB height bound
  apply fixedReplay_iff_binaryProjection levels discovery atRoot directions indexed queue
  · intro u v self
    have unique (w : V) : occurrences w (batch u) ≤ 1 := by rw [exactB]; split <;> decide
    exact Nat.lt_irrefl _ (earlier_position unique self)
  · intro u v
    rw [← occurrences_pos_iff, exactB]
    split <;> simp_all
  · exact fun v => Nat.le_trans (bound v) rowsCover
  · exact listed

/-- The witness builder takes the children of each vertex in the order in
    which they occur in the supplied topological permutation. -/
def childBatch [DecidableEq V] (root : V) (first : V → V) (top : List V) (p : V) : List V :=
  top.filter (fun v => decide (v ≠ root ∧ first v = p))

private theorem filter_occurrences [DecidableEq V] (test : V → Bool) (v : V) (xs : List V) :
    occurrences v (xs.filter test) = if test v then occurrences v xs else 0 := by
  induction xs with
  | nil => simp [occurrences]
  | cons u xs ih =>
    by_cases same : v = u
    · subst u
      cases h : test v <;> simp [List.filter, h, ih, occurrences]
    · cases hu : test u <;> cases hv : test v <;> simp [List.filter, hu, hv, same, ih, occurrences]

private theorem childBatch_exact [DecidableEq V] {top : List V} (root : V) (first : V → V)
    (once : ∀ v, occurrences v top = 1) : ExactBatches root first (childBatch root first top) := by
  intro p v
  simp [childBatch, filter_occurrences, once]

private theorem before_filter {xs : List V} {u v : V} (test : V → Bool) (keepU : test u = true)
    (keepV : test v = true) (h : Before u v xs) : Before u v (xs.filter test) := by
  have distribute (left right : List V) :
      (left ++ right).filter test = left.filter test ++ right.filter test := by
    induction left with
    | nil => rfl
    | cons w left ih => cases ok : test w <;> simp [List.filter, ok, ih]
  obtain ⟨pre, mid, post, rfl⟩ := h
  exact ⟨pre.filter test, mid.filter test, post.filter test, by
    simp [distribute, List.filter, keepU, keepV]⟩

private theorem queue_contains_batch {batch : V → List V} {pending word : List V}
    (run : QueueRun batch pending word) {p s t : V} (seen : p ∈ word) (early : Before s t (batch p)) :
    Before s t word := by
  induction run with
  | done => cases seen
  | @step u rest output next ih =>
    rcases List.mem_cons.mp seen with head | later
    · subst u
      obtain ⟨tail, eq⟩ := queueOutput_has_pending_prefix next
      rw [eq, List.append_assoc]
      exact before_append_right (xs := [p]) (before_append_right (xs := rest) (before_append_left early))
    · exact before_append_right (xs := [_]) (ih later)

private theorem split_same_layer {root : V} {edge : V → V → Prop} {level : V → Nat}
    {first : V → V} (levels : BFSLevels root edge level) (discovery : PreviousParent root edge level first)
    {u v s t : V} (same : level u = level v) (split : FirstSplit first u v s t) :
    level s = level t := by
  induction split with
  | siblings _ _ => exact same
  | @deeper u v s t different _ ih =>
    have diff : u ≠ v := fun eq => different (congrArg first eq)
    have du := (discovery u (notRoot_of_distinct_same_layer levels same diff)).2
    have dv := (discovery v (notRoot_of_distinct_same_layer levels same.symm diff.symm)).2
    exact ih (by omega)

private theorem honorsProjection_change_rank [DecidableEq V] {root : V} {edge : V → V → Prop}
    {level a b : V → Nat} {first : V → V} (levels : BFSLevels root edge level)
    (discovery : PreviousParent root edge level first) (atRoot : first root = root)
    (n : Nat) (depth : ∀ v, level v ≤ 2 ^ n)
    (agree : ∀ s t, s ≠ root → t ≠ root → first s = first t → s ≠ t → (a s < a t ↔ b s < b t))
    (pairs : List (V × V)) :
    let pr := projectComparisons level (jumpRows first n) pairs
    honorsProjection a pr ↔ honorsProjection b pr := by
  induction pairs with
  | nil => simp [projectComparisons, honorsProjection, honors]
  | cons p rest ih =>
    obtain ⟨u, v⟩ := p
    simp only [projectComparisons]
    split
    · rfl
    next good =>
      split
      next same =>
        have split := binarySplit_correct levels discovery atRoot n same (fun eq => good (Or.inl eq)) (depth u)
        have ⟨siblings, different⟩ := firstSplit_siblings split
        have layer := split_same_layer levels discovery same split
        rw [honors_prepend, honors_prepend]
        exact and_congr (agree _ _ (notRoot_of_distinct_same_layer levels layer different)
          (notRoot_of_distinct_same_layer levels layer.symm different.symm) siblings different) ih
      next => exact ih

/-- For the word reconstructed from a single vertex permutation, testing
    the projected arcs on that permutation is equivalent to graph FIFO replay
    with the prescribed last parents and orientations on the reconstructed word. -/
theorem witnessFromOrder_iff [DecidableEq V] {root : V} {edge direction : V → V → Prop}
    {level : V → Nat} {first last : V → V} (levels : BFSLevels root edge level)
    (discovery : PreviousParent root edge level first) (atRoot : first root = root)
    (directions : Directions edge level direction) (top : List V) (once : ∀ v, occurrences v top = 1)
    (height n : Nat) (bound : ∀ v, level v ≤ height) (rowsCover : height ≤ 2 ^ n) (pairs : List (V × V))
    (listed : ∀ u v, (u, v) ∈ pairs ↔ LocalArc root edge direction level first last u v) :
    let batch := childBatch root first top
    let word := treeWord batch (height + 1) [root]
    let rank := fun v => position v word
    (GraphQueueRun edge root batch [] [root] word ∧ DirectionComparisons direction rank ∧
      LastNeighbor root edge rank last) ↔
    (ParentIncoming root edge direction level last ∧
      honorsProjection (fun v => position v top) (projectComparisons level (jumpRows first n) pairs)) := by
  let batch := childBatch root first top
  let word := treeWord batch (height + 1) [root]
  have exactB := childBatch_exact root first once
  obtain ⟨queue, idx⟩ := treeWord_queue_and_index levels discovery exactB height bound
  have topIdx := indexed_of_once once
  apply (treeWord_replay_iff_projection levels discovery atRoot directions exactB height n bound rowsCover pairs listed).trans
  apply and_congr_right
  intro _
  apply honorsProjection_change_rank levels discovery atRoot n (fun v => Nat.le_trans (bound v) rowsCover)
  have lift (s t : V) (ns : s ≠ root) (nt : t ≠ root) (siblings : first s = first t)
      (early : position s top < position t top) : position s word < position t word := by
    apply (idx.before s t).mp
    apply queue_contains_batch queue (idx.covers (first t))
    apply before_filter (test := fun v => decide (v ≠ root ∧ first v = first t))
    · simp [ns, siblings]
    · simp [nt]
    · exact (topIdx.before s t).mpr early
  intro s t ns nt siblings different
  refine ⟨fun h => ?_, lift s t ns nt siblings⟩
  rcases before_or_before different (topIdx.covers s) (topIdx.covers t) with forward | backward
  · exact (topIdx.before s t).mp forward
  · exact False.elim (Nat.lt_asymm h (lift t s nt ns siblings.symm ((topIdx.before t s).mp backward)))

#print axioms witnessFromOrder_iff
#print axioms treeWord_queue_and_index
#print axioms treeWord_replay_iff_projection
#print axioms jumpRow_depth
#print axioms binarySplit_correct
#print axioms projectComparisons_correct
#print axioms fixedReplay_iff_binaryProjection
#print axioms queueRun_iff_layerRun
#print axioms childBefore_of_parentBefore
#print axioms graphQueue_iff_freshAt
#print axioms freshAt_unique
#print axioms sameLayerDirection_iff_earlier
#print axioms lastNeighbor_iff_lastComparisons
#print axioms fixedReplay_iff_localComparisons
#print axioms parentBlocks_of_layerExpansion
#print axioms layerOrder_of_queueRun
#print axioms firstSplit_exists
#print axioms firstSplit_unique
#print axioms fixedReplay_iff_siblingConditions
#print axioms graphReplay_batches_unique
#print axioms fifoDecoration_unique

end LastIn.Fifo
