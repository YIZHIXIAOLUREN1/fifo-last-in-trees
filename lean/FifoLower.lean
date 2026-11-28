import Init

/-! The FIFO counting reduction from linear extensions. The graph has a root,
    a public center, and one private center and leaf for each source element.
    The operational theorem uses adjacency, the initial FIFO queue, and the
    specified last-neighbor conditions to derive complete vertex orders. -/

namespace LastIn.FifoLower

variable {α : Type}

def Distinct {β : Type} : List β → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Distinct xs

def Before {β : Type} (x y : β) : List β → Prop
  | [] => False
  | z :: rest => (x = z ∧ y ∈ rest) ∨ Before x y rest

private theorem mem_append {β : Type} {x : β} {xs ys : List β} :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp
  | cons z zs ih => simp [List.mem_cons, ih, or_assoc]

private theorem mem_map {β γ : Type} {f : β → γ} {x : γ} {xs : List β} :
    x ∈ xs.map f ↔ ∃ a, a ∈ xs ∧ f a = x := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map, List.mem_cons, ih]
    constructor
    · rintro (eq | ⟨a, ma, ea⟩)
      · exact ⟨z, Or.inl rfl, eq.symm⟩
      · exact ⟨a, Or.inr ma, ea⟩
    · rintro ⟨a, eq | ma, ea⟩
      · subst a
        exact Or.inl ea.symm
      · exact Or.inr ⟨a, ma, ea⟩

private theorem map_distinct_iff {β γ : Type} (f : β → γ)
    (injective : ∀ {x y}, f x = f y → x = y) (xs : List β) :
    Distinct (xs.map f) ↔ Distinct xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map, Distinct, ih]
    constructor
    · rintro ⟨absent, rest⟩
      exact ⟨fun mem => absent (mem_map.mpr ⟨z, mem, rfl⟩), rest⟩
    · rintro ⟨absent, rest⟩
      refine ⟨?_, rest⟩
      rintro mem
      obtain ⟨a, here, eq⟩ := mem_map.mp mem
      have same := injective eq
      rw [same] at here
      exact absent here

private theorem distinct_append {β : Type} {xs ys : List β}
    (left : Distinct xs) (right : Distinct ys) (separate : ∀ x, x ∈ xs → x ∉ ys) :
    Distinct (xs ++ ys) := by
  induction xs with
  | nil => exact right
  | cons z zs ih =>
    refine ⟨?_, ih left.2 (fun x mem => separate x (List.mem_cons.mpr (Or.inr mem)))⟩
    intro mem
    rcases mem_append.mp mem with here | there
    · exact left.1 here
    · exact separate z (List.mem_cons.mpr (Or.inl rfl)) there

private theorem before_members {β : Type} {x y : β} {xs : List β} (h : Before x y xs) :
    x ∈ xs ∧ y ∈ xs := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    rcases h with ⟨eq, mem⟩ | later
    · exact ⟨List.mem_cons.mpr (Or.inl eq), List.mem_cons.mpr (Or.inr mem)⟩
    · exact ⟨List.mem_cons.mpr (Or.inr (ih later).1), List.mem_cons.mpr (Or.inr (ih later).2)⟩

private theorem before_total {β : Type} {x y : β} {xs : List β} (diff : x ≠ y)
    (mx : x ∈ xs) (my : y ∈ xs) : Before x y xs ∨ Before y x xs := by
  induction xs with
  | nil => cases mx
  | cons z zs ih =>
    rcases List.mem_cons.mp mx with ex | hx <;> rcases List.mem_cons.mp my with ey | hy
    · exact False.elim (diff (ex.trans ey.symm))
    · exact Or.inl (Or.inl ⟨ex, hy⟩)
    · exact Or.inr (Or.inl ⟨ey, hx⟩)
    · rcases ih hx hy with xy | yx
      · exact Or.inl (Or.inr xy)
      · exact Or.inr (Or.inr yx)

private theorem before_asymm {β : Type} {x y : β} {xs : List β} (order : Distinct xs)
    (xy : Before x y xs) (yx : Before y x xs) : False := by
  induction xs with
  | nil => cases xy
  | cons z zs ih =>
    rcases xy with ⟨ex, _⟩ | xy <;> rcases yx with ⟨ey, hx⟩ | yx
    · exact order.1 (ex ▸ hx)
    · exact order.1 (ex ▸ (before_members yx).2)
    · exact order.1 (ey ▸ (before_members xy).2)
    · exact ih order.2 xy yx

private theorem before_append {β : Type} {x y : β} (xs ys : List β) :
    Before x y (xs ++ ys) ↔ Before x y xs ∨ (x ∈ xs ∧ y ∈ ys) ∨ Before x y ys := by
  induction xs with
  | nil => simp [Before]
  | cons z zs ih =>
    change ((x = z ∧ y ∈ zs ++ ys) ∨ Before x y (zs ++ ys)) ↔ _
    rw [mem_append, ih]
    constructor
    · rintro (⟨eq, m | m⟩ | earlier | ⟨mx, my⟩ | later)
      · exact Or.inl (Or.inl ⟨eq, m⟩)
      · exact Or.inr (Or.inl ⟨List.mem_cons.mpr (Or.inl eq), m⟩)
      · exact Or.inl (Or.inr earlier)
      · exact Or.inr (Or.inl ⟨List.mem_cons.mpr (Or.inr mx), my⟩)
      · exact Or.inr (Or.inr later)
    · rintro ((⟨eq, mem⟩ | earlier) | ⟨mx, my⟩ | later)
      · exact Or.inl ⟨eq, Or.inl mem⟩
      · exact Or.inr (Or.inl earlier)
      · rcases List.mem_cons.mp mx with eq | mem
        · exact Or.inl ⟨eq, Or.inr my⟩
        · exact Or.inr (Or.inr (Or.inl ⟨mem, my⟩))
      · exact Or.inr (Or.inr (Or.inr later))

private theorem before_map_iff {β γ : Type} (f : β → γ)
    (injective : ∀ {x y}, f x = f y → x = y) (xs : List β) (x y : β) :
    Before (f x) (f y) (xs.map f) ↔ Before x y xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map, Before, ih]
    constructor
    · rintro (⟨eq, mm⟩ | later)
      · obtain ⟨a, here, eq'⟩ := mem_map.mp mm
        have same := injective eq'
        rw [same] at here
        exact Or.inl ⟨injective eq, here⟩
      · exact Or.inr later
    · rintro (⟨eq, here⟩ | later)
      · exact Or.inl ⟨congrArg f eq, mem_map.mpr ⟨y, here, rfl⟩⟩
      · exact Or.inr later

inductive Vertex (α : Type)
  | root
  | publicCenter
  | center (i : α)
  | leaf (i : α)

open Vertex

def Adj (rel : α → α → Prop) : Vertex α → Vertex α → Prop
  | root, publicCenter | publicCenter, root => True
  | root, center _ | center _, root => True
  | publicCenter, leaf _ | leaf _, publicCenter => True
  | center i, leaf j | leaf j, center i => i = j ∨ rel i j
  | _, _ => False

def parent : Vertex α → Vertex α
  | root | publicCenter | center _ => root
  | leaf j => center j

def Fresh (rel : α → α → Prop) (scanned : List (Vertex α)) (u v : Vertex α) : Prop :=
  Adj rel u v ∧ v ≠ root ∧ ∀ w, w ∈ scanned → ¬Adj rel w v

/-- The scanned list is stored in reverse order. Fresh vertices are appended
    to the pending queue when its head is scanned. -/
inductive Queue (rel : α → α → Prop) : List (Vertex α) → List (Vertex α) → List (Vertex α) → Prop
  | done {scanned} : Queue rel scanned [] []
  | step {scanned u pending fresh output} :
      (∀ v, v ∈ fresh ↔ Fresh rel scanned u v) → Distinct fresh →
      Queue rel (u :: scanned) (pending ++ fresh) output →
      Queue rel scanned (u :: pending) (u :: output)

def LastNeighbor (rel : α → α → Prop) (order : List (Vertex α)) : Prop :=
  ∀ v, v ≠ root → Adj rel (parent v) v ∧ Before (parent v) v order ∧
    ∀ u, Adj rel u v → Before u v order → u ≠ parent v → Before u (parent v) order

structure VertexOrder {β : Type} (xs : List β) : Prop where
  covers : ∀ x, x ∈ xs
  distinct : Distinct xs

def Realizes (rel : α → α → Prop) (order : List (Vertex α)) : Prop :=
  Queue rel [] [root] order ∧ VertexOrder order ∧ LastNeighbor rel order

def Extends (rel : α → α → Prop) (centers : List α) : Prop :=
  ∀ i j, rel i j → Before i j centers

def encode (centers leaves : List α) : List (Vertex α) :=
  root :: publicCenter :: (centers.map center ++ leaves.map leaf)

private theorem freshRoot (rel : α → α → Prop) (v : Vertex α) :
    Fresh rel [] root v ↔ v = publicCenter ∨ ∃ i, v = center i := by
  cases v <;> simp [Fresh, Adj]

private theorem freshPublic (rel : α → α → Prop) (v : Vertex α) :
    Fresh rel [root] publicCenter v ↔ ∃ i, v = leaf i := by
  cases v <;> simp [Fresh, Adj, List.mem_cons]

private theorem no_fresh_after_centers {rel : α → α → Prop} {scanned : List (Vertex α)}
    (r : root ∈ scanned) (c : publicCenter ∈ scanned) (u v : Vertex α) :
    ¬ Fresh rel scanned u v := by
  intro f
  cases v with
  | root => exact f.2.1 rfl
  | publicCenter => exact f.2.2 root r trivial
  | center _ => exact f.2.2 root r trivial
  | leaf _ => exact f.2.2 publicCenter c trivial

private theorem drained {rel : α → α → Prop} {scanned pending output : List (Vertex α)}
    (run : Queue rel scanned pending output) (r : root ∈ scanned) (c : publicCenter ∈ scanned) :
    output = pending := by
  induction run with
  | done => rfl
  | @step scanned u pending fresh output found _ _ ih =>
    have empty : fresh = [] := by
      cases fresh with
      | nil => rfl
      | cons v rest =>
        exact False.elim (no_fresh_after_centers r c u v
          ((found v).mp (List.mem_cons.mpr (Or.inl rfl))))
    have eq := ih (List.mem_cons.mpr (Or.inr r)) (List.mem_cons.mpr (Or.inr c))
    rw [empty, List.append_nil] at eq
    exact congrArg (List.cons u) eq

private theorem drain {rel : α → α → Prop} {scanned : List (Vertex α)}
    (r : root ∈ scanned) (c : publicCenter ∈ scanned) (pending : List (Vertex α)) :
    Queue rel scanned pending pending := by
  induction pending generalizing scanned with
  | nil => exact Queue.done
  | cons u rest ih =>
    apply Queue.step (fresh := [])
    · intro v
      constructor
      · intro none
        cases none
      · intro f
        exact False.elim (no_fresh_after_centers r c u v f)
    · trivial
    · simpa using ih (List.mem_cons.mpr (Or.inr r)) (List.mem_cons.mpr (Or.inr c))

private theorem unstep {rel : α → α → Prop} {scanned pending output : List (Vertex α)}
    {u : Vertex α} (run : Queue rel scanned (u :: pending) output) :
    ∃ fresh tail, output = u :: tail ∧
      (∀ v, v ∈ fresh ↔ Fresh rel scanned u v) ∧ Distinct fresh ∧
      Queue rel (u :: scanned) (pending ++ fresh) tail := by
  cases run with
  | step found distinct next => exact ⟨_, _, rfl, found, distinct, next⟩

private theorem not_before_head {β : Type} {u v : β} {xs : List β}
    (unique : Distinct (v :: xs)) (before : Before u v (v :: xs)) : False := by
  rcases before with ⟨_, mem⟩ | earlier
  · exact unique.1 mem
  · exact unique.1 (before_members earlier).2

private theorem public_before_private {rel : α → α → Prop} {tail : List (Vertex α)}
    (order : VertexOrder (root :: tail)) (last : LastNeighbor rel (root :: tail)) (i : α) :
    Before publicCenter (center i) (root :: tail) := by
  have publicBeforeLeaf : Before publicCenter (leaf i) (root :: tail) := by
    rcases before_total (x := publicCenter) (y := leaf i) (by intro e; cases e)
        (order.covers _) (order.covers _) with good | bad
    · exact good
    · have tooEarly := (last publicCenter (by intro e; cases e)).2.2 (leaf i) trivial bad
        (by intro e; cases e)
      exact False.elim (not_before_head order.distinct tooEarly)
  exact (last (leaf i) (by intro e; cases e)).2.2 publicCenter trivial publicBeforeLeaf
    (by intro e; cases e)

private theorem homogeneous_map {β γ : Type} (f : β → γ) (xs : List γ)
    (typed : ∀ v, v ∈ xs → ∃ i, v = f i) : ∃ ys : List β, xs = ys.map f := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons u rest ih =>
    obtain ⟨i, eq⟩ := typed u (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨ys, tail⟩ := ih (fun v mem => typed v (List.mem_cons.mpr (Or.inr mem)))
    exact ⟨i :: ys, by rw [eq, tail]; rfl⟩

private theorem mem_complete_map {β γ : Type} (f : β → γ) {xs : List β}
    (full : ∀ x, x ∈ xs) (v : γ) : v ∈ xs.map f ↔ ∃ i, v = f i := by
  rw [mem_map]
  constructor
  · rintro ⟨i, _, eq⟩
    exact ⟨i, eq.symm⟩
  · rintro ⟨i, eq⟩
    exact ⟨i, full i, eq.symm⟩

private theorem order_of_complete_map {β γ : Type} (f : β → γ)
    (injective : ∀ {x y}, f x = f y → x = y) {xs : List β}
    (complete : ∀ v, v ∈ xs.map f ↔ ∃ i, v = f i) (clean : Distinct (xs.map f)) :
    VertexOrder xs := by
  refine ⟨?_, (map_distinct_iff f injective xs).mp clean⟩
  intro i
  obtain ⟨j, mem, same⟩ := mem_map.mp ((complete (f i)).mpr ⟨i, rfl⟩)
  rw [injective same] at mem
  exact mem

/-- The first two dequeue operations and their exact fresh batches force
    the root, public center, private-center list, and leaf list in that order. -/
theorem factor_of_realizes {rel : α → α → Prop} {output : List (Vertex α)}
    (real : Realizes rel output) : ∃ centers leaves,
      VertexOrder centers ∧ VertexOrder leaves ∧ output = encode centers leaves := by
  obtain ⟨run, order, last⟩ := real
  obtain ⟨front, tail, rfl, rootFound, rootDistinct, next⟩ := unstep run
  change Queue rel [root] front tail at next
  have foundRoot : ∀ v, v ∈ front ↔ v = publicCenter ∨ ∃ i, v = center i :=
    fun v => (rootFound v).trans (freshRoot rel v)
  have hub : publicCenter ∈ front := (foundRoot publicCenter).mpr (Or.inl rfl)
  cases front with
  | nil => cases hub
  | cons u remaining =>
    obtain ⟨back, suffix, rfl, scannedHub, backDistinct, afterHub⟩ := unstep next
    have isPublic : u = publicCenter := by
      rcases (foundRoot u).mp (List.mem_cons.mpr (Or.inl rfl)) with eq | ⟨i, eq⟩
      · exact eq
      · subst u
        have impossible := public_before_private order last i
        rcases impossible with ⟨bad, _⟩ | earlier
        · cases bad
        · exact False.elim (not_before_head order.distinct.2 earlier)
    subst u
    have centerPart : ∀ v, v ∈ remaining ↔ ∃ i, v = center i := by
      intro v
      constructor
      · intro mem
        rcases (foundRoot v).mp (List.mem_cons.mpr (Or.inr mem)) with same | good
        · exact False.elim (rootDistinct.1 (same ▸ mem))
        · exact good
      · intro privateVertex
        rcases List.mem_cons.mp ((foundRoot v).mpr (Or.inr privateVertex)) with eq | mem
        · obtain ⟨i, index⟩ := privateVertex
          rw [eq] at index
          cases index
        · exact mem
    have leafPart : ∀ v, v ∈ back ↔ ∃ i, v = leaf i :=
      fun v => (scannedHub v).trans (freshPublic rel v)
    have outputEq := drained afterHub (by simp [List.mem_cons]) (by simp [List.mem_cons])
    obtain ⟨centers, eqC⟩ := homogeneous_map center remaining (fun v mem => (centerPart v).mp mem)
    obtain ⟨leaves, eqL⟩ := homogeneous_map leaf back (fun v mem => (leafPart v).mp mem)
    have cDistinct := rootDistinct.2
    rw [eqC] at centerPart cDistinct outputEq
    rw [eqL] at leafPart backDistinct outputEq
    exact ⟨centers, leaves, order_of_complete_map center Vertex.center.inj centerPart cDistinct,
      order_of_complete_map leaf Vertex.leaf.inj leafPart backDistinct, by rw [outputEq]; rfl⟩

private theorem queue_of_parts (rel : α → α → Prop) {centers leaves : List α}
    (cs : VertexOrder centers) (ls : VertexOrder leaves) : Queue rel [] [root] (encode centers leaves) := by
  change Queue rel [] [root] (root :: publicCenter :: (centers.map center ++ leaves.map leaf))
  apply Queue.step (fresh := publicCenter :: centers.map center)
  · intro v
    rw [List.mem_cons, mem_complete_map center cs.covers, freshRoot]
  · refine ⟨?_, (map_distinct_iff center Vertex.center.inj _).mpr cs.distinct⟩
    intro mem
    obtain ⟨_, eq⟩ := (mem_complete_map center cs.covers publicCenter).mp mem
    cases eq
  · change Queue rel [root] (publicCenter :: centers.map center)
      (publicCenter :: (centers.map center ++ leaves.map leaf))
    apply Queue.step (fresh := leaves.map leaf)
    · intro v
      exact (mem_complete_map leaf ls.covers v).trans (freshPublic rel v).symm
    · exact (map_distinct_iff leaf Vertex.leaf.inj _).mpr ls.distinct
    · exact drain (by simp [List.mem_cons]) (by simp [List.mem_cons]) _

private theorem center_never_in_leaves (leaves : List α) (i : α) : center i ∉ leaves.map leaf := by
  intro mem
  obtain ⟨_, _, eq⟩ := mem_map.mp mem
  cases eq

private theorem unencoded_not_in_tails (centers leaves : List α) (u : Vertex α)
    (tag : u = root ∨ u = publicCenter) : u ∉ centers.map center ++ leaves.map leaf := by
  intro mem
  rcases mem_append.mp mem with hc | hl
  · obtain ⟨_, _, eq⟩ := mem_map.mp hc
    rcases tag with r | p
    · cases eq.trans r
    · cases eq.trans p
  · obtain ⟨_, _, eq⟩ := mem_map.mp hl
    rcases tag with r | p
    · cases eq.trans r
    · cases eq.trans p

private theorem encode_order {centers leaves : List α} (cs : VertexOrder centers) (ls : VertexOrder leaves) :
    VertexOrder (encode centers leaves) := by
  have mapped := distinct_append ((map_distinct_iff center Vertex.center.inj _).mpr cs.distinct)
    ((map_distinct_iff leaf Vertex.leaf.inj _).mpr ls.distinct)
    (fun v mem => by
      obtain ⟨i, _, same⟩ := mem_map.mp mem
      rw [← same]
      exact center_never_in_leaves leaves i)
  constructor
  · intro v
    cases v with
    | root => exact List.mem_cons.mpr (Or.inl rfl)
    | publicCenter => exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    | center i =>
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (mem_append.mpr (Or.inl (mem_map.mpr ⟨i, cs.covers i, rfl⟩))))))
    | leaf i =>
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (mem_append.mpr (Or.inr (mem_map.mpr ⟨i, ls.covers i, rfl⟩))))))
  · refine ⟨?_, unencoded_not_in_tails centers leaves publicCenter (Or.inr rfl), mapped⟩
    intro mem
    rcases List.mem_cons.mp mem with same | tail
    · cases same
    · exact unencoded_not_in_tails centers leaves root (Or.inl rfl) tail

private theorem center_before_leaf {centers leaves : List α} {i j : α}
    (cs : i ∈ centers) (ls : j ∈ leaves) :
    Before (center i) (leaf j) (encode centers leaves) := by
  exact Or.inr (Or.inr ((before_append _ _).mpr (Or.inr (Or.inl
    ⟨mem_map.mpr ⟨i, cs, rfl⟩, mem_map.mpr ⟨j, ls, rfl⟩⟩))))

private theorem center_comparison {centers leaves : List α} {i j : α} :
    Before (center i) (center j) (encode centers leaves) ↔ Before i j centers := by
  apply Iff.trans _ (before_map_iff center Vertex.center.inj centers i j)
  constructor
  · intro early
    rcases early with ⟨impossible, _⟩ | tail
    · cases impossible
    · rcases tail with ⟨impossible, _⟩ | inBoth
      · cases impossible
      · rcases (before_append _ _).mp inBoth with same | crossing | latter
        · exact same
        · exact False.elim (center_never_in_leaves leaves j crossing.2)
        · exact False.elim (center_never_in_leaves leaves i (before_members latter).1)
  · intro early
    exact Or.inr (Or.inr ((before_append _ _).mpr (Or.inl early)))

private theorem public_before_center {centers leaves : List α} {i : α} (mem : i ∈ centers) :
    Before publicCenter (center i) (encode centers leaves) :=
  Or.inr (Or.inl ⟨rfl, mem_append.mpr (Or.inl (mem_map.mpr ⟨i, mem, rfl⟩))⟩)

private theorem public_before_leaf {centers leaves : List α} {i : α} (mem : i ∈ leaves) :
    Before publicCenter (leaf i) (encode centers leaves) :=
  Or.inr (Or.inl ⟨rfl, mem_append.mpr (Or.inr (mem_map.mpr ⟨i, mem, rfl⟩))⟩)

private theorem last_of_extension {rel : α → α → Prop} {centers leaves : List α}
    (cs : VertexOrder centers) (ls : VertexOrder leaves) (extension : Extends rel centers) :
    LastNeighbor rel (encode centers leaves) := by
  have order := encode_order cs ls
  intro v nr
  cases v with
  | root => exact False.elim (nr rfl)
  | publicCenter =>
    refine ⟨trivial, Or.inl ⟨rfl, List.mem_cons.mpr (Or.inl rfl)⟩, ?_⟩
    intro u adj early diff
    cases u with
    | root => exact False.elim (diff rfl)
    | publicCenter => cases adj
    | center _ => cases adj
    | leaf i => exact False.elim (before_asymm order.distinct early (public_before_leaf (ls.covers i)))
  | center i =>
    refine ⟨trivial, Or.inl ⟨rfl, List.mem_cons.mpr (Or.inr
      (mem_append.mpr (Or.inl (mem_map.mpr ⟨i, cs.covers i, rfl⟩))))⟩, ?_⟩
    intro u adj early diff
    cases u with
    | root => exact False.elim (diff rfl)
    | publicCenter => cases adj
    | center _ => cases adj
    | leaf j => exact False.elim (before_asymm order.distinct early (center_before_leaf (cs.covers i) (ls.covers j)))
  | leaf j =>
    refine ⟨Or.inl rfl, center_before_leaf (cs.covers j) (ls.covers j), ?_⟩
    intro u adj _ diff
    cases u with
    | root => cases adj
    | publicCenter => exact public_before_center (cs.covers j)
    | center i =>
      rcases adj with same | req
      · exact False.elim (diff (congrArg center same))
      · exact center_comparison.mpr (extension i j req)
    | leaf _ => cases adj

theorem extension_of_encoded_last {rel : α → α → Prop} {centers leaves : List α}
    (irreflexive : ∀ i, ¬ rel i i) (cs : VertexOrder centers) (ls : VertexOrder leaves)
    (last : LastNeighbor rel (encode centers leaves)) : Extends rel centers := by
  intro i j req
  have diff : i ≠ j := by
    intro same
    rw [same] at req
    exact irreflexive j req
  have before := (last (leaf j) (by intro eq; cases eq)).2.2 (center i) (Or.inr req)
    (center_before_leaf (cs.covers i) (ls.covers j)) (fun eq => diff (Vertex.center.inj eq))
  exact center_comparison.mp before

/-- Every source extension and every ordering of the leaves lifts to a real run. -/
theorem realizes_encode {rel : α → α → Prop} {centers leaves : List α}
    (cs : VertexOrder centers) (ls : VertexOrder leaves) (extension : Extends rel centers) :
    Realizes rel (encode centers leaves) :=
  ⟨queue_of_parts rel cs ls, encode_order cs ls, last_of_extension cs ls extension⟩

theorem realizes_iff_extension_and_leaf_order {rel : α → α → Prop} {output : List (Vertex α)}
    (irreflexive : ∀ i, ¬ rel i i) :
    Realizes rel output ↔ ∃ centers leaves,
      VertexOrder centers ∧ VertexOrder leaves ∧ Extends rel centers ∧ output = encode centers leaves := by
  constructor
  · intro h
    obtain ⟨centers, leaves, cs, ls, rfl⟩ := factor_of_realizes h
    exact ⟨centers, leaves, cs, ls, extension_of_encoded_last irreflexive cs ls h.2.2, rfl⟩
  · rintro ⟨_, _, cs, ls, extension, rfl⟩
    exact realizes_encode cs ls extension

private def Discovered (rel : α → α → Prop) (scanned : List (Vertex α)) (v : Vertex α) : Prop :=
  v = root ∨ ∃ w, w ∈ scanned ∧ Adj rel w v

private theorem discovered_cons {rel : α → α → Prop} {scanned : List (Vertex α)} {u v : Vertex α}
    (was : Discovered rel scanned v) : Discovered rel (u :: scanned) v := by
  rcases was with root | ⟨w, mem, edge⟩
  · exact Or.inl root
  · exact Or.inr ⟨w, List.mem_cons.mpr (Or.inr mem), edge⟩

private theorem fresh_excludes_discovered {rel : α → α → Prop} {scanned : List (Vertex α)} {u v : Vertex α}
    (fresh : Fresh rel scanned u v) (was : Discovered rel scanned v) : False := by
  rcases was with root | ⟨w, mem, edge⟩
  · exact fresh.2.1 root
  · exact fresh.2.2 w mem edge

private theorem queue_distinct {rel : α → α → Prop} {scanned pending output : List (Vertex α)}
    (run : Queue rel scanned pending output) (unique : Distinct pending)
    (processed : ∀ v, v ∈ scanned → Discovered rel scanned v)
    (waiting : ∀ v, v ∈ pending → Discovered rel scanned v)
    (separate : ∀ v, v ∈ pending → v ∉ scanned) :
    Distinct output ∧ ∀ v, v ∈ output → v ∉ scanned := by
  induction run with
  | done => exact ⟨trivial, by intro _ mem; cases mem⟩
  | @step scanned u pending fresh output found freshDistinct _ ih =>
    have uWaiting : u ∈ u :: pending := List.mem_cons.mpr (Or.inl rfl)
    have uSeen := waiting u uWaiting
    have notQueued : ∀ v, v ∈ pending → v ∉ fresh := by
      intro v queued new
      exact fresh_excludes_discovered ((found v).mp new) (waiting v (List.mem_cons.mpr (Or.inr queued)))
    have processed' : ∀ v, v ∈ u :: scanned → Discovered rel (u :: scanned) v := by
      intro v mem
      rcases List.mem_cons.mp mem with eq | old
      · subst v
        exact discovered_cons uSeen
      · exact discovered_cons (processed v old)
    have waiting' : ∀ v, v ∈ pending ++ fresh → Discovered rel (u :: scanned) v := by
      intro v mem
      rcases mem_append.mp mem with queued | new
      · exact discovered_cons (waiting v (List.mem_cons.mpr (Or.inr queued)))
      · exact Or.inr ⟨u, List.mem_cons.mpr (Or.inl rfl), ((found v).mp new).1⟩
    have separate' : ∀ v, v ∈ pending ++ fresh → v ∉ u :: scanned := by
      intro v mem earlier
      rcases mem_append.mp mem with queued | new
      · rcases List.mem_cons.mp earlier with eq | old
        · exact unique.1 (eq ▸ queued)
        · exact separate v (List.mem_cons.mpr (Or.inr queued)) old
      · apply fresh_excludes_discovered ((found v).mp new)
        rcases List.mem_cons.mp earlier with eq | old
        · exact eq ▸ uSeen
        · exact processed v old
    have rest := ih (distinct_append unique.2 freshDistinct notQueued) processed' waiting' separate'
    refine ⟨⟨fun mem => rest.2 u mem (List.mem_cons.mpr (Or.inl rfl)), rest.1⟩, ?_⟩
    intro v mem old
    rcases List.mem_cons.mp mem with eq | later
    · exact separate v (List.mem_cons.mpr (Or.inl eq)) old
    · exact rest.2 v later (List.mem_cons.mpr (Or.inr old))

theorem vertexOrder_of_queue_and_last {rel : α → α → Prop} {output : List (Vertex α)}
    (run : Queue rel [] [root] output) (last : LastNeighbor rel output) : VertexOrder output := by
  have unique := (queue_distinct run (by simp [Distinct]) (by intro _ mem; cases mem)
    (by
      intro v mem
      rcases List.mem_cons.mp mem with eq | bad
      · exact Or.inl eq
      · cases bad)
    (by intro _ _ mem; cases mem)).1
  refine ⟨?_, unique⟩
  intro v
  by_cases nr : v = root
  · obtain ⟨_, _, eq, _, _, _⟩ := unstep run
    rw [nr, eq]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact (before_members (last v nr).2.1).2

/-- An operational queue run with the designated last neighbors is exactly a
    source linear extension followed by an arbitrary leaf order. -/
theorem fifo_iff_extension_and_leaf_order {rel : α → α → Prop} {output : List (Vertex α)}
    (irreflexive : ∀ i, ¬ rel i i) :
    (Queue rel [] [root] output ∧ LastNeighbor rel output) ↔ ∃ centers leaves,
      VertexOrder centers ∧ VertexOrder leaves ∧ Extends rel centers ∧ output = encode centers leaves := by
  constructor
  · rintro ⟨run, last⟩
    exact (realizes_iff_extension_and_leaf_order irreflexive).mp
      ⟨run, vertexOrder_of_queue_and_last run last, last⟩
  · intro parts
    have witness := (realizes_iff_extension_and_leaf_order irreflexive).mpr parts
    exact ⟨witness.1, witness.2.2⟩

private def pick {β γ : Type} (tag : β → Option γ) : List β → List γ
  | [] => []
  | u :: xs =>
    match tag u with
    | none => pick tag xs
    | some v => v :: pick tag xs

private theorem pick_append {β γ : Type} (tag : β → Option γ) (xs ys : List β) :
    pick tag (xs ++ ys) = pick tag xs ++ pick tag ys := by
  induction xs with
  | nil => rfl
  | cons u xs ih => cases h : tag u <;> simp [pick, h, ih]

private theorem pick_map_some {β γ : Type} (tag : γ → Option β) (f : β → γ)
    (selected : ∀ x, tag (f x) = some x) (xs : List β) : pick tag (xs.map f) = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [pick, selected, ih]

private theorem pick_map_none {β γ δ : Type} (tag : γ → Option δ) (f : β → γ)
    (excluded : ∀ x, tag (f x) = none) (xs : List β) : pick tag (xs.map f) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [pick, excluded, ih]

private def centerTag : Vertex α → Option α
  | center i => some i
  | _ => none

private def leafTag : Vertex α → Option α
  | leaf i => some i
  | _ => none

def decode (output : List (Vertex α)) : List α × List α :=
  (pick centerTag output, pick leafTag output)

theorem decode_encode (centers leaves : List α) : decode (encode centers leaves) = (centers, leaves) := by
  simp only [decode, encode, pick, centerTag, leafTag, pick_append]
  rw [pick_map_some centerTag center (fun _ => rfl), pick_map_none centerTag leaf (fun _ => rfl),
    pick_map_none leafTag center (fun _ => rfl), pick_map_some leafTag leaf (fun _ => rfl)]
  simp

theorem encode_decode_of_fifo {rel : α → α → Prop} {output : List (Vertex α)}
    (run : Queue rel [] [root] output) (last : LastNeighbor rel output) :
    encode (decode output).1 (decode output).2 = output := by
  have real : Realizes rel output := ⟨run, vertexOrder_of_queue_and_last run last, last⟩
  obtain ⟨centers, leaves, _, _, rfl⟩ := factor_of_realizes real
  rw [decode_encode]

theorem decoded_parts_of_fifo {rel : α → α → Prop} {output : List (Vertex α)}
    (irreflexive : ∀ i, ¬ rel i i) (run : Queue rel [] [root] output) (last : LastNeighbor rel output) :
    VertexOrder (decode output).1 ∧ VertexOrder (decode output).2 ∧ Extends rel (decode output).1 := by
  obtain ⟨centers, leaves, cs, ls, extension, rfl⟩ :=
    (fifo_iff_extension_and_leaf_order irreflexive).mp ⟨run, last⟩
  rw [decode_encode]
  exact ⟨cs, ls, extension⟩

abbrev ExtensionAndLeaves (rel : α → α → Prop) :=
  { orders : List α × List α // VertexOrder orders.1 ∧ VertexOrder orders.2 ∧ Extends rel orders.1 }

abbrev FifoWitness (rel : α → α → Prop) :=
  { output : List (Vertex α) // Queue rel [] [root] output ∧ LastNeighbor rel output }

def liftWitness {rel : α → α → Prop} (parts : ExtensionAndLeaves rel) : FifoWitness rel :=
  let run := realizes_encode parts.property.1 parts.property.2.1 parts.property.2.2
  ⟨encode parts.val.1 parts.val.2, run.1, run.2.2⟩

def projectWitness {rel : α → α → Prop} (irreflexive : ∀ i, ¬ rel i i)
    (witness : FifoWitness rel) : ExtensionAndLeaves rel :=
  ⟨decode witness.val, decoded_parts_of_fifo irreflexive witness.property.1 witness.property.2⟩

theorem project_liftWitness {rel : α → α → Prop} (irreflexive : ∀ i, ¬ rel i i)
    (parts : ExtensionAndLeaves rel) : projectWitness irreflexive (liftWitness parts) = parts := by
  apply Subtype.eq
  exact decode_encode parts.val.1 parts.val.2

theorem lift_projectWitness {rel : α → α → Prop} (irreflexive : ∀ i, ¬ rel i i)
    (witness : FifoWitness rel) : liftWitness (projectWitness irreflexive witness) = witness := by
  apply Subtype.eq
  exact encode_decode_of_fifo witness.property.1 witness.property.2

#print axioms factor_of_realizes
#print axioms realizes_encode
#print axioms vertexOrder_of_queue_and_last
#print axioms fifo_iff_extension_and_leaf_order
#print axioms decode_encode
#print axioms encode_decode_of_fifo
#print axioms decoded_parts_of_fifo
#print axioms project_liftWitness
#print axioms lift_projectWitness

end LastIn.FifoLower
