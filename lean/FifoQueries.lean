import Init

namespace LastIn.FifoQueries

def encode (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * encode base xs

def decode (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % base :: decode base n (value / base)

theorem decode_encode (base : Nat) (positive : 0 < base) (digits : List Nat)
    (bounded : ∀ x ∈ digits, x < base) :
    decode base digits.length (encode base digits) = digits := by
  induction digits with
  | nil => rfl
  | cons x xs ih =>
    have small := bounded x (List.Mem.head _)
    have tail : ∀ t ∈ xs, t < base := fun t h => bounded t (List.Mem.tail _ h)
    simp only [List.length_cons, encode, decode, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt small, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt small,
      Nat.zero_add, ih tail]

def zeroCount : List Nat → Nat
  | [] => 0
  | 0 :: xs => zeroCount xs + 1
  | (_+1) :: xs => zeroCount xs

def lowerPositive : List Nat → List Nat
  | [] => []
  | 0 :: xs => lowerPositive xs
  | (x+1) :: xs => x :: lowerPositive xs

def histogram : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, costs => zeroCount costs :: histogram n (lowerPositive costs)

def score (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => base^x + score base xs

theorem score_step (base : Nat) (costs : List Nat) :
    score base costs = zeroCount costs + base * score base (lowerPositive costs) := by
  induction costs with
  | nil => simp [score, zeroCount, lowerPositive]
  | cons x xs ih =>
    cases x with
    | zero => simp [score, zeroCount, lowerPositive, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    | succ x =>
      simp only [score, zeroCount, lowerPositive, Nat.pow_succ, Nat.mul_add]
      rw [ih]
      simp only [Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem lower_bound (costs : List Nat) (n : Nat) (h : ∀ x ∈ costs, x < n+1) :
    ∀ t ∈ lowerPositive costs, t < n := by
  induction costs with
  | nil => simp [lowerPositive]
  | cons x xs ih =>
    have ht := ih (fun t hm => h t (List.Mem.tail _ hm))
    cases x with
    | zero => exact ht
    | succ x =>
      have hx := h (x+1) (List.Mem.head _)
      intro t hm
      cases hm with
      | head => omega
      | tail _ mem => exact ht _ mem

theorem encode_histogram (base n : Nat) (costs : List Nat)
    (bounded : ∀ x ∈ costs, x < n) :
    encode base (histogram n costs) = score base costs := by
  induction n generalizing costs with
  | zero =>
    cases costs with
    | nil => rfl
    | cons x xs => exact False.elim (Nat.not_lt_zero x (bounded x (List.Mem.head _)))
  | succ n ih =>
    rw [histogram, encode, ih _ (lower_bound costs n bounded), ← score_step]

def selectBlock (i : Nat) (blocks : List (List α)) : Option α :=
  match blocks with
  | [] => none
  | b :: bs => if i < b.length then b.get? i else selectBlock (i-b.length) bs

theorem selectBlock_eq_index (blocks : List (List α)) (i : Nat) :
    selectBlock i blocks = blocks.join.get? i := by
  induction blocks generalizing i with
  | nil => rfl
  | cons b bs ih =>
    change (if i < b.length then b.get? i else selectBlock (i-b.length) bs) =
      (b ++ bs.join).get? i
    by_cases h : i < b.length
    · rw [if_pos h, List.get?_append h]
    · rw [if_neg h, ih, List.get?_append_right (Nat.le_of_not_gt h)]

#print axioms decode_encode
#print axioms score_step
#print axioms encode_histogram
#print axioms selectBlock_eq_index

end LastIn.FifoQueries
