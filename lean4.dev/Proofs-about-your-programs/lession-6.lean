def double (n : Nat) : Nat := n + n

theorem double_pos (n : Nat) (h : 0 < n) : 0 < double n := by
  unfold double
  omega

def addFee (n : Nat) : Nat := n + 3

theorem addFee_respects_eq (a b : Nat) (h : a = b) : addFee a = b + 3 := by
  unfold addFee
  rw [h]

-- exercise 1

theorem double_substitue (a b : Nat) (h : a = b) : double a = b + b := by
  unfold double
  rw [h]

theorem double_successor (n : Nat) : double (n + 1) = n + n + 2 := by
  unfold double
  omega

example (a b : Nat) (h : a = b) : double a = b + b := double_substitue a b h

example (n : Nat) : double (n + 1) = n + n + 2 := double_successor n


-- exercise 2

theorem double_mono (a b : Nat) (h : a ≤ b) : double a ≤ double b := by
  unfold double
  omega

example (x y : Nat) (hxy : x ≤ y) : double x ≤ double y := double_mono x y hxy

-- exercise 3

example (k : Nat) (hk : 0 < k) : 0 < double k := double_pos k hk
