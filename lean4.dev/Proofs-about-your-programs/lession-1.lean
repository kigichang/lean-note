def double (n : Nat) : Nat := n + n

example (n : Nat) : double n = n + n := by
  unfold double
  rfl

def addFee(n : Nat) : Nat := n + 3

example (n : Nat) (h : n = 10) : addFee (double n) = 23 := by
  unfold double -- ⊢ addFee (n + n) = 23
  unfold addFee -- ⊢ n + n + 3 = 23
  rw [h]


example (n : Nat) (h : n = 10) : addFee (double n) = 23 := by
  unfold addFee -- ⊢ double n + 3 = 23
  unfold double -- ⊢ n + n + 3 = 23
  rw [h]

example (n : Nat) (h : n = 10) : addFee (double n) = 23 := by
  unfold addFee double
  rw [h]


-- exercise 1

example (n : Nat) (h : n = 5) : double n = 10 := by
  unfold double
  rw [h]

example (n : Nat) (h : n = 5) : double n = 10 := by
  rw[h]
  rfl


-- exercise 2

def  quadruple (n : Nat) : Nat := double (double n)

example (n : Nat) : quadruple n = n + n + (n + n) := by
  unfold quadruple -- ⊢ double (double n) = n + n + (n + n)
  unfold double -- ⊢ n + n + (n + n) = n + n + (n + n)
  rfl
