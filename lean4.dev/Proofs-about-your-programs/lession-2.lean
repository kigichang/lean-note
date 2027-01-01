example (n : Nat) (h : n = 2) : n + 0 + 1 = 3 := by
  rw[h]

example (n : Nat) (h : n = 2) : n + 0 + 1 = 3 := by
  omega

example (n : Nat) (h : n = 2) : n + 0 + 1 = 3 := by
  simp[h]

example (n : Nat) (h : n = 2) : n + 0 + 1 = 3 := by
  simp -- ⊢ n = 2
  exact h

example (xs : List Nat) : ([] ++ xs).length = xs.length := by
  simp

-- exercise 1

def firstItem (xs : List Nat) : Option Nat := xs.head?

example (x : Nat) (xs : List Nat) : firstItem (x :: xs) = some x := by
  unfold firstItem
  simp

-- exercise 2

example (xs ys : List Nat) (h : xs = []) : (xs ++ ys).length = ys.length := by
  rw [h]
  simp

-- exercise 3

example (a b : Nat) (h : a = b) : a + 0 = b * 1 := by
  rw [h]
  simp

example (a b : Nat) (h : a = b) : a + 0 = b * 1 := by
  omega
