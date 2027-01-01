example (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  omega

-- example (n : Nat) : n + 1 < n := by
--   omega

def increase (n : Nat) : Nat := n + 1

example (a b : Nat) (h : a ≤ b) : increase a ≤ increase b := by
  unfold increase
  omega

example (n : Nat) : 0 + n = n := by
  omega

example (n : Nat) : 0 + n = n := by
  omega

example (n : Nat) : 0 + n = n := by
  simp

-- exercise 1

example (a b : Nat) (h : b ≤ a) : a - b + b = a := by
  omega

-- exercise 2

-- theorem bump (n : Nat) : increase n < n := by
--   unfold increase
--   omega

theorem bump (n : Nat) : n < increase n := by
  unfold increase
  omega

example (k : Nat) : k < increase k := bump k

-- exercise 3

structure Point where
  x : Nat
  y : Nat

def shiftX (p : Point) (amount: Nat) : Point :=
  { p with x := p.x + amount}

example (p : Point) (a b : Nat) : shiftX (shiftX p a) b = shiftX p (a + b) := by
  unfold shiftX
  simp
  omega
