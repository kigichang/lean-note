example (x y : Nat) (h : x = 3) (hy : y = 4) : x + y = 7 := by
  rw [h, hy]

example (x y : Nat) (h : x = y) (hx : x = 5) : y = 5 := by
  rw [← h, hx]

example (a b : Nat) : a + b = b + a := by
  rw [Nat.add_comm]

-- exercise 1

example (f : Nat → Nat) (a b : Nat) (h : a = b) (hb : f b = 7) :  f a = 7 := by
  rw [h, hb]

-- exercise 2

example (f : Nat → Nat) (a b : Nat) (h : a = b) (ha : f a = 1) : f b = 1 := by
  rw [← h, ha]

example (f : Nat → Nat) (a b : Nat) (h : a = b) (ha : f a = 1) : f b = 1 := by
  rw [← h]
  exact ha

-- exercise 3

example (a b : Nat) (f : Nat → Nat) (h : f (b + a) = 0) : f (a + b) = 0 := by
  rw [Nat.add_comm,  h]

example (a b : Nat) (f : Nat → Nat) (h : f (b + a) = 0) : f (a + b) = 0 := by
  rw [Nat.add_comm]; exact h
