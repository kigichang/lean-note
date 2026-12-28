example (n : Nat) : n * 0 = 0 := by rfl
-- example (n : Nat) : 0 * n = 0 := by rfl

example : 2 * 5 = 10 := by rfl
example (n : Nat) : n + 2 = (n + 1) + 1 := by rfl

-- exercise 1

example (n : Nat) : n + 0 = n := by rfl

-- exercise 2

theorem zero_right (n : Nat) : n + 0 = n := by rfl

example (k : Nat) : k + 0 = k := zero_right k
