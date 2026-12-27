-- example : 2 + 3 = 5 := by
--   rlf

-- example : 2 + 3 = 6 := by
--   rfl

example : 2 + 3 = 5 := by rfl

-- exercise 1
example : 6 * 7 = 42 := by rfl

-- exercise 2
-- theorem sum_check : 3 + 4 = 8 := by rfl
theorem sum_check : 3 + 4 = 7 := by rfl

example : 3 + 4 = 7 := sum_check

-- exercise 3
def double (n : Nat) : Nat := n + n
#eval double 21
