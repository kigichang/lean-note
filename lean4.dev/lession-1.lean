example : 2 + 3 = 5 := by rfl

theorem five : 2 + 3 = 5 := by rfl

-- exercise 1
example : 4 + 4 = 8 := by rfl

-- exercise 2
theorem my_first : 7 * 6 = 42 := by rfl

example : 7 * 6 = 42 := my_first

-- exercise 3
theorem lean_length : "Lean".length = 4 := by rfl

example : "Lean".length = 4 := lean_length
