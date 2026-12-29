example (x y z : Nat) (hxy : x = y + 1)  (hyz : y = z) : x = z + 1 := by
  rw[← hyz]; exact hxy

example (x y z : Nat) (hxy : x = y + 1) (hyz : y = z) : x = z + 1 := by
  rw [← hyz, hxy]

-- ∵ x = y + 1 ∧ y = z ∴ x = y + 1 = z + 1
example (x y z : Nat) (hxy : x = y + 1) (hyz : y = z) : x = z + 1 := by
  calc x = y + 1 := by rw [hxy]
  _ = z + 1 :=  by rw [hyz]

example (x y z : Nat) (hxy : x = y + 1) (hyz : y = z) : x = z + 1 := by
  calc x = y + 1 := hxy
  _ = z + 1 := by rw [hyz] -- 因為需要代入，所以要用 `rw`

example (a b c : Nat) (h1 : a < b) (h2 : b = c) : a < c := by
  calc a < b := h1
  _ = c := h2 -- 因為上一行右邊的式子可以直接用式子取代，可以省略 `by`

-- Invalid rewrite argument: Expected an equality or iff proof or definition name, but `h1` is a proof of a < b
-- 不能把不等式證明當成 rewrite (`rw`) 規則
-- example (a b c : Nat) (h1 : a < b) (h2 : b = c) : a < c := by
--   rw [← h2, h1]

example (a b c : Nat) (h1 : a < b) (h2 : b = c) : a < c := by
  rw [← h2]; exact h1

-- example (x y z : Nat) (hxy : x = y + 1) (hyz : y = z)  : x = z + 2 := by
--   calc x = y + 1 := by rw [hxy]
--   _ = z + 2 := by rw [hxy]


example (a b : Nat) (h : a = b) : (a + 0) + 2 = b + 2 := by
  calc (a + 0) + 2 = a + 2 := by rfl
  _ = b + 2 := by rw [h]

-- example (a b : Nat) (h : a + 2 = b + 2) : (a + 0) + 2 = b + 2 := by
--   calc (a + 0) + 2 = a + 2 := by rfl
--   _ = b + 2 := h -- 因為上一行右邊的式子可以直接用式子取代，可以省略 `by`

-- exercise 1

example (a b c : Nat) (hab : a = b) (hbc : b = c) : a + 1 = c + 1 := by
  calc a + 1 = b + 1 := by rw [hab]
  _ = c + 1 := by rw [hbc]

-- exercise 2

example (a b c : Nat) (h1 : a = b) (h2 : b < c) : a < c := by
  rw [h1]
  exact h2

-- exercise 3

example (x y : Nat) (h : x = y + 2) : x + 1 = y + 3 := by
  calc x + 1 = y + 2 + 1 := by rw [h]
  _ = y + 3 := by rfl
