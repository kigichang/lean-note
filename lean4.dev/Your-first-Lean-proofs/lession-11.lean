def toggleBool : Bool → Bool
  | true => false
  | false => true

-- example (b : Bool) : toggleBool b ≠ b := by
--   cases b with
--   | false => decide
--   | true => skip -- ⊢ toggleBool true ≠ true

example (b : Bool) : toggleBool b ≠ b := by
  cases b with
  | false => decide
  | true => decide

-- example (b : Bool) (h : b = true) : (b || false) = true := by
--   cases b with
--   | false => skip
--   | true => rfl

example (b : Bool) (h : b = true) : (b || false) = true := by
  cases b with
  | false => contradiction -- 矛盾
  | true => rfl

example (b c : Bool) : (b && (c && b)) = (b && c) := by
  cases b with
  | false => rfl
  | true =>
    cases c with
    | false => rfl
    | true => rfl

-- exercise 1

example (b : Bool) : toggleBool (toggleBool b) = b := by
  cases b with
  | true => rfl
  | false => rfl

-- exercise 2

example (b : Bool) (h : toggleBool b = true) : b = false := by
  cases b with
  | false => rfl -- 假設 toggleBool false = true 成立，∴ b = false
  | true => contradiction -- 假設 toggleBool true = true 不成立，∴ b ≠ true

-- exercise 3

-- example (b c : Bool) : (b || c) = (c || b) := by rw [Bool.or_comm]

example (b c : Bool) : (b || c) = (c || b) := by
  cases b with
  | true =>
    cases c with
    | true => rfl
    | false => rfl
  | false =>
    cases c with
      | true => rfl
      | false => rfl
