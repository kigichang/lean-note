-- example (A : Prop) (ha: A) : A ∧ (2 + 2 = 4) := by
example (A : Prop) (ha: A) : A ∧ (2 + 2 = 4) := by
  constructor
  · exact ha
  · rfl

-- exercise 1

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq

-- exercise 2

example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ (Q ∧ R) := by
  constructor
  · exact hp
  constructor
  · exact hq
  · exact hr

-- exercise 3

example (n : Nat) (h : n > 0) : n > 0 ∧ n + 0 = n := by
  constructor
  · exact h
  · rfl
