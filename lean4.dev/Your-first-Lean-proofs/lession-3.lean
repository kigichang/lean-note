-- example (A B : Prop) (hb : B) : A → B := by
example (A B : Prop) (hb : B) : A → B := by
  intro ha
  exact hb

-- exercise 1

example (P : Prop) : P → P := by
  intro h
  exact h


-- exercise 2

example (P Q : Prop) : P → Q → P := by
  intro hp hq
  exact hp
