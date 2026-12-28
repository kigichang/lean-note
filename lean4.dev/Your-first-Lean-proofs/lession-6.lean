example (A B C : Prop) (hab : A → B) (hbc : B → C) (ha : A) : C := by
  have hb : B := by exact hab ha
  exact hbc hb

example (A B : Prop) (ha : A) (f : A → (1 + 1 = 2) → B) : B  := by
  have two : 1 + 1 = 2 := by rfl
  exact f ha two

-- exercise 1

example (P Q R : Prop) (hpq : P → Q) (hpr : P → R) (hp : P) : Q ∧ R := by
  constructor
  · exact hpq hp
  · exact hpr hp

-- exercise 2

example (P Q R : Prop) (hq : Q) (hr : R) (f : Q ∧ R → P) : P := by
  have hqr : Q ∧ R := by
    constructor
    · exact hq
    · exact hr
  exact f hqr

-- exercise 3

example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → Q ∧ R := by
  intro hp
  constructor
  · exact hpq hp
  · exact hqr (hpq hp)
