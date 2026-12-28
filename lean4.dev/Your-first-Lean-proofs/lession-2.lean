-- example (A B : Prop) (ha : A) (hb : B): B := by

-- use `_` like rust.

example (A B : Prop) (ha : A) (hb : B) : B := by exact hb -- warn
example (A B : Prop) (_ha : A) (hb : B) : B := by exact hb
example (A B : Prop) (_ : A) (hb : B) : B := by exact hb

example (n : Nat) (h1 : n > 0) (h2 : n < 10) : n > 0 := by exact h1 -- warn
example (n : Nat) (h1 : n > 0) (_h2 : n < 10) : n > 0 := by exact h1
example (n : Nat) (h1 : n > 0) (_ : n < 10): n > 0 := by exact h1

-- exercise 1

example (P : Prop) (h : P): P := by exact h

-- exercise 2

-- example (P Q : Prop) (hp : P) (hq : Q) : Q := by exact Q
example (P Q : Prop) (_hp : P) (hq : Q) : Q := by exact hq
