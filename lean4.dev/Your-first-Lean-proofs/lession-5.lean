-- like scala partial and compose functions

example (A B C : Prop) (f : A → B) (g : B → C) (ha : A) : C := by
  exact g (f ha)

example (A B C : Prop) (f : A → B) (g : B → C) (ha : A) : C := by
  apply g
  apply f
  exact ha

-- exercise 1

example (P Q : Prop) (hpq : P → Q) (hp : P) : Q := by
  apply hpq
  apply hp

example (P Q : Prop) (hpq : P → Q) (hp : P) : Q := by
  exact hpq hp

-- exercise 2

example (P Q R : Prop) (f : P → Q) (g : Q → R) : P → R := by
  intro hp
  exact g (f hp)

example (P Q R : Prop) (f : P → Q) (g : Q → R) : P → R := by
  intro hp
  apply g
  apply f
  exact hp

-- exercise 3

example (P Q R : Prop) (f : P → Q → R) (hp : P) (hq : Q) : R := by
  exact f hp hq

example (P Q R : Prop) (f : P → Q → R) (hp : P) (hq : Q) : R := by
  apply f
  exact hp
  exact hq
