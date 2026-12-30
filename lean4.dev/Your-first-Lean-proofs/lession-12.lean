example (A B C : Prop) (left : A → B) (right : A → C) : A → B ∧ C := by
  intro ha
  constructor
  · exact left ha
  · exact right ha

example (A B C : Prop) (left : A → B) (right : A → C) : A → B ∧ C := by
  intro ha
  constructor
  · apply left
    exact ha
  · apply right
    exact ha

-- exercise 1

example (P Q R S : Prop) (f : P → R) (g : Q → S) : P ∧ Q → R ∧ S := by
  intro h
  obtain ⟨ hp, hq ⟩ := h
  constructor
  · exact f hp
  · exact g hq

-- exercise 2

example (P Q R : Prop) (h : P ∧ Q) (f : P → Q → R) : R ∧ Q := by
  obtain ⟨ hp, hq ⟩ := h
  constructor
  · exact f hp hq
  · exact hq

-- exercise 3

example (P Q R S : Prop) (f : P → Q) (g : Q → R) (k : R → S) : P → S ∧ Q := by
  intro hp
  constructor
  · exact k (g (f hp))
  · exact f hp
