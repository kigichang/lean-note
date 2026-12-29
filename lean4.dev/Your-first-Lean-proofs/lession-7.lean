example (A B : Prop) (h : A ∧ (A → B)) : B := by
  obtain ⟨ ha, hab ⟩  := h
  exact hab ha

example (A B : Prop) (h : A ∧ (A -> B)) : B := by
  obtain ⟨ ha, hab ⟩ := h
  apply hab
  apply ha

example (A : Prop) (ha : A) : A ∧ (1 + 1 = 2) := by
  exact ⟨ ha, rfl ⟩

-- example in lession 6
-- P → Q ∧ R  => P → Q ∧ P → R
example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → Q ∧ R := by
  intro hp
  exact ⟨ hpq hp, hqr (hpq hp)⟩

-- exercise 1

-- use projections `.1` and `.2`
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  exact ⟨ h.2, h.1 ⟩

-- use obtain to destruct `h`
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨ h1, h2 ⟩ := h
  exact ⟨ h2, h1⟩

-- exercise 2

example (P Q R: Prop) (h : P ∧ Q ∧ R) : R ∧ P := by
  obtain ⟨ hp, hqr ⟩ := h
  obtain ⟨ hq, hr ⟩ := hqr
  exact ⟨ hr, hp ⟩

example (P Q R : Prop) (h : P ∧ Q ∧ R) : R ∧ P := by
  obtain ⟨ hp, hq, hr ⟩ := h
  exact ⟨ hr, hp ⟩

-- exercise 3

example (P Q R : Prop) (h : P ∧ Q) (f : P → Q → R) : R := by
  apply f
  exact h.1
  exact h.2

example (P Q R : Prop) (h : P ∧ Q) (f : P → Q → R) : R := by
  exact f h.1 h.2

example (P Q R : Prop) (h : P ∧ Q) (f : P → Q → R) : R := by
  obtain ⟨hp, hq⟩ := h
  apply f
  exact hp
  exact hq

example (P Q R : Prop) (h : P ∧ Q) (f : P → Q → R) : R := by
  obtain ⟨hp, hq⟩ := h
  exact f hp hq
