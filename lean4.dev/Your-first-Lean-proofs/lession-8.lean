-- example (A B : Prop) (ha : A) (hb : B) : B ∧ A := by
--   constructor
--   · exact hb
--   · sorry

-- example (A B : Prop) (ha : A) (hb : B) : B ∧ A := by
--   constructor
--   · exact hb
--   · skip

example (A B : Prop) (ha : A) (hb: B) : B ∧ A := by
  constructor
  · exact hb
  · exact ha

-- exercise 1

example (P Q R : Prop) (hqr : Q → R) : P ∧ Q → R ∧ P := by
  intro h
  constructor
  · exact hqr h.2
  · exact h.1

example (P Q R : Prop) (hqr : Q → R) : P ∧ Q → R ∧ P := by
  intro h
  obtain ⟨ hp, hq ⟩ := h
  constructor
  · exact hqr hq
  · exact hp

-- 當 constructor 有多行時，使用縮排
example (P Q R : Prop) (hqr : Q → R) : P ∧ Q → R ∧ P := by
  intro h
  obtain ⟨ hp, hq ⟩ := h
  constructor
  ·
    apply hqr
    exact hq
  · exact hp

example (P Q R : Prop) (hqr : Q → R) : P ∧ Q → R ∧ P := by
  intro h
  obtain ⟨ hp, hq ⟩ := h
  constructor
  case left =>
    apply hqr
    exact hq
  case right =>
    exact hp

-- exercise 2

example (P Q R : Prop) (hp: P) (hq : Q) (hr : R): (P ∧ Q) ∧ (R ∧ P) := by
  constructor
  · constructor
    · exact hp
    · exact hq
  · constructor
    · exact hr
    · exact hp

-- exercise 3

example (P Q : Prop) (hpq: P → Q) : P → Q ∧ P := by
  intro hp
  constructor
  · exact hpq hp
  · exact hp
