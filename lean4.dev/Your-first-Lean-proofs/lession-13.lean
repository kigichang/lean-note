example (A B C : Prop) (hab : A → B) (h : A ∧ C) : C ∧ B := by
  obtain ⟨ ha, hc ⟩ := h
  constructor
  · exact hc
  · exact hab ha


-- exercise 1

example (P Q R : Prop) (hpq : P → Q) (h : P ∧ R) : Q ∧ R := by
  obtain ⟨ hp, hr ⟩ := h
  constructor
  · exact hpq hp
  · exact hr

-- exercise 2

example (a b : Nat) (f : Nat → Nat) (h1 : a = b) (h2 : f b = b) : f a = a := by
  rw [h1, h2]

example (a b : Nat) (f : Nat → Nat) (h1 : a = b) (h2 : f b  = b) : f a = a := by
  rw [h1]
  exact h2

-- exercise 3

def pick : Bool → Nat → Nat → Nat
  | true, x, _ => x
  | false, _, y => y

example (b : Bool) (x : Nat) : pick b x x = x := by
  cases b with
  | true => rfl
  | false => rfl
