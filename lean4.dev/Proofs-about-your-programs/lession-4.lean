def clamp (lo n : Nat) : Nat := if n < lo then lo else n

example (lo n : Nat) (h : n < lo) : clamp lo n  = lo := by
  unfold clamp  -- ⊢ (if n < lo then lo else n) = lo
  simp -- ⊢ lo ≤ n → n = lo
  omega

example (lo n : Nat) (h : n < lo) :  clamp lo n = lo := by
  unfold clamp -- ⊢ (if n < lo then lo else n) = n
  simp [h] -- ⊢ lo = n


example (lo n : Nat) (h : lo ≤ n) : clamp lo n = n := by
  unfold clamp
  simp
  omega

example (lo n : Nat) (h : lo ≤ n) : clamp lo n = n := by
  unfold clamp
  simp
  omega

example (lo n : Nat) (h : n < lo) : clamp lo n = lo := by
  unfold clamp
  split
  · rfl
  · contradiction

example (lo n : Nat) (h : n ≥ lo) : clamp lo n = n := by
  unfold clamp
  split
  · omega
  · rfl

example (lo n : Nat) (h : n ≥ lo) : clamp lo n = n := by
  unfold clamp
  simp
  omega

def shipping (express : Bool) : Nat := if express then 9 else 4

example (express : Bool) (h : express = false) : shipping express = 4 := by
  unfold shipping
  simp [h]

-- exercise 1

example (lo n : Nat) (h : n < lo) : clamp lo n = lo := by
  unfold clamp
  simp [h]

-- exercise 2

example (lo n : Nat) (h : lo ≤ n) : clamp lo n = n := by
  unfold clamp
  simp
  omega

-- exercise 3

theorem clamp_low (lo n : Nat) (h : n < lo) : clamp lo n = lo := by
  unfold clamp
  simp [h]

example (a b : Nat) (hab : b < a) : clamp a b = a := clamp_low a b hab
