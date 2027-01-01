structure Account where
  balance : Nat

def credit (a : Account) (amount : Nat) : Account :=
  { a with balance := a.balance + amount }

theorem credit_known (a : Account) (h : a.balance = 10) : (credit a  2).balance = 12 := by
  unfold credit
  rw [h]

#eval (credit { balance := 4} 3).balance

-- exercise 1

structure Score where
  points : Nat

def award (s : Score) (bouns : Nat) : Score :=
  { s with points := s.points + bouns }

-- theorem award_from_five (s : Score) (h : s.points = 5) : (award s 3).points = 8 := by
--   unfold award
--   rw [h]

theorem award_from_five (s : Score) (h : s.points = 5) : (award s 3).points = 8 := by
  unfold award -- ⊢ { points := s.points + 3 }.points = 8
  simp -- s.points = 5
  exact h

-- simp : 可以用來化簡有 structure 的算式

example (s : Score) (h : s.points = 5) : (award s 3).points = 8 := award_from_five s h

-- exercise 2

def penalty (s : Score) (p : Nat) : Score :=
  { s with points := s.points - p }

theorem penalty_after_award (s : Score) (b : Nat) :
    (penalty (award s b) b).points = s.points := by
  unfold penalty award
  simp

example (s : Score) : (penalty (award s 4) 4).points = s.points := penalty_after_award s 4
