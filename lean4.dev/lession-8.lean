def area (w h : Nat) : Nat := w * h

#eval area 3 4 -- 12

-- def label (n : Nat) : String := n  -- Type mismatch

def label (n : Nat) : String := toString n

def isTen (n : Nat) : Bool := n == 10

#eval isTen 10  -- true
#eval isTen 7   -- false

example : isTen 10 = true := by rfl
example : isTen 7 = false := by rfl

#guard (isTen 10) = (true)
#guard (isTen 7) = (false)

-- def average (a b : Nat) : Nat := a + b / 2
def average (a b : Nat) : Nat := (a + b) / 2

example : average 4 6 = 5 := by rfl
example : average 3 4 = 3 := by rfl
example : average 0 0 = 0 := by rfl
