#eval (2 : Nat) - 5   --  0
#eval (2 : Int) - 5   -- -3
#eval 7 / 2           --  3
#eval 17 / 5          --  3
#eval 17 % 5          --  2
#eval 2 - 5 + 5       --  5

def gap (a b : Nat) : Nat := a - b

example : gap 2 5 = 0 := by
  rfl

example : (2 : Int) - 5 = -3 := by
  rfl

-- exercise 1

-- def x : Nat := 0
-- def y : Nat := 0

def x : Nat := 2
def y : Nat := 5

example : x - y + y != x := by decide

-- exercise 2
-- def change (before after : Nat) : Nat := after - before
def change (before after : Int) : Int := after - before

example : change 20 15 = -5 := by decide
example : change 15 20 = 5 := by decide

-- exercise 3
#eval 7 / 2 -- 3
#eval 7 % 2 -- 1
#eval (7 : Int) - 10  -- -3
#eval 7 - 10          --  0
