def shipping (express : Bool) : Nat := if express then 9 else 4

#eval shipping true   -- 9
#eval shipping false  -- 4

def fee (items : Nat) : Nat := if items < 10 then 0 else items - 10

def size (n : Nat) : String :=
  if n < 10 then "small"
  else if n < 100 then "medium"
  else "large"

#eval fee 4     -- 0
#eval fee 25    -- 15
#eval size 42   -- "medium"

-- exercise 1
def clamp (lo n : Nat) : Nat := if n < lo then lo else n

example : clamp 5 2 = 5 := rfl
example : clamp 5 8 = 8 := rfl
example : clamp 5 5 = 5 := rfl


#guard clamp 5 2 = 5
#guard clamp 5 8 = 8
#guard clamp 5 5 = 5

-- exercise 2
def grade (score : Nat) : String :=
  if score >= 90 then "A"
  else if score >= 75 then "B"
  else "C"

example : grade 95 = "A" := by rfl
example : grade 90 = "A" := by rfl
example : grade 80 = "B" := by rfl
example : grade 75 = "B" := by rfl
example : grade 20 = "C" := by rfl

-- exercise 3
-- def distance (a b : Nat) : Nat := a - b
def distance (a b : Nat) : Nat := if a > b then a - b else b - a

example : distance 7 3 = 4 := by rfl
example : distance 3 7 = 4 := by rfl
example : distance 5 5 = 0 := by rfl
