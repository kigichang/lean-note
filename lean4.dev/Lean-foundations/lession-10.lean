#eval [5, 8, 2].length  -- 3
#eval [5, 8, 2].reverse -- [2, 8, 5]
#eval [1, 2] ++ [3]     -- [1, 2, 3]

-- `::` : read it from right to left
example : [5, 8, 2] = 5 :: 8 :: 2 :: [] := by rfl

def doubleFirst : List Nat -> List Nat
  | [] => []
  | x :: rest => (2 * x) :: rest

#eval doubleFirst [5, 8, 2] -- [10, 8, 2]
#eval doubleFirst []        -- []

#eval [5, 8, 2].head?       -- some 5
#eval ([] : List Nat).head? -- none

#eval [5, 8, 2].head! -- 5
-- #eval ([] : List Nat).head! -- panic

def describe (o : Option Nat) : String :=
  match o with
  | some _ => "a value"
  | none => "nothing"

def firstOrZero : List Nat -> Nat
  | [] => 0
  | x :: _ => x

#eval firstOrZero [7, 8]  -- 7
#eval firstOrZero []      -- 0
#eval firstOrZero [0]     -- 0

-- exercise 1

def firstItem : List Nat -> Option Nat
  | [] => none
  | x :: _ => some x

example : firstItem [] = none := by rfl
example : firstItem [4, 1] = some 4 := by rfl
example : firstItem [0] = some 0 := by rfl

-- exercise 2

def orDefault (d : Nat) (o : Option Nat) : Nat :=
  match o with
  | none => d
  | some v => v

example : orDefault 7 (some 3) = 3 := by rfl
example : orDefault 7 none = 7 := by rfl
example : orDefault 7 (some 0) = 0 := by rfl
example (a b : Nat) : orDefault b (some a) = a := by rfl
example (b : Nat) : orDefault b none = b := by rfl

-- exercise 3

#eval [1, 2, 3].length        -- [1, 2, 3]
#eval ([] : List Nat).length  -- 0
#eval [3, 1, 2].reverse       -- [2, 1, 3]
#eval [1] ++ []               -- [1]
