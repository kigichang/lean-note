inductive Coin where
  | heads
  | tails

def turnOver : Coin -> Coin
  | .heads => .tails
  | .tails => .heads

example : turnOver (turnOver .heads) = .heads := by rfl

-- exercise 1

inductive Light where
  | red
  | yellow
  | green

def next : Light -> Light
  | .red => .green
  | .green => .yellow
  | .yellow => .red

def canGo : Light -> Bool
  | .green => true
  | _ => false

example : next Light.red = Light.green := by rfl
example : next .red = .green := by rfl
example : next Light.green = Light.yellow := by rfl
example : next .green = .yellow := by rfl
example : next Light.yellow = Light.red := by rfl
example : next .yellow = .red := by rfl

example : canGo Light.green = true := by rfl
example : canGo .green = true := by rfl
example : canGo Light.red = false := by rfl
example : canGo .red = false := by rfl
example : canGo Light.yellow = false := by rfl
example : canGo .yellow = false := by rfl

-- exercise 2

def fee (n : Nat) : Nat := if n < 10 then 0 else n - 10

#eval fee 25 -- 15
#eval fee 7  -- 0
#eval fee 10 -- 0

-- exercise 3

structure Order where
  items   : Nat
  express : Bool

def price (o : Order) : Nat :=
  let sum := o.items * 3
  if o.express then sum + 5 else sum

example : price { items := 2, express := false } = 6 := by rfl
example : price { items := 2, express := true } = 11 := by rfl
example : price { items := 0, express := true } = 5 := by rfl

example (o : Order) (h : o.express = false) : price o = o.items * 3 := by simp [price, h]
example (o : Order) (h : o.express = true) : price o = o.items * 3 + 5 := by simp[price, h]

example (o : Order) : price o = o.items * 3 ∨ price o = o.items * 3 + 5 := by
  cases h : o.express with
  | true =>
    right
    simp[price, h]
  | false =>
    left
    simp [price, h]

-- exercise 4

def lastOr (d : Nat) : List Nat -> Nat
  | [] => d
  | xs => xs.getLast!

example : lastOr 0 [3, 4, 5] = 5 := by rfl
example : lastOr 9 [] = 9 := by rfl
example : lastOr 9 [0] = 0 := by rfl
