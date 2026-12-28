structure Point where
  x : Nat
  y : Nat


-- implicit make function for Point structure
#check Point.mk -- func -- Point.mk (x y : Nat) : Point

def home : Point := { x := 2, y := 5 }

#eval home.x -- 2
#eval home.y -- 5

def moved : Point := { home with x := 3 }

#eval moved.x -- 3
#eval moved.y -- 5

structure Size where
  width : Nat
  height : Nat

def growWidth (s : Size) : Size :=
  { s with width := s.width + 1 }

#eval (growWidth { width := 3, height := 8 }).width -- 4
#eval (growWidth { width := 3, height := 8 }).height -- 8

-- exercise 1

def shiftX (p :Point) (amount : Nat) : Point := { p with x := p.x + amount }

example : Point.x { x := 2, y := 5 } = 2 := by rfl
example : shiftX { x := 2, y := 5 } 3 = { x := 5, y := 5 } := by rfl
example (p : Point) : (shiftX p 0).y = p.y := by rfl

-- exercise 2

def moveRight (p : Point) : Point := { p with x := p.x + 1 }

example : moveRight { x := 1, y := 7 } = { x := 2, y := 7 } := by rfl
example (p : Point) : (moveRight p).y = p.y := by rfl

-- exercise 3

structure Rect where
  width : Nat
  height : Nat

def area (r : Rect) : Nat := r.width * r.height
def square (side : Nat) : Rect := { width := side, height := side }

example : area { width := 3, height := 4 } = 12 := by rfl
example : area (square 5) = 25 := by rfl
example : (square 2).height = 2 := by rfl
example (side : Nat) : (square side).width = side := by rfl
example (side : Nat) : (square side).height = side := by rfl
