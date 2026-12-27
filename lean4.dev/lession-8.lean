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
