inductive Mode where
  | off
  | warm
  | bright

-- def isOn : Mode -> Bool
--   | .off => false
--   | .warm => true
--   | .bright => true

def isOn : Mode -> Bool
  | .off => false
  | _ => true

-- _ is Others like Rust.

-- def isOnMatch (m : Mode) : Bool :=
--   match m with
--   | .off => false
--   | .warm => true
--   | .bright => true

def isOnMatch (m :Mode) : Bool :=
  match m with
  | .off => false
  | _ => true

#eval isOn .warm  -- true

def isOnShort : Mode -> Bool
  | .off => false
  | _ => true

inductive Ticket where
  | free
  | single (price : Nat)
  | group (people price : Nat)

def cost : Ticket -> Nat
  | .free => 0
  | .single price => price
  | .group people price => people * price

#eval cost (.group 4 10) -- 40

inductive Door where
  | opened
  | closed

def toogle : Door -> Door
  | .opened => .closed
  | .closed => .opened

example : toogle .opened = .closed := by rfl

-- exercise 1

def advance : Mode -> Mode
  | .off => .warm
  | .warm => .bright
  | .bright => .off

example : advance Mode.off = Mode.warm := by rfl
example : advance .off = .warm := by rfl
example : advance Mode.warm = Mode.bright := by rfl
example : advance .warm = .bright := by rfl
example : advance Mode.bright = Mode.off := by rfl
example : advance .bright = .off := by rfl

-- exercise 2

inductive Suit where
  | hearts
  | diamonds
  | clubs
  | spades

def isRed : Suit -> Bool
  | .hearts | .diamonds => true
  | _ => false

example : isRed Suit.hearts = true := by rfl
example : isRed .hearts = true := by rfl
example : isRed Suit.diamonds = true := by rfl
example : isRed .diamonds = true := by rfl
example : isRed Suit.clubs = false := by rfl
example : isRed .clubs = false := by rfl
example : isRed Suit.spades = false := by rfl
example : isRed .spades = false := by rfl

-- exercise 3

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)

def area : Shape -> Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h

example : area (Shape.rect 2 3) = 6 := by rfl
example : area (Shape.circle 2) = 12 := by rfl
