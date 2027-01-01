inductive Mode where
  | off
  | warm
  | bright

def advance : Mode -> Mode
  | .off => .warm
  | .warm => .bright
  | .bright => .off

def brightness : Mode -> Nat
  | .off => 0
  | .warm => 1
  | .bright => 2

example (m : Mode) : advance (advance (advance m )) = m := by
  cases m with
  | off => rfl
  | warm => rfl
  | bright => rfl

-- rfl 有明確的值，用在套用函數/計算
-- decide 有明確的值，比較大小
-- omega 像代數解題機，能用邏輯規則處理包含未知變數的加減法與不等式。

example (m : Mode) : brightness m ≤ 2 := by
  cases m with
  | off => decide
  | warm => decide
  | bright => decide

-- exercise 1

example (m : Mode) : 0 < brightness (advance m) + brightness (advance (advance m)) := by
  cases m with
  | off => decide
  | warm => decide
  | bright => decide

-- exercise 2

example (m : Mode) (h : brightness m = 2) : m = Mode.bright := by
  cases m with
  | off => contradiction
  | warm => contradiction
  | bright => rfl

-- exercise 3

def dim : Mode -> Mode
  | .bright => .warm
  | .warm => .off
  | .off => .off

theorem dim_le (m: Mode) : brightness (dim m) ≤ brightness m := by
  cases m with
  | off => decide
  | warm => decide
  | bright => decide

example (m : Mode) : brightness (dim m) ≤ brightness m := dim_le m
example : dim Mode.bright = Mode.warm := by rfl
