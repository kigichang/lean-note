-- You have learned all the tools of this course. Now you choose the right one yourself. Look at the goal and ask what is in the way:

-- Is there the name of a function? Open it with `unfold`.
-- Is there something that can be simplified? Use `simp`.
-- Is only arithmetic left? Use `omega`.
-- Is there an unknown value of an inductive type? Split it with `cases`.
-- Does a hypothesis say something impossible? Use `contradiction`.


inductive Light where
  | red
  | yellow
  | green

def next : Light → Light
  | .red => .green
  | .green => .yellow
  | .yellow => .red

def canGo : Light → Bool
  | .green => true
  | _ => false

example (l : Light) (h : l = Light.red) : canGo (next l) = true := by
  rw [h]
  rfl

example (l : Light) (h : l = Light.red) : canGo (next l) = true := by
  unfold canGo next
  cases l with
  | red => decide
  | _ => contradiction

-- exercise 1

example (l : Light) : next (next (next l)) = l := by
  unfold next
  cases l with
  | red => rfl
  | yellow => rfl
  | green => rfl

-- exercise 2

example (l : Light) (h : canGo l = true) : l = Light.green := by
  cases l with
  | green => rfl
  | red => simp [canGo] at h -- 只要有任何假設被化簡成 False，simp 會自動以矛盾關閉目前目標，因此不需要再補 contradiction。
  | yellow => simp [canGo] at h

example (l : Light) (h : canGo l = true) : l = Light.green := by
  cases l <;> simp_all [canGo]

example : (l : Light) → canGo l = true → l = Light.green
  | .green, _ => rfl

example : (l : Light) → canGo l = true ↔ l = Light.green := by
  intro l
  constructor
  · intro h
    cases l <;> simp_all [canGo]
  · intro h
    rw [h]
    rfl

-- exercise 3

def fee (n : Nat) : Nat := if n < 10 then 0 else n - 10

example (n : Nat) (h : n < 10 ) : fee n = 0 := by
  unfold fee
  simp [h]

-- exercise 4

example (n : Nat) (h : 10 ≤ n) : fee n = n - 10 := by
  unfold fee
  split
  · omega
  · rfl

example (n : Nat) (h : 10 ≤ n) : fee n = n - 10 := by
  have h1 : ¬ n < 10 := by omega
  simp [fee, h1]
