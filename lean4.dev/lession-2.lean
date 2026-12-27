#eval 3 * 4   -- 12

#check 3 * 4  -- 3 * 4 : Nat

#check (3 : Int)  -- 3 : Int

#eval 3 * 4 -- 12
#check 3 * 4  -- 3 * 4 : Nat
#eval "Hello " ++ "Lean"  -- "Hello Lean"
#check "Lean" -- "Lean" : String


-- exercise 1
#eval (3 + 4) * 2   -- 14
#check (3 + 4) * 2  -- (3 + 4) * 2 : Nat


-- exercise 2
#check 3 < 5  -- Prop
#eval 3 < 5   -- true

-- exercise 3
#eval 10 - 12           --  0
#eval (10 : Int) - 12   -- -2

-- Claim is a Prop.
