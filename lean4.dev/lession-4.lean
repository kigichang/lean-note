def greet (name : String) : String := "Hello, " ++ name

#check greet        -- greet (name : String) : String
#check greet "Ada"  -- greet "Ada" : String

#eval greet "Ada"   -- "Hello, Ada"

#check 42 -- Nat
#check "Lean" -- String
#check true -- Bool
#check Nat -- Type
#check 2 + 2 = 4 -- Prop

def double (n : Nat) : Nat := n + n

#check double -- func
#check double 3 -- Nat
