def fizzBuzz (n : Nat) : String :=
  if n % 15 == 0 then "FizzBuzz"
  else if n % 5 == 0 then "Buzz"
  else if n % 3 == 0 then "Fizz"
  else toString n

#guard (fizzBuzz 3) = ("Fizz")
#guard (fizzBuzz 10) = ("Buzz")
#guard (fizzBuzz 30) = ("FizzBuzz")
#guard (fizzBuzz 7) = ("7")
