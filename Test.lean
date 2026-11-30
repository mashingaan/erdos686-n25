example (a b : Nat) (h : a ≤ b) : a ≤ b := by omega

example (m : Nat) : (2*m+3)^2 = 4*((m+1)*(m+2)) + 1 := by ring
