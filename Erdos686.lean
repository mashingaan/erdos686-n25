/-
Erdős problem 686, the case N = 25, small k.

Erdős asks whether every integer N ≥ 2 can be written as

    N = ∏_{i=1..k} (m+i) / ∏_{i=1..k} (n+i)

for some k ≥ 2 and m ≥ n+k.  The task `erdos_686.variants.twenty_five` fixes N = 25.

This file proves that the case k = 2 has no solution for N = 25.  The argument is
elementary: with `u = 2m+3` and `v = 2n+3` the equation becomes `u^2 + 24 = 25 v^2`,
i.e. `(5v-u)(5v+u) = 24`, and the two factors are positive even integers whose
difference is `2u`; the finite case split has no solution with `n ≥ 0`.
-/
import Mathlib

namespace Erdos686

/-- The `k = 2` equation, in the form used below. -/
theorem k2_iff (n m : ℕ) :
    (m + 1) * (m + 2) = 25 * ((n + 1) * (n + 2)) ↔
      (2 * (m : ℤ) + 3) ^ 2 + 24 = 25 * (2 * (n : ℤ) + 3) ^ 2 := by
  constructor
  · intro h
    have hZ : ((m : ℤ) + 1) * ((m : ℤ) + 2)
        = 25 * (((n : ℤ) + 1) * ((n : ℤ) + 2)) := by exact_mod_cast h
    nlinarith
  · intro h
    have hZ : ((m : ℤ) + 1) * ((m : ℤ) + 2)
        = 25 * (((n : ℤ) + 1) * ((n : ℤ) + 2)) := by nlinarith
    exact_mod_cast hZ

/-- No solution of Erdős 686 with `N = 25` and `k = 2`.

Note `n + 2 ≤ m` is the task's `m ≥ n + k` with `k = 2`; the bound is not actually
used, because the `k = 2` equation has no solution at all. -/
theorem not_k2 (n m : ℕ) :
    (m + 1) * (m + 2) ≠ 25 * ((n + 1) * (n + 2)) := by
  intro heq
  have hkey : (2 * (m : ℤ) + 3) ^ 2 + 24 = 25 * (2 * (n : ℤ) + 3) ^ 2 :=
    (k2_iff n m).mp heq
  set u : ℤ := 2 * (m : ℤ) + 3 with hu
  set v : ℤ := 2 * (n : ℤ) + 3 with hv
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hkey' : u ^ 2 + 24 = 25 * v ^ 2 := by rw [hu, hv]; exact hkey
  -- factor the difference of squares
  have hfac : (5 * v - u) * (5 * v + u) = 24 := by nlinarith
  have hp_even : (5 * v - u) % 2 = 0 := by rw [hu, hv]; omega
  have hp_pos : 0 < 5 * v - u := by nlinarith
  have hq_ge : 5 * v - u ≤ 5 * v + u := by rw [hu]; omega
  have hpp : (5 * v - u) * (5 * v - u) ≤ 24 := by nlinarith
  have hp_le : 5 * v - u ≤ 4 := by nlinarith
  have hp : 5 * v - u = 2 ∨ 5 * v - u = 4 := by omega
  have hsum : (5 * v - u) + (5 * v + u) = 10 * v := by ring
  rcases hp with h | h <;> nlinarith

end Erdos686
