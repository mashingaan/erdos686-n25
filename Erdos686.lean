/-
Erdős problem 686, the case N = 25, small k.

Erdős asks whether every integer N ≥ 2 can be written as

    N = ∏_{i=1..k} (m+i) / ∏_{i=1..k} (n+i)

for some k ≥ 2 and m ≥ n+k.  The task `erdos_686.variants.twenty_five` fixes N = 25.

This file proves that the cases k = 2 and k = 4 have no solution for N = 25.  Both
arguments are elementary: each turns the equation into a factorisation of a small
integer, and the resulting finite case split has no admissible solution.

They are not enough to settle the task (which asks for a witness, or for a proof that
no k works), but they remove two of the possible values of k.
-/
import Mathlib

namespace Erdos686

/-! ## Two square tests used in the `k = 4` case split -/

lemma sq_ne_fifteen (Y : ℤ) (h : Y ^ 2 = 15) : False := by
  have h2 : -4 < Y := by nlinarith
  have h3 : Y < 4 := by nlinarith
  interval_cases Y <;> norm_num at h

lemma sq_ne_twelve (Y : ℤ) (h : Y ^ 2 = 12) : False := by
  have h2 : -4 < Y := by nlinarith
  have h3 : Y < 4 := by nlinarith
  interval_cases Y <;> norm_num at h

/-! ## k = 2 -/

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

The equation has no solution at all, so the task's side condition `m ≥ n + k` is not
needed. -/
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

/-! ## k = 4 -/

/-- No solution of Erdős 686 with `N = 25` and `k = 4`.

With `X = 2m+5`, `Y = 2n+5`, `U = X^2`, `V = Y^2` the equation becomes
`(U-5)^2 - 25 (V-5)^2 = -384`, i.e. `(5V-U-20)(5V+U-30) = 384`.  Both factors are
positive and even, so `a = (5V-U-20)/2` and `b = (5V+U-30)/2` satisfy `a b = 96` and
`a + b = 5V - 25`; the divisors of 96 give no admissible `V`. -/
theorem not_k4 (n m : ℕ) :
    (m + 1) * (m + 2) * (m + 3) * (m + 4)
      ≠ 25 * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) := by
  intro heq
  have hZ : ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3) * ((m : ℤ) + 4)
      = 25 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3) * ((n : ℤ) + 4)) := by
    exact_mod_cast heq
  set X : ℤ := 2 * (m : ℤ) + 5 with hX
  set Y : ℤ := 2 * (n : ℤ) + 5 with hY
  have hY5 : 5 ≤ Y := by rw [hY]; omega
  have hX5 : 5 ≤ X := by rw [hX]; omega
  have hX0 : 0 ≤ X ^ 2 := sq_nonneg X
  -- the quartic identity
  have hkey : (X ^ 2 - 5) ^ 2 - 25 * (Y ^ 2 - 5) ^ 2 = -384 := by
    rw [hX, hY]
    nlinarith
  have hfac : (5 * Y ^ 2 - X ^ 2 - 20) * (5 * Y ^ 2 + X ^ 2 - 30) = 384 := by
    nlinarith
  -- write the two factors as twice `a` and twice `b`
  obtain ⟨p, hp⟩ : ∃ p : ℤ, X = 2 * p + 1 := ⟨(m : ℤ) + 2, by rw [hX]; ring⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, Y = 2 * q + 1 := ⟨(n : ℤ) + 2, by rw [hY]; ring⟩
  obtain ⟨a, b, hA, hB⟩ : ∃ a b : ℤ,
      5 * Y ^ 2 - X ^ 2 - 20 = 2 * a ∧ 5 * Y ^ 2 + X ^ 2 - 30 = 2 * b := by
    refine ⟨10 * q ^ 2 + 10 * q - 2 * p ^ 2 - 2 * p - 8,
            10 * q ^ 2 + 10 * q + 2 * p ^ 2 + 2 * p - 12, ?_, ?_⟩
    · rw [hp, hq]; ring_nf
    · rw [hp, hq]; ring_nf
  have hBpos : 0 < 5 * Y ^ 2 + X ^ 2 - 30 := by nlinarith
  have hab : a * b = 96 := by rw [hA, hB] at hfac; nlinarith
  have hbpos : 0 < b := by nlinarith
  have hapos : 0 < a := by nlinarith
  have hale : a ≤ b := by nlinarith
  have hsum : a + b = 5 * Y ^ 2 - 25 := by nlinarith
  have haa : a * a ≤ 96 := by nlinarith
  have ha_le : a ≤ 9 := by nlinarith
  interval_cases a
  · -- a = 1 forces 5 Y^2 = 122
    omega
  · -- a = 2 forces Y^2 = 15
    have hY2 : Y ^ 2 = 15 := by omega
    exact sq_ne_fifteen Y hY2
  · -- a = 3 forces Y^2 = 12
    have hY2 : Y ^ 2 = 12 := by omega
    exact sq_ne_twelve Y hY2
  · -- a = 4 forces 5 Y^2 = 53
    omega
  · -- a = 5 does not divide 96
    omega
  · -- a = 6 forces 5 Y^2 = 47
    omega
  · -- a = 7 does not divide 96
    omega
  · -- a = 8 forces Y^2 = 9, so Y = 3, contradicting Y ≥ 5
    have hY2 : Y ^ 2 = 9 := by omega
    nlinarith
  · -- a = 9 does not divide 96
    omega

end Erdos686

-- Axiom audit: neither theorem may depend on sorryAx.`n#print axioms Erdos686.not_k2`n#print axioms Erdos686.not_k4
