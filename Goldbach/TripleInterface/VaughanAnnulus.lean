import Goldbach.TripleInterface.BankedShortShift
import Goldbach.Cert.MajorArcModules.RouteABalancedVaughanFixedCenter

/-!
# Separated products in the actual Vaughan coefficient

Extract the near-diagonal part of the free-zeta-factor-one sector. The complement in this file
is defined by a mask on the original divisor expression; in particular it keeps all other values
of the free zeta factor. The support gap is a property of the resulting coefficient, not an
assumption on the Mobius or von Mangoldt weights.
-/

namespace Goldbach.TripleInterface.VaughanAnnulus

open scoped BigOperators
open BankedShortShift
open Goldbach.Cert.MajorArcModules.RouteABalancedVaughanFixedCenter

noncomputable section

/-- Both orientations of the near-diagonal sector. -/
abbrev InAnnulus (D U L : ℕ) (p : ℕ × ℕ) : Prop :=
  (D ≤ p.1 ∧ p.1 < 2 * D) ∧ (D ≤ p.2 ∧ p.2 < 2 * D) ∧
    (U : ℤ) ≤ |(p.2 : ℤ) - p.1| ∧ |(p.2 : ℤ) - p.1| ≤ (L : ℤ)

private def muAbove (u d : ℕ) : ℝ :=
  if u < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0

private def lambdaAbove (v m : ℕ) : ℝ :=
  if v < m then ArithmeticFunction.vonMangoldt m else 0

/-- The product coefficient with both signed orientations already coalesced. -/
def coefficient (u v D U L n : ℕ) : ℝ :=
  ∑ p ∈ Nat.divisorsAntidiagonal n,
    if InAnnulus D U L p then muAbove u p.1 * lambdaAbove v p.2 else 0

/-- Every divisor term except those assigned to `coefficient`. -/
def complement (u v D U L n : ℕ) : ℝ :=
  ∑ p ∈ Nat.divisorsAntidiagonal n,
    (∑ d ∈ Nat.divisors p.1,
      if d = p.1 ∧ InAnnulus D U L p then 0 else muAbove u d) * lambdaAbove v p.2

/-- Exact extraction from the existing signed Type-II expression. -/
theorem vaughanTypeII_eq_coefficient_add_complement (u v D U L n : ℕ) :
    vaughanTypeIIArithmetic u v n = coefficient u v D U L n + complement u v D U L n := by
  rw [coefficient, complement, vaughanTypeIIArithmetic_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  change (∑ d ∈ p.1.divisors, muAbove u d) * lambdaAbove v p.2 =
    (if InAnnulus D U L p then muAbove u p.1 * lambdaAbove v p.2 else 0) +
    (∑ d ∈ p.1.divisors, if d = p.1 ∧ InAnnulus D U L p then 0 else muAbove u d) *
      lambdaAbove v p.2
  by_cases hstrip : InAnnulus D U L p
  · have hp1 : p.1 ≠ 0 := by
      intro hz
      have hn := (Nat.mem_divisorsAntidiagonal.mp hp).2
      exact hn (by simpa [hz] using (Nat.mem_divisorsAntidiagonal.mp hp).1.symm)
    have hmem := Nat.mem_divisors_self p.1 hp1
    rw [if_pos hstrip, ← add_mul]
    simp only [and_iff_left hstrip]
    congr 1
    calc
      (∑ d ∈ p.1.divisors, muAbove u d) =
          ∑ d ∈ p.1.divisors,
            ((if d = p.1 then muAbove u d else 0) + (if d = p.1 then 0 else muAbove u d)) := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d = p.1 <;> simp [hd]
      _ = _ := by simp [Finset.sum_add_distrib, hmem]
  · simp [hstrip]

private theorem exists_pair_of_coefficient_ne_zero {u v D U L n : ℕ}
    (h : coefficient u v D U L n ≠ 0) :
    ∃ p : ℕ × ℕ, p.1 * p.2 = n ∧ InAnnulus D U L p := by
  unfold coefficient at h
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨p, (Nat.mem_divisorsAntidiagonal.mp hp).1, ?_⟩
  by_contra hstrip
  exact hpne (if_neg hstrip)

/-- The frequency support of the extracted arithmetic sequence is separated. -/
theorem gap_of_coefficient_ne_zero {u v D U L j k : ℕ}
    (hscale : (L : ℤ) ^ 2 + 4 * ((U : ℤ) + 1) ≤ 4 * (D : ℤ) + 1)
    (hj : coefficient u v D U L j ≠ 0) (hk : coefficient u v D U L k ≠ 0) (hne : j ≠ k) :
    (U : ℤ) + 1 ≤ |(k : ℤ) - j| := by
  obtain ⟨p, hp, hpd, hpm, hp₁, hp₂⟩ := exists_pair_of_coefficient_ne_zero hj
  obtain ⟨q, hq, hqd, hqm, hq₁, hq₂⟩ := exists_pair_of_coefficient_ne_zero hk
  have hpZ : (p.1 : ℤ) * p.2 = j := by exact_mod_cast hp
  have hqZ : (q.1 : ℤ) * q.2 = k := by exact_mod_cast hq
  rw [← hpZ, ← hqZ]
  apply product_gap_in_unordered_annulus (Int.natCast_nonneg U) hscale
    (by exact_mod_cast hpd.1) (by exact_mod_cast hpm.1)
    (by exact_mod_cast hqd.1) (by exact_mod_cast hqm.1) hp₁ hp₂ hq₁ hq₂
  rw [hpZ, hqZ]
  exact_mod_cast hne

/-- A nonzero short shift below the gap contributes no arithmetic term. -/
theorem short_shift_term_eq_zero {u v D U L j k : ℕ}
    (hscale : (L : ℤ) ^ 2 + 4 * ((U : ℤ) + 1) ≤ 4 * (D : ℤ) + 1)
    (hne : j ≠ k) (hshort : |(k : ℤ) - j| < (U : ℤ) + 1) :
    coefficient u v D U L j * coefficient u v D U L k = 0 := by
  rw [mul_eq_zero]
  by_contra! h
  exact (not_le_of_gt hshort) (gap_of_coefficient_ne_zero hscale h.1 h.2 hne)

end

end Goldbach.TripleInterface.VaughanAnnulus
