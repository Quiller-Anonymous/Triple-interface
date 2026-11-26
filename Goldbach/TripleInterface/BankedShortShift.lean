import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic

/-!
# Prime-packet orthogonality and a separated Type-II strip

These are finite inputs to the pooled window-energy estimate. They make no claim about
dispersion for an arbitrary input on individual arcs, or positivity at a specified center.
-/

namespace Goldbach.TripleInterface.BankedShortShift

open scoped BigOperators

/-- Normalized Fourier response of the nonzero numerators modulo a prime. -/
noncomputable def packetResponse (q t : ℕ) : ℝ :=
  if q ∣ t then 1 else -((q : ℝ) - 1)⁻¹

/-- The finite numerator average used by the bank, with the zero numerator removed. -/
theorem primitiveNumeratorAverage_eq_response (q : ℕ) [NeZero q] (hq : 2 ≤ q) (t : ℕ) :
    (∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ZMod.stdAddChar ((t : ZMod q) * a)) /
        ((q : ℂ) - 1) = (packetResponse q t : ℂ) := by
  classical
  have hsum : (∑ a : ZMod q, ZMod.stdAddChar ((t : ZMod q) * a)) =
      if q ∣ t then (q : ℂ) else 0 := by
    by_cases h : q ∣ t
    · have hz := (ZMod.natCast_eq_zero_iff t q).mpr h
      simp [hz, h, AddChar.map_zero_eq_one, ZMod.card]
    · have hz : (t : ZMod q) ≠ 0 := fun hz => h ((ZMod.natCast_eq_zero_iff t q).mp hz)
      rw [if_neg h]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  have herase := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod q)))
    (fun a => ZMod.stdAddChar ((t : ZMod q) * a)) (Finset.mem_univ (0 : ZMod q))
  simp only [mul_zero, AddChar.map_zero_eq_one] at herase
  rw [hsum] at herase
  rw [eq_sub_of_add_eq herase]
  have hq1 : (q : ℂ) - 1 ≠ 0 := by
    have h : (q : ℝ) - 1 ≠ 0 :=
      (sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))).ne'
    exact_mod_cast h
  by_cases h : q ∣ t <;> simp [packetResponse, h, hq1, div_eq_mul_inv]

/-- A short nonzero shift cannot be divisible by too many of the bank primes. -/
theorem card_prime_divisors_le_of_pow_lt
    (P : Finset ℕ) {Q t K : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ Q ≤ q) (ht : 0 < t) (hshort : t < Q ^ (K + 1)) :
    (P.filter (fun q => q ∣ t)).card ≤ K := by
  let A := P.filter (fun q => q ∣ t)
  have hsub : A ⊆ t.primeFactors := by
    intro q hq
    obtain ⟨hqP, hqd⟩ := Finset.mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(hP q hqP).1, hqd, ht.ne'⟩
  have hprodDvd : (∏ q ∈ A, q) ∣ t :=
    (Finset.prod_dvd_prod_of_subset A t.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd t)
  have hlower : Q ^ A.card ≤ ∏ q ∈ A, q := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro q hq
    exact (hP q (Finset.mem_filter.mp hq).1).2
  by_contra! hcount
  change K < A.card at hcount
  have hQ : 1 ≤ Q := by
    by_contra! h
    have : Q = 0 := by omega
    simp [this] at hshort
  exact (not_le_of_gt hshort)
    ((Nat.pow_le_pow_right hQ (by omega : K + 1 ≤ A.card)).trans
      (hlower.trans (Nat.le_of_dvd ht hprodDvd)))

/-- Pooling equally by prime denominator attenuates the nonzero shift response.
The bound is on the pooled kernel, not on the energy fraction of a single arc. -/
theorem abs_average_response_le
    (P : Finset ℕ) (hPne : P.Nonempty) {Q t K : ℕ} (hQ : 2 ≤ Q)
    (hP : ∀ q ∈ P, q.Prime ∧ Q ≤ q) (ht : 0 < t) (hshort : t < Q ^ (K + 1)) :
    |(∑ q ∈ P, packetResponse q t) / (P.card : ℝ)| ≤
      ((Q : ℝ) - 1)⁻¹ + (K : ℝ) / (P.card : ℝ) := by
  have hCard : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hPne
  have hQreal : 0 < (Q : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast (show 1 < Q by omega))
  have hcap := card_prime_divisors_le_of_pow_lt P hP ht hshort
  have hsum :
      (∑ q ∈ P, |packetResponse q t|) ≤
        (P.card : ℝ) * ((Q : ℝ) - 1)⁻¹ + (K : ℝ) := by
    calc
      (∑ q ∈ P, |packetResponse q t|) ≤
          ∑ q ∈ P, (((Q : ℝ) - 1)⁻¹ + (if q ∣ t then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hqQ : (Q : ℝ) ≤ q := by exact_mod_cast (hP q hq).2
        have hqreal : 0 < (q : ℝ) - 1 := by linarith
        by_cases h : q ∣ t
        · simp only [packetResponse, if_pos h, abs_one]
          linarith [inv_nonneg.mpr hQreal.le]
        · simpa [packetResponse, h, abs_of_pos (inv_pos.mpr hqreal)] using
            (inv_anti₀ hQreal (sub_le_sub_right hqQ 1))
      _ = (P.card : ℝ) * ((Q : ℝ) - 1)⁻¹ +
          ((P.filter (fun q => q ∣ t)).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
        simp
      _ ≤ _ := add_le_add_left (by exact_mod_cast hcap) _
  rw [abs_div, abs_of_pos hCard, div_le_iff₀ hCard]
  calc
    |∑ q ∈ P, packetResponse q t| ≤ ∑ q ∈ P, |packetResponse q t| := Finset.abs_sum_le_sum_abs ..
    _ ≤ (P.card : ℝ) * ((Q : ℝ) - 1)⁻¹ + (K : ℝ) := hsum
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hCard.ne']; ring

/-- Apply the numerator-averaging bound directly to the short-shift ledger.
The supplied summands are the actual kernel-weighted shift correlations, not probe energies. -/
theorem pooled_short_shift_le
    (P T : Finset ℕ) (g : ℕ → ℝ) (hPne : P.Nonempty) {Q K : ℕ} (hQ : 2 ≤ Q)
    (hP : ∀ q ∈ P, q.Prime ∧ Q ≤ q)
    (hT : ∀ t ∈ T, 0 < t ∧ t < Q ^ (K + 1)) :
    |∑ t ∈ T, ((∑ q ∈ P, packetResponse q t) / (P.card : ℝ)) * g t| ≤
      (((Q : ℝ) - 1)⁻¹ + (K : ℝ) / (P.card : ℝ)) * ∑ t ∈ T, |g t| := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_average_response_le P hPne hQ hP (hT t ht).1 (hT t ht).2) (abs_nonneg _)

/-- An exact product gap on the near-diagonal annulus, after ordering each
factor pair and coalescing equal products. -/
theorem product_gap_in_annulus
    {D U L d₁ n₁ d₂ n₂ : ℤ}
    (hU : 0 ≤ U) (hscale : L ^ 2 + 4 * (U + 1) ≤ 4 * D + 1)
    (hd₁ : D ≤ d₁) (hd₂ : D ≤ d₂)
    (hv₁ : U ≤ n₁ - d₁) (hw₁ : n₁ - d₁ ≤ L)
    (hv₂ : U ≤ n₂ - d₂) (hw₂ : n₂ - d₂ ≤ L)
    (hne : d₁ * n₁ ≠ d₂ * n₂) :
    U + 1 ≤ |d₂ * n₂ - d₁ * n₁| := by
  let s₁ := d₁ + n₁
  let s₂ := d₂ + n₂
  let v₁ := n₁ - d₁
  let v₂ := n₂ - d₂
  have h₁ : 4 * (d₁ * n₁) = s₁ ^ 2 - v₁ ^ 2 := by dsimp [s₁, v₁]; ring
  have h₂ : 4 * (d₂ * n₂) = s₂ ^ 2 - v₂ ^ 2 := by dsimp [s₂, v₂]; ring
  have hvs₁ : v₁ ^ 2 ≤ L ^ 2 := by
    have h : 0 ≤ (L - v₁) * (L + v₁) := mul_nonneg (by dsimp [v₁]; omega)
      (by dsimp [v₁]; omega)
    nlinarith
  have hvs₂ : v₂ ^ 2 ≤ L ^ 2 := by
    have h : 0 ≤ (L - v₂) * (L + v₂) := mul_nonneg (by dsimp [v₂]; omega)
      (by dsimp [v₂]; omega)
    nlinarith
  have hD : 0 ≤ 4 * D + 1 := by nlinarith [sq_nonneg L]
  have h_shell : ∀ s t : ℤ, 2 * D ≤ s → s < t → 4 * D + 1 ≤ t ^ 2 - s ^ 2 := by
    intro s t hs hst
    calc
      4 * D + 1 = 1 * (4 * D + 1) := by ring
      _ ≤ (t - s) * (t + s) := mul_le_mul (by omega) (by omega) hD (by omega)
      _ = t ^ 2 - s ^ 2 := by ring
  have h_inner : ∀ v w : ℤ, U ≤ v → v + 2 ≤ w →
      4 * (U + 1) ≤ w ^ 2 - v ^ 2 := by
    intro v w hv hw
    calc
      4 * (U + 1) = 2 * (2 * U + 2) := by ring
      _ ≤ (w - v) * (w + v) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
      _ = w ^ 2 - v ^ 2 := by ring
  rcases lt_trichotomy s₁ s₂ with hs | hs | hs
  · have h := h_shell s₁ s₂ (by dsimp [s₁]; omega) hs
    exact le_abs.mpr (Or.inl (by nlinarith [sq_nonneg v₁]))
  · have hvne : v₁ ≠ v₂ := by
      intro he
      apply hne
      rw [hs, he] at h₁
      linarith
    rcases lt_or_gt_of_ne hvne with hv | hv
    · have hv' : v₁ + 2 ≤ v₂ := by dsimp [s₁, s₂, v₁, v₂] at *; omega
      have h := h_inner v₁ v₂ hv₁ hv'
      rw [hs] at h₁
      exact le_abs.mpr (Or.inr (by nlinarith))
    · have hv' : v₂ + 2 ≤ v₁ := by dsimp [s₁, s₂, v₁, v₂] at *; omega
      have h := h_inner v₂ v₁ hv₂ hv'
      rw [hs] at h₁
      exact le_abs.mpr (Or.inl (by nlinarith))
  · have h := h_shell s₂ s₁ (by dsimp [s₂]; omega) hs
    exact le_abs.mpr (Or.inr (by nlinarith [sq_nonneg v₂]))

/-- Allow both orientations in the strip: the gap concerns products, not ordered pairs. -/
theorem product_gap_in_unordered_annulus
    {D U L d₁ n₁ d₂ n₂ : ℤ}
    (hU : 0 ≤ U) (hscale : L ^ 2 + 4 * (U + 1) ≤ 4 * D + 1)
    (hd₁ : D ≤ d₁) (hn₁ : D ≤ n₁) (hd₂ : D ≤ d₂) (hn₂ : D ≤ n₂)
    (hv₁ : U ≤ |n₁ - d₁|) (hw₁ : |n₁ - d₁| ≤ L)
    (hv₂ : U ≤ |n₂ - d₂|) (hw₂ : |n₂ - d₂| ≤ L)
    (hne : d₁ * n₁ ≠ d₂ * n₂) :
    U + 1 ≤ |d₂ * n₂ - d₁ * n₁| := by
  have hsort (d n : ℤ) (hd : D ≤ d) (hn : D ≤ n)
      (hv : U ≤ |n - d|) (hw : |n - d| ≤ L) :
      ∃ a b, a * b = d * n ∧ D ≤ a ∧ U ≤ b - a ∧ b - a ≤ L := by
    by_cases h : d ≤ n
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hv hw
      exact ⟨d, n, rfl, hd, hv, hw⟩
    · have hflip : |n - d| = d - n := by
        rw [abs_of_nonpos (by omega)]
        omega
      rw [hflip] at hv hw
      exact ⟨n, d, mul_comm n d, hn, hv, hw⟩
  obtain ⟨a₁, b₁, he₁, ha₁, hv₁', hw₁'⟩ := hsort d₁ n₁ hd₁ hn₁ hv₁ hw₁
  obtain ⟨a₂, b₂, he₂, ha₂, hv₂', hw₂'⟩ := hsort d₂ n₂ hd₂ hn₂ hv₂ hw₂
  rw [← he₁, ← he₂] at hne ⊢
  exact product_gap_in_annulus hU hscale ha₁ ha₂ hv₁' hw₁' hv₂' hw₂' hne

end Goldbach.TripleInterface.BankedShortShift
