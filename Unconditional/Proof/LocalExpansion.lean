-- Adapted from S. Krisman, RidoutPadic/Analytic/{Expansion,Bounds}.lean,
-- Apache 2.0. The exponential can now be any p-adic value in the
-- exponential chart, with no rationality assumption.
import Proof.Apply
import RidoutPadic.Analytic.Bounds

open RidoutPadic RidoutPadic.Analytic PowerSeries OAI.PiExponent
namespace AHProof
noncomputable section
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem local_entry_sum {Ξ : ℚ_[ℓ]} (hΞ : ‖Ξ‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2) {m : ℕ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ) (j s : ℕ) (β : Fin m → ℕ) (h : ℕ)
    (α : Fin m → ℕ) (𝒜 : Finset (Fin m →₀ ℕ)) (h𝒜 : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ 𝒜) :
    HasSum (fun d : ℕ => ∑ a ∈ 𝒜, colCoef ℓ a d h α * lam Ξ p q T j s β a d)
      ((ArtinHasse.pExp Ξ)^(j*h) * ((ratEntry 1 (fun i => (j : ℚ) * ((p i : ℚ) / (q i : ℚ))) (fun i => truncLog (T i))
        s β h α : ℚ) : ℚ_[ℓ])) := by
  classical
  rw [ratEntry_cast,← coeff_C_mul,← MvPolynomial.coeff_C_mul,← mul_assoc,← map_mul,
    Rat.cast_one,map_one,one_mul]
  set z := zSer Ξ j with hz
  set δ := deltaSer Ξ p q T j with hδ
  set P : MvPolynomial (Fin m) ℚ_[ℓ]⟦X⟧ :=
    RowTranslation.shift (fun _ => z) (MvPolynomial.monomial (InterpolationMatrix.exponentVector α) 1)
    with hP
  have hprod : (∏ i, (MvPolynomial.C (PowerSeries.C ((((j : ℚ) * ((p i : ℚ) / (q i : ℚ)) : ℚ) :
        ℚ_[ℓ])) + polyToSeries ℓ (truncLog (T i))) + MvPolynomial.X i) ^ (α i)) =
      RowTranslation.shift δ P := by
    rw [hP, RowTranslation.shift_add, RowTranslation.shift_monomial_one]
    apply Finset.prod_congr rfl
    intro i _
    rw [InterpolationMatrix.exponentVector_apply, add_comm (MvPolynomial.C _)]
    congr 3
    simp [hδ, hz, deltaSer]
  have hPcoeff : ∀ a, P.coeff a = ∏ i, ((α i).choose (a i) : ℚ_[ℓ]⟦X⟧) * z ^ (α i - a i) := by
    intro a
    have : P.coeff a = RowTranslation.shiftCoefficient (fun _ => z) a
        (InterpolationMatrix.exponentVector α) := rfl
    rw [this, RowTranslation.shiftCoefficient_eq]
    simp
  have hsupp : P.support ⊆ 𝒜 := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, hPcoeff] at ha
    apply h𝒜
    intro i
    by_contra hlt
    apply ha
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Nat.choose_eq_zero_of_lt (not_le.mp hlt)]
  rw [hprod, MvPolynomial.coeff_C_mul, RowTranslation.coeff_shift_over δ P _ 𝒜 hsupp,
    Finset.mul_sum, map_sum]
  have hE := ArtinHasse.ordinary_sum ((ArtinHasse.nat_mul_small (j*h) Ξ).trans hΞ)
  rw [(ArtinHasse.local_inverse hΞ).2.2, Nat.cast_mul, mul_comm (j:ℚ_[ℓ]),mul_assoc] at hE
  have hall := hasSum_sum (s := 𝒜) (fun a _ =>
    (hasSum_exp_coeff_mul hE (colDeg a α)
      (RowTranslation.shiftCoefficient δ (InterpolationMatrix.exponentVector β) a) s).mul_left
      (∏ i, ((α i).choose (a i) : ℚ_[ℓ])))
  convert hall using 1
  · funext d
    apply Finset.sum_congr rfl
    intro a _
    simp only [colCoef, lam, hδ, zSer]
    ring
  · apply Finset.sum_congr rfl
    intro a _
    rw [hPcoeff, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hc : (∏ i, ((α i).choose (a i) : ℚ_[ℓ]⟦X⟧)) =
        PowerSeries.C (∏ i, ((α i).choose (a i) : ℚ_[ℓ])) := by simp
    rw [hc, ← coeff_C_mul]
    congr 1
    simp only [colDeg, hz, zSer]
    ring


theorem local_lam_bound {Ξ : ℚ_[ℓ]} {v : ℕ} (hx : ‖Ξ‖ ≤ (ℓ:ℝ)^(-(v:ℤ))) {m : ℕ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ) {t v0 F : ℝ} {w : Fin m → ℝ}
    (ht : 0 ≤ t) (hv0 : 0 < v0) (hF : 0 < F) (hT : ∀ i, F * w i ≤ (T i : ℝ) * v0)
    (hq : ∀ i, ¬ ℓ ∣ q i)
    (hpq : ∀ i, ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(t * w i)))
    (j s : ℕ) (β : Fin m → ℕ) (a : Fin m →₀ ℕ) (d : ℕ) :
    ‖lam Ξ p q T j s β a d‖ ≤
      if ∀ i, β i ≤ a i then
        Real.exp (-(t * ∑ i, w i * ((a i : ℝ) - β i)) - (v : ℝ) * d * Real.log ℓ +
          s * logRadius ℓ v t v0 F)
      else 0 := by
  split_ifs with hβa
  · have hL := log_ell_pos (ℓ := ℓ)
    have hc : 0 < 1 / ((ℓ : ℝ) - 1) := one_div_pos.mpr ell_sub_one_pos
    have hΞ : ‖Ξ‖ ≤ Real.exp (-(v : ℝ) * Real.log ℓ) := by
      refine hx.trans (le_of_eq ?_)
      have hℓ0 : (0 : ℝ) < ℓ := by linarith [one_lt_ell (ℓ := ℓ)]
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hℓ0, ← Real.exp_neg]
      ring_nf
    set r0 := Real.exp (logRadius ℓ v t v0 F)
    have hr0 : 0 ≤ r0 := (Real.exp_pos _).le
    have hD := shiftCoefficient_bound (deltaSer Ξ p q T j) β a (Real.exp_pos _).le
      (fun i => deltaSer_bound p q T j i ht hv0 hF (hT i) (hq i) (hpq i)) hβa
    have hD' := hD.mono le_rfl (Real.exp_pos _).le (r' := r0) (Real.exp_le_exp.mpr (by
      simp only [logRadius]
      have : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      have h2 : 2 / ((ℓ : ℝ) - 1) = 1 / ((ℓ : ℝ) - 1) + 1 / ((ℓ : ℝ) - 1) := by ring
      rw [h2]; nlinarith))
    have hz := ((zSer_bound hΞ j).pow (Real.exp_pos _).le d).mono le_rfl
      (Real.exp_pos _).le (r' := r0) (Real.exp_le_exp.mpr (by
      simp only [logRadius]
      have h0 : 0 ≤ t * v0 / F := div_nonneg (mul_nonneg ht hv0.le) hF.le
      have h2 : 2 / ((ℓ : ℝ) - 1) = 1 / ((ℓ : ℝ) - 1) + 1 / ((ℓ : ℝ) - 1) := by ring
      rw [h2]; nlinarith))
    have hprod := hD'.mul hr0 hz s
    unfold lam
    refine hprod.trans (le_of_eq ?_)
    simp only [r0]
    rw [exp_pow_eq, exp_pow_eq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · unfold lam
    rw [shiftCoefficient_eq_zero _ β a hβa, zero_mul, map_zero, norm_zero]


end
end AHProof
