-- Adapted from telaviv/padic-log-irrationality-exponent,
-- RidoutPadic/Mprime/Core.lean (Apache 2.0). Modified for the
-- weighted Archimedean bound when all denominators are one.
import Proof.Bound
import RidoutPadic.Mprime.Core

open OAI.PiExponent RidoutPadic RidoutPadic.Mprime
namespace AHProof
noncomputable section

theorem finish {V1 V2 x θ a s E1 E2 ρ1 ρ2 col : ℝ}
    (h0 : 0 ≤ V1 + V2) (hV1 : V1 ≤ ρ1 + E1 + 1 - a)
    (hV2 : V2 ≤ E2 + max (-col + ρ2) (-((s-1) * (a - x))))
    (ha : 0 ≤ a) (hxθ : x ≤ θ) (hs : 1 ≤ s) (hρ2 : 0 ≤ ρ2)
    (hgap : E1 + E2 + ρ1 + ρ2 < s * (a - θ) - (1 - θ))
    (hcol : 1 + E1 + E2 + ρ1 + ρ2 < col) : False := by
  rcases le_total (-col + ρ2) (-((s-1) * (a - x))) with h | h
  · rw [max_eq_right h] at hV2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxθ)]
  · rw [max_eq_left h] at hV2
    linarith

theorem contradiction_integer (analytic : RidoutPadic.PadicAnalyticStatement)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (v : ℕ) (hLog : LogData ℓ R Ξ v)
    {m K : ℕ} (hK : 0 < K) (w0 v0 θ F A η s H wstar Rbar : ℝ)
    (Hq : Fin m → ℕ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (hw0 : 0 < w0) (hv0 : 0 < v0) (hθ : 0 < θ) (hF : 0 < F) (hH : 0 < H) (hA : 0 < A)
    (hη : 0 < η) (hη1 : η < 1) (hs : 1 ≤ s)
    (hHq : ∀ i, 2 ≤ Hq i) (hp : ∀ i, |(p i : ℝ)| ≤ Hq i) (hone : q = fun _ => 1)
    (hq : ∀ i, 0 < q i) (hndvd : ∀ i, ¬ ℓ ∣ q i)
    (happ : ∀ i, ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ ≤
      Real.exp (-((s-1) * MatrixArithmetic.logWeights Hq i)))
    (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ MatrixArithmetic.logWeights Hq i)
    (hnum : |(R.num : ℝ)| ≤ Rbar) (hden : (R.den : ℝ) ≤ Rbar)
    (selection : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H →
      InterpolationMatrix.Column w0 (MatrixArithmetic.logWeights Hq) H)
    (hdet : (ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq F v0) R p q selection).det ≠ 0)
    (hcheap : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (MatrixArithmetic.logWeights Hq)
      (A*H)).card : ℕ):ℝ) ≤ η * Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H))
    (hgap : (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i +
        realCost K w0 wstar Rbar (MatrixArithmetic.logWeights Hq)
          (MatrixArithmetic.truncationOrders Hq F v0)) +
      (s / F + kappaL ℓ v / v0) +
      Real.log (Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H) : ℝ) / H +
      Real.log (labelCount K (MatrixArithmetic.logWeights Hq) w0 H) / H +
      padicCollisionConstant ℓ v / H < s * (A * (1 - η) - θ) - (1 - θ))
    (hcol : 1 + (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i +
        realCost K w0 wstar Rbar (MatrixArithmetic.logWeights Hq)
          (MatrixArithmetic.truncationOrders Hq F v0)) +
      (s / F + kappaL ℓ v / v0) +
      Real.log (Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H) : ℝ) / H +
      Real.log (labelCount K (MatrixArithmetic.logWeights Hq) w0 H) / H +
      padicCollisionConstant ℓ v / H <
        padicCollisionConstant ℓ v * η ^ 2 *
          (Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H) : ℝ) /
          (H * ((realWeightedSimplex (MatrixArithmetic.logWeights Hq) (A * H)).card : ℝ))) :
    False := by
  classical
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights Hq i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hHq i)
  have hTw : ∀ i, F * MatrixArithmetic.logWeights Hq i ≤
      (MatrixArithmetic.truncationOrders Hq F v0 i : ℝ) * v0 := by
    intro i
    have h := Nat.le_ceil (F * MatrixArithmetic.logWeights Hq i / v0)
    rw [div_le_iff₀ hv0] at h
    exact h
  -- the `ℓ`-adic analytic bound
  have han := analytic ℓ (F := F) (A := A) (η := η) (t := s-1) (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R Ξ p q selection hw0 hv0 hθ hF hH hA hη hη1
    (by linarith) hw hTw hLog hndvd happ hdet
  -- the cleared integer determinant
  set Cm := clearedMinor K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection with hCm
  set X := (ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection).det with hX
  choose Z hZ using clearedMinor_entry_int K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection hw0 hw hq
  have hmat : Cm = (Matrix.of Z).map (Int.castRingHom ℚ) := by
    ext ρ σ
    simp [hCm, hZ]
  set N := (Matrix.of Z).det with hN
  have hNdet : Cm.det = (N : ℚ) := by
    rw [hmat]
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  have hCdet := clearedMinor_det K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection
  have hDpos : (0 : ℚ) < clearingDenominator (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq F v0) H := by
    unfold clearingDenominator
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)) _
  have hCm0 : Cm.det ≠ 0 := by
    rw [hCm, hCdet]
    have hc : ∀ σ : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H,
        0 < ratColumnScale K R q ((selection σ).1 0) (fun i => (selection σ).1 i.succ) := by
      intro σ
      unfold ratColumnScale
      have h0 : (0 : ℚ) < R.den := by exact_mod_cast R.den_pos
      have hqi : ∀ i, (0 : ℚ) < q i := fun i => by exact_mod_cast hq i
      exact mul_pos (pow_pos h0 _) (Finset.prod_pos fun i _ => pow_pos (hqi i) _)
    have hr : ∀ ρ : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H,
        0 < ratRowScale q (fun i => ρ.2.1 i.succ) := by
      intro ρ
      unfold ratRowScale
      have hqi : ∀ i, (0 : ℚ) < q i := fun i => by exact_mod_cast hq i
      exact Finset.prod_pos fun i _ => pow_pos (hqi i) _
    have h1 := Finset.prod_pos fun σ (_ : σ ∈ Finset.univ) => hc σ
    have h2 := Finset.prod_pos fun ρ (_ : ρ ∈ Finset.univ) => hr ρ
    have h3 := pow_pos hDpos (Fintype.card (InterpolationMatrix.Row K v0 θ
      (MatrixArithmetic.logWeights Hq) H))
    exact mul_ne_zero (div_ne_zero (mul_ne_zero h3.ne' h1.ne') h2.ne') hdet
  have hN0 : N ≠ 0 := by
    intro h
    apply hCm0
    rw [hNdet, h, Int.cast_zero]
  -- product formula and the place `ℓ`
  have hprod := one_le_abs_mul_padicNorm ℓ N hN0
  have hpad := padicNorm_cleared_le ℓ K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection hndvd
  rw [← hCm, ← hX, hNdet] at hpad
  have hpadR : ((padicNorm ℓ (N : ℚ) : ℚ) : ℝ) ≤ ‖((X : ℚ) : ℚ_[ℓ])‖ := by
    rw [Padic.eq_padicNorm]
    exact_mod_cast hpad
  have hNabs : 0 < |(N : ℝ)| := abs_pos.mpr (by exact_mod_cast hN0)
  have hpn : (0 : ℝ) < ((padicNorm ℓ (N : ℚ) : ℚ) : ℝ) := by
    have : padicNorm ℓ (N : ℚ) ≠ 0 := padicNorm.nonzero (by exact_mod_cast hN0)
    have h0 := padicNorm.nonneg (p := ℓ) (N : ℚ)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm this)
  have hsum0 : 0 ≤ Real.log |(N : ℝ)| + Real.log ‖((X : ℚ) : ℚ_[ℓ])‖ := by
    have h1 : 0 ≤ Real.log (|(N : ℝ)| * ((padicNorm ℓ (N : ℚ) : ℚ) : ℝ)) := Real.log_nonneg hprod
    rw [Real.log_mul hNabs.ne' hpn.ne'] at h1
    have h2 := Real.log_le_log hpn hpadR
    linarith
  -- the place `∞`
  have hH1 : ∀ i, 1 ≤ Hq i := fun i => le_trans (by norm_num) (hHq i)
  have hlogw : ∀ i, Real.log (Hq i) ≤ MatrixArithmetic.logWeights Hq i := fun i => Nat.le_ceil _
  subst q
  have hinf := real_det K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p selection Hq wstar Rbar hw0 hw hp hH1
    hlogw hws0 hws hnum hden hCm0 hK hH A η hA hcheap
  rw [← hCm, hNdet, Rat.cast_intCast] at hinf
  set M := Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H) with hM
  have hMpos : 0 < M := MatrixArithmetic.actual_row_card_pos hK hv0 hθ hH hw
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  -- `log M! ≤ M log M`
  have hfact : Real.log (M.factorial : ℝ) ≤ M * Real.log M := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos M)
    exact_mod_cast Nat.factorial_le_pow M
  -- `log D_H`
  have hDcast : (clearingDenominator (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq F v0) H : ℝ) =
      MatrixArithmetic.denominator Hq (MatrixArithmetic.truncationOrders Hq F v0) H := by
    unfold clearingDenominator MatrixArithmetic.denominator
    push_cast
    rfl
  have hlogD := MatrixArithmetic.log_denominator_le (q := Hq) F v0 H hF.le hv0 hH hw
  rw [← hDcast] at hlogD
  -- the mean row weight
  set wbar := rowWeightMean K v0 θ (MatrixArithmetic.logWeights Hq) H with hwbar
  have hwbar_eq : wbar = MatrixArithmetic.meanRowWeight K v0 θ Hq H := rfl
  have hxθ : wbar ≤ θ := by
    rw [hwbar_eq]; exact MatrixArithmetic.meanRowWeight_le_theta Hq hHq hK hv0 hθ hH
  -- normalised quantities
  set E1 := Arithmetic.lcmConstant * F * m / v0 +
    Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i +
    realCost K w0 wstar Rbar (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq F v0) with hE1
  have hMH : (0 : ℝ) < M * H := mul_pos hMr hH
  have hV1 : Real.log |(N : ℝ)| / (M * H) ≤ Real.log M / H + Real.log (labelCount K (MatrixArithmetic.logWeights Hq) w0 H) / H + E1 + 1 - A*(1-η) := by
    rw [div_le_iff₀ hMH]
    have hlogD' : (M : ℝ) * Real.log (clearingDenominator (MatrixArithmetic.logWeights Hq)
        (MatrixArithmetic.truncationOrders Hq F v0) H : ℝ) ≤
        M * (H * (Arithmetic.lcmConstant * F * m / v0 +
          Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i)) :=
      mul_le_mul_of_nonneg_left hlogD hMr.le
    have hexp : (Real.log M / H + Real.log (labelCount K (MatrixArithmetic.logWeights Hq) w0 H) / H + E1 + 1 - A*(1-η)) * (M * H) =
        M * Real.log M + M * Real.log (labelCount K (MatrixArithmetic.logWeights Hq) w0 H) + M * (H * (Arithmetic.lcmConstant * F * m / v0 +
          Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i)) +
        M * (H * realCost K w0 wstar Rbar (MatrixArithmetic.logWeights Hq)
          (MatrixArithmetic.truncationOrders Hq F v0) + H) - M * H * (A*(1-η)) := by
      rw [hE1]
      field_simp
      ring
    rw [hexp]
    linarith
  have hV2 := han
  have hcolform : -(padicCollisionConstant ℓ v) * η ^ 2 * (M : ℝ) /
      (H * ((realWeightedSimplex (MatrixArithmetic.logWeights Hq) (A * H)).card : ℝ)) +
      padicCollisionConstant ℓ v / H =
      -(padicCollisionConstant ℓ v * η ^ 2 * (M : ℝ) /
        (H * ((realWeightedSimplex (MatrixArithmetic.logWeights Hq) (A * H)).card : ℝ))) +
      padicCollisionConstant ℓ v / H := by ring
  rw [hcolform] at hV2
  have h0 : 0 ≤ Real.log |(N : ℝ)| / (M * H) + Real.log ‖((X : ℚ) : ℚ_[ℓ])‖ / (M * H) := by
    rw [← add_div]
    exact div_nonneg hsum0 hMH.le
  have hρ2 : 0 ≤ padicCollisionConstant ℓ v / H := by
    have hd := hLog.depth_gt
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
    have hpos : 0 < (v : ℝ) - 1 / ((ℓ : ℝ) - 1) := by
      rw [sub_pos, div_lt_iff₀ (by linarith)]
      linarith
    unfold padicCollisionConstant
    have := Real.log_pos hℓ1
    positivity
  have hsF : (s-1)/F ≤ s/F := div_le_div_of_nonneg_right (by linarith) hF.le
  exact finish (V1 := Real.log |(N : ℝ)| / (M * H))
    (V2 := Real.log ‖((X : ℚ) : ℚ_[ℓ])‖ / (M * H)) (θ := θ) (a := A * (1 - η)) (s := s)
    (E1 := E1) (E2 := s / F + kappaL ℓ v / v0)
    (ρ1 := Real.log M / H + Real.log (labelCount K (MatrixArithmetic.logWeights Hq) w0 H) / H)
    (ρ2 := padicCollisionConstant ℓ v / H) h0 hV1 (by unfold kappaL; linarith [hV2])
    (mul_nonneg hA.le (sub_nonneg.mpr hη1.le)) hxθ hs hρ2 (by linarith) (by linarith)

end
end AHProof
