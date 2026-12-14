import Proof.Vector
import Proof.Rows

namespace AHProof
open OAI.PiExponent
open InterpolationMatrix RidoutPadic RidoutPadic.Mprime MuBLog.Arith
noncomputable section

def realCost {m : ℕ} (K : ℕ) (w0 wstar Rbar : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ) :=
  entryCost K w0 wstar Rbar w T + excess K wstar w T

theorem real_det {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ)
    (R : ℚ) (p : Fin m → ℤ)
    (sel : Row K v0 θ w H → Column w0 w H)
    (Hgt : Fin m → ℕ) (wstar Rbar : ℝ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (hp : ∀ i, |(p i : ℝ)| ≤ Hgt i) (hH1 : ∀ i, 1 ≤ Hgt i)
    (hlogw : ∀ i, Real.log (Hgt i) ≤ w i) (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ w i)
    (hnum : |(R.num : ℝ)| ≤ Rbar) (hden : (R.den : ℝ) ≤ Rbar)
    (hdet : (clearedMinor K w0 v0 θ H w T R p (fun _ => 1) sel).det ≠ 0)
    (hK : 1 ≤ K) (hH : 0 < H) (A η : ℝ) (hA : 0 < A)
    (hc : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex w (A*H)).card : ℕ):ℝ) ≤
      η * Fintype.card (Row K v0 θ w H)) :
    Real.log |((clearedMinor K w0 v0 θ H w T R p (fun _ => 1) sel).det : ℝ)| ≤
      Real.log ((Fintype.card (Row K v0 θ w H)).factorial : ℝ) +
      Fintype.card (Row K v0 θ w H) * Real.log (labelCount K w w0 H) +
      Fintype.card (Row K v0 θ w H) * Real.log (clearingDenominator w T H : ℝ) +
      Fintype.card (Row K v0 θ w H) * (H * realCost K w0 wstar Rbar w T + H) -
      Fintype.card (Row K v0 θ w H) * H * (A * (1 - η)) := by
  classical
  let D : ℝ := clearingDenominator w T H
  have hD : 0 < D := by
    unfold D clearingDenominator
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)) _
  let E := Real.log D + H * realCost K w0 wstar Rbar w T + H
  let b := fun (ρ : Row K v0 θ w H) (t : Label K w w0 H) => left T ρ t
  let v := fun (t : Label K w w0 H) (σ : Row K v0 θ w H) => right R p t (sel σ)
  let X := clearedMinor K w0 v0 θ H w T R p (fun _ => 1) sel
  let Z := X.map (Rat.castHom ℂ)
  have hz : ∀ i j, Z i j = ∑ t, b i t * v t j :=
    expand T R p sel hw0 hw
  let S := cheap K w w0 H (A*H)
  have hc' : (S.card:ℝ) ≤ η * Fintype.card (Row K v0 θ w H) :=
    (Nat.cast_le.mpr (cheap_card K w w0 H (A*H))).trans hc
  let weight := fun t : Label K w w0 H => ∑ i, w i * (t.2.1.1 i : ℝ)
  have hterm (ρ σ : Row K v0 θ w H) (t : Label K w w0 H) :
      ‖b ρ t * v t σ‖ ≤ Real.exp (E - weight t) := by
    have hsc : ‖b ρ t‖ ≤ D * Real.exp (H * excess K wstar w T) := by
      unfold b left
      split
      · exact scalar_le K T _ w H wstar _ _ _ t.2.1.2 hK hw hws0 hws
      · rw [norm_zero]; positivity
    have hv := vector_le K w0 H w T R p (sel σ) t.1.val t.2.2.val t.1.isLt t.2.1.1
      Hgt wstar Rbar hw0 hw hp hH1 hlogw hws0 hws hnum hden
    rw [norm_mul]
    apply (mul_le_mul hsc hv (norm_nonneg _) (by positivity)).trans
    rw [mul_assoc, ← Real.exp_add]
    conv_lhs => lhs; rw [← Real.exp_log hD]
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    unfold E realCost weight
    ring
  have hlo (i j : Row K v0 θ w H) (t : Label K w w0 H) :
      ‖b i t * v t j‖ ≤ Real.exp E := by
    have hwt : 0 ≤ weight t :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (Nat.cast_nonneg _)
    exact (hterm i j t).trans (Real.exp_le_exp.mpr (sub_le_self _ hwt))
  have hhi (i j : Row K v0 θ w H) (t : Label K w w0 H) (ht : t ∉ S) :
      ‖b i t * v t j‖ ≤ Real.exp (E - A*H) := by
    have hl : A*H ≤ weight t := by
      by_contra! h
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_labels w hw _ _).mpr h.le⟩)
    exact (hterm i j t).trans (Real.exp_le_exp.mpr (sub_le_sub_left hl _))
  have hb := det_budget Z b v hz S E A H η hA.le hH.le hc' hlo hhi
  have he : ‖Z.det‖ = |(X.det : ℝ)| := by
    rw [show Z.det = (X.det:ℂ) from (RingHom.map_det (Rat.castHom ℂ) X).symm,Complex.norm_ratCast]
  rw [he] at hb
  have hx : 0 < |(X.det:ℝ)| := abs_pos.mpr (by exact_mod_cast hdet)
  have hlg := Real.log_le_log hx hb
  have hh := hx.trans_le hb
  have hbase := (left_ne_zero_of_mul (ne_of_gt hh))
  have hfac : (0:ℝ) < ((Fintype.card (Row K v0 θ w H)).factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_pos _
  rw [Real.log_mul hbase (by positivity),Real.log_pow,Real.log_mul hfac.ne' (by positivity),
    Real.log_exp] at hlg
  unfold E D at hlg
  unfold labelCount
  unfold X at hlg
  linarith

end
end AHProof
