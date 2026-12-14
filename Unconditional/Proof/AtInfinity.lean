import Proof.AlgMatrix
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith
variable {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ}
  {E : Type} [Field E] [NumberField E]


theorem atInfinity (J U : ℕ) (T : Fin m → ℕ) (p : Fin m → ℤ)
    (idx : Fin K → Fin J) (mark : Fin J → ℕ) (hm : ∀ i, mark i < U)
    (y : Fin K → E) (sel : Row K v0 θ w H → Column w0 w H)
    (τ : E →ₐ[ℚ] ℂ) (G : ℝ) (hG : 0 ≤ G) (hy : ∀ i, ‖τ (y i)‖ ≤ Real.exp G)
    (Hgt : Fin m → ℕ) (wstar : ℝ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (hp : ∀ i, |(p i : ℝ)| ≤ Hgt i) (hH1 : ∀ i, 1 ≤ Hgt i)
    (hlogw : ∀ i, Real.log (Hgt i) ≤ w i) (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ w i)
    (hH : 0 < H) (A η : ℝ) (hA : 0 < A)
    (hc : ((J * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex w (A*H)).card : ℕ):ℝ) ≤
      η * Fintype.card (Row K v0 θ w H)) :
    let M := Fintype.card (Row K v0 θ w H)
    ‖((scaleMat T p (mark ∘ idx) y sel).map τ).det‖ ≤
      Real.exp ((M:ℝ) * (Real.log M + Real.log (labelCount J w w0 H) +
        Real.log (⌊H/w0⌋₊ + 1:ℝ) + Real.log (clearingDenominator w T H : ℝ) +
        H * (G/w0 + realCost U w0 wstar 1 w T + 1 - A*(1-η)))) := by
  classical
  let M := Fintype.card (Row K v0 θ w H)
  let D : ℝ := clearingDenominator w T H
  have hD : 0 < D := by
    unfold D clearingDenominator
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)) _
  let L := ⌊H / w0⌋₊
  let cost := H * (G/w0) + Real.log (L+1:ℝ) + Real.log D + H * realCost U w0 wstar 1 w T + H
  let b := fun (ρ : Row K v0 θ w H) (t : Label J w w0 H) =>
    if t.1 = idx ρ.1 then grouped T (fun i => ⌊H/w i⌋₊) (fun i => ρ.2.1 i.succ)
      (ρ.2.1 0) L (τ (y ρ.1)) t.2.1.1 t.2.2.val else 0
  let v := fun (t : Label J w w0 H) (σ : Row K v0 θ w H) =>
    if t.2.2.val = (sel σ).1 0 then
      centerFactor (fun i => (mark t.1:ℂ)*(p i:ℂ)) t.2.1.1 (fun i => (sel σ).1 i.succ) else 0
  let Z := (scaleMat T p (mark ∘ idx) y sel).map τ
  have hz : ∀ i j, Z i j = ∑ t, b i t * v t j := by
    intro ρ σ
    let z := fun i => (p i:ℂ)
    let j := mark (idx ρ.1)
    let β := fun i : Fin m => ρ.2.1 i.succ
    let α := fun i : Fin m => (sel σ).1 i.succ
    let h := (sel σ).1 0
    let g := fun a r => grouped T (fun i => ⌊H/w i⌋₊) β (ρ.2.1 0) L (τ (y ρ.1)) a r *
      (if r = h then centerFactor (fun i => (j:ℂ)*z i) a α else 0)
    trans ∑ a ∈ labels w H, ∑ r ∈ Finset.range (L+1), g a r
    · refine Eq.trans ?_ (ordinary_expansion T (fun i => ⌊H/w i⌋₊) β α j (ρ.2.1 0) h L
        (column_horizontal_degree hw0 hw (sel σ)) (τ (y ρ.1)) z _ (labels_column hw0 hw (sel σ)))
      simp only [Z,scaleMat,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,algMat,
        map_mul,map_pow,map_ratCast,map_prod,map_natCast,baseEntry_cast,clearingDenominator,
        Nat.cast_prod,Nat.cast_pow,Function.comp_apply,j,z,α,β,h]
      ring
    rw [← sum_labels w w0 H (idx ρ.1) g]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.1 = idx ρ.1
    · simp only [b,v,ht,ite_true,g,j,h,β,α,z]
    · simp [b,ht]
  let S := cheap J w w0 H (A*H)
  have hc' : (S.card:ℝ) ≤ η * Fintype.card (Row K v0 θ w H) :=
    (Nat.cast_le.mpr (cheap_card J w w0 H (A*H))).trans hc
  let weight := fun t : Label J w w0 H => ∑ i, w i * (t.2.1.1 i : ℝ)
  have hterm (ρ σ : Row K v0 θ w H) (t : Label J w w0 H) :
      ‖b ρ t * v t σ‖ ≤ Real.exp (cost - weight t) := by
    dsimp only [b,v]
    split
    swap
    · simp only [zero_mul,norm_zero]; exact (Real.exp_pos _).le
    split
    swap
    · simp only [mul_zero,norm_zero]; exact (Real.exp_pos _).le
    rename_i ht
    rw [ht]
    apply (ordinary_bound U w0 H w T _ p (sel σ) (mark t.1) _ L (hm t.1) t.2.1.1 t.2.1.2
      Hgt wstar hw0 hw hp hH1 hlogw hws0 hws _).trans
    have hy' : ‖τ (y ρ.1)‖^((sel σ).1 0) ≤ Real.exp (H*(G/w0)) := by
      apply (pow_le_pow_left₀ (norm_nonneg _) (hy _) _).trans
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hh := (Nat.cast_le (α:=ℝ)).mpr (column_horizontal_degree hw0 hw (sel σ))
      have hhh := hh.trans (Nat.floor_le (div_pos hH hw0).le)
      convert mul_le_mul_of_nonneg_right hhh hG using 1
      ring
    apply (mul_le_mul_of_nonneg_right hy' (by positivity)).trans
    unfold cost weight
    simp only [Real.exp_sub,Real.exp_add,Real.exp_log hD,
      Real.exp_log (by positivity : (0:ℝ) < L+1)]
    unfold D
    exact le_of_eq (by ring)
  have hlo (i j : Row K v0 θ w H) (t : Label J w w0 H) :
      ‖b i t * v t j‖ ≤ Real.exp cost := by
    have hwt : 0 ≤ weight t :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (Nat.cast_nonneg _)
    exact (hterm i j t).trans (Real.exp_le_exp.mpr (sub_le_self _ hwt))
  have hhi (i j : Row K v0 θ w H) (t : Label J w w0 H) (ht : t ∉ S) :
      ‖b i t * v t j‖ ≤ Real.exp (cost - A*H) := by
    have hl : A*H ≤ weight t := by
      by_contra! h
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_labels w hw _ _).mpr h.le⟩)
    exact (hterm i j t).trans (Real.exp_le_exp.mpr (sub_le_sub_left hl _))
  have hb := det_budget Z b v hz S cost A H η hA.le hH.le hc' hlo hhi

  change ‖Z.det‖ ≤ Real.exp ((M:ℝ) * _)
  by_cases hn : ‖Z.det‖ = 0
  · rw [hn]; exact (Real.exp_pos _).le
  have hx := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  have hlg := Real.log_le_log hx hb
  have hbase := left_ne_zero_of_mul (ne_of_gt (hx.trans_le hb))
  have hfac : (0:ℝ) < (M.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfl : Real.log M.factorial ≤ (M:ℝ)*Real.log M := by
    rw [← Real.log_pow]
    apply Real.log_le_log hfac
    exact_mod_cast Nat.factorial_le_pow M
  rw [Real.log_mul hbase (by positivity),Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_exp] at hlg
  apply (Real.log_le_iff_le_exp hx).mp
  unfold cost D L at hlg
  unfold M labelCount at *
  linarith

end
end AHProof
