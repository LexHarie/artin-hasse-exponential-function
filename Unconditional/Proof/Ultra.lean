import Proof.AlgMatrix
namespace AHProof
open Matrix Real
noncomputable section

theorem ultradet {K : Type} [NormedField K] [IsUltrametricDist K] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (Z : Matrix I I K) (B : I → J → K) (V : J → I → K)
    (hZ : ∀ i j, Z i j = ∑ t, B i t * V t j)
    (S : Finset J) (E A H η : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hc : (S.card : ℝ) ≤ η * Fintype.card I)
    (hlo : ∀ i j t, ‖B i t * V t j‖ ≤ exp E)
    (hhi : ∀ i j t, t ∉ S → ‖B i t * V t j‖ ≤ exp (E - A * H)) :
    ‖Z.det‖ ≤ exp ((Fintype.card I : ℝ) * (E - A * (1-η) * H)) := by
  classical
  let F (i : I) (t : J) := B i t • V t
  let L : MultilinearMap K (fun _ : I => I → K) K := detRowAlternating.toMultilinearMap
  have hex : Z.det = ∑ f : I → J, L (fun i => F i (f i)) := by
    have hz : Z = fun i => ∑ t, F i t := by
      ext i j
      simp [hZ, F]
    rw [hz]
    exact L.map_sum F
  rw [hex]
  let bound := exp ((Fintype.card I : ℝ) * (E - A * (1-η) * H))
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
  intro f _
  change ‖Matrix.det (Matrix.of (fun i => F i (f i)))‖ ≤ bound
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hf
    have hz : Matrix.det (Matrix.of (fun i => F i (f i))) = 0 := by
      let W : Matrix I I K := Matrix.of (fun i => V (f i))
      have hw : W.det = 0 := Matrix.det_zero_of_row_eq hne (congrArg V hij)
      exact (Matrix.det_mul_column (fun i => B i (f i)) W).trans (by rw [hw,mul_zero])
    rw [hz, norm_zero]
    unfold bound
    positivity
  let T := Finset.univ.filter fun i => f i ∈ S
  have hT : T.card ≤ S.card :=
    Finset.card_le_card_of_injOn f (fun _ hi => (Finset.mem_filter.mp hi).2) hf.injOn
  let r (i : I) := (E - A*H) + if i ∈ T then A*H else 0
  have hr (i j : I) : ‖F i (f i) j‖ ≤ exp (r i) := by
    change ‖B i (f i) * V (f i) j‖ ≤ _
    by_cases h : f i ∈ S
    · simpa [r, T, h] using hlo i j (f i)
    · simpa [r, T, h] using hhi i j (f i) h
  have he : ∑ i, r i ≤ (Fintype.card I : ℝ) * (E - A * (1-η) * H) := by
    simp only [r, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_mem, Finset.univ_inter, nsmul_eq_mul]
    have hl := (Nat.cast_le.mpr hT).trans hc
    linarith [mul_le_mul_of_nonneg_right hl (mul_nonneg hA hH)]
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
  intro σ _
  have hn : ‖σ.sign • ∏ i, F (σ i) (f (σ i)) i‖ =
      ∏ i, ‖F (σ i) (f (σ i)) i‖ := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h, norm_prod]
  simp only [Matrix.of_apply]
  rw [hn]
  calc
    _ ≤ ∏ i, exp (r (σ i)) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hr _ i)
    _ ≤ _ := by
      rw [← exp_sum, Equiv.sum_comp σ r]
      exact exp_le_exp.mpr he


end
end AHProof
