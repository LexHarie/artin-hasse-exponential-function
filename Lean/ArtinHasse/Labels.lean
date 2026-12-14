module
public import ArtinHasse.TwoPlaces

@[expose] public section
noncomputable section
namespace ArtinHasse.Rank

variable {K : Type} [Field K] {m : ℕ} {ι : Type}

def part (C : Fin m → ι → K) (V : ι → Fin m → K) (S : Finset ι) :
    Matrix (Fin m) (Fin m) K := Matrix.of fun i j => ∑ t ∈ S, C i t * V t j

lemma part_rank (C : Fin m → ι → K) (V : ι → Fin m → K) (S : Finset ι) :
    (part C V S).rank ≤ S.card := by
  let L : Matrix (Fin m) S K := Matrix.of fun i t => C i t
  let R : Matrix S (Fin m) K := Matrix.of fun t j => V t j
  have he : part C V S = L*R := by
    ext i j
    rw [Matrix.mul_apply]
    exact S.sum_subtype (p:=fun t => t ∈ S) (fun t => Iff.rfl) (fun t => C i t * V t j)
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans (Fintype.card_coe _).le)

lemma sum_estimate [Fintype ι] {g : ι → ℝ} (S : Finset ι) {a : ℝ}
    (h : ∀ t ∈ S, (Fintype.card ι:ℝ) * ‖g t‖ ≤ a) :
    ‖∑ t ∈ S, g t‖ ≤ max a 0 := by
  classical
  rcases isEmpty_or_nonempty ι with h0|h0
  · simp [Finset.eq_empty_of_isEmpty S]
  have hc : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (norm_sum_le _ _).trans
  apply le_of_mul_le_mul_left _ hc
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _t ∈ S, max a 0 := Finset.sum_le_sum fun t ht => (h t ht).trans (le_max_left _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_le_univ) (le_max_right _ _)

/-- The real expansion is finite. In this formulation the error in the
exponent already accounts for the number of labels. -/
theorem real_labels [Fintype ι] (Z : Matrix (Fin m) (Fin m) ℤ) (H : ℝ)
    (C : Fin m → ι → ℝ) (V : ι → Fin m → ℝ) (S : Finset ι)
    (hS : 74*S.card ≤ m)
    (hex : ∀ i j, (Z i j : ℝ) = ∑ t, C i t * V t j)
    (hlo : ∀ i j t, t ∈ S →
      (Fintype.card ι:ℝ)*‖C i t * V t j‖ ≤ Real.exp (201/200*H))
    (hhi : ∀ i j t, t ∉ S →
      (Fintype.card ι:ℝ)*‖C i t * V t j‖ ≤ Real.exp (53/200*H)) :
    SplitAt (Z.map (Int.castRingHom ℝ)) H (201/200) (53/200) := by
  classical
  refine ⟨part C V S,part C V Sᶜ,?_,(Nat.mul_le_mul_left _ (part_rank C V S)).trans hS,?_,?_⟩
  · ext i j
    exact (hex i j).trans (Finset.sum_add_sum_compl S (fun t => C i t * V t j)).symm
  · intro i j
    exact (sum_estimate S (g:=fun t => C i t*V t j) (hlo i j)).trans
      (max_eq_left (Real.exp_pos _).le).le
  · intro i j
    exact (sum_estimate Sᶜ (g:=fun t => C i t*V t j)
      (fun t ht => hhi i j t (Finset.mem_compl.mp ht))).trans (max_eq_left (Real.exp_pos _).le).le

/-- In the p-adic expansion there are infinitely many labels. Only the
low set S needs a cardinality bound. -/
theorem padic_labels (p : ℕ) [hp : Fact p.Prime] (Z : Matrix (Fin m) (Fin m) ℤ)
    {H : ℝ} (hH : 0 < H) (C : Fin m → ι → ℚ_[p]) (V : ι → Fin m → ℚ_[p]) (S : Finset ι)
    (hS : 74*S.card ≤ m)
    (hex : ∀ i j, HasSum (fun t => C i t * V t j) (Z i j : ℚ_[p]))
    (hhi : ∀ i j t, t ∉ S → ‖C i t * V t j‖ ≤ Real.exp (-3/10*H)) :
    SplitAt (Z.map (Int.castRingHom ℚ_[p])) H 0 (-3/10) := by
  classical
  let R : Matrix (Fin m) (Fin m) ℚ_[p] := Matrix.of fun i j =>
    ∑' t : ↥((↑S : Set ι)ᶜ), C i t.val * V t.val j
  have he (i j : Fin m) : part C V S i j + R i j = (Z i j : ℚ_[p]) :=
    ((hex i j).summable.sum_add_tsum_compl (s:=S)).trans (hex i j).tsum_eq
  have hr (i j : Fin m) : ‖R i j‖ ≤ Real.exp (-3/10*H) :=
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
      (fun t : ↥((↑S : Set ι)ᶜ) => hhi i j t.val t.property)
  refine ⟨part C V S,R,?_,(Nat.mul_le_mul_left _ (part_rank C V S)).trans hS,?_,hr⟩
  · ext i j
    exact (he i j).symm
  intro i j
  rw [zero_mul,Real.exp_zero,show part C V S i j = _ from eq_sub_of_add_eq (he i j),
    sub_eq_add_neg]
  apply (Padic.nonarchimedean _ _).trans
  rw [norm_neg]
  exact max_le (Padic.norm_int_le_one _) ((hr i j).trans (Real.exp_le_one_iff.mpr (by linarith)))

end ArtinHasse.Rank
