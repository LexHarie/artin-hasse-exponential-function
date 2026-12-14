import Proof.Ultra
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ}
  {E : Type} [Field E] [NumberField E]

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

def localRate (p : ℕ) : ℝ := (2 - 1/((p:ℝ)-1)) * Real.log p
lemma localRate_pos (p : ℕ) [hp : Fact p.Prime] : 0 < localRate p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  apply mul_pos _ (Real.log_pos (by linarith))
  rw [sub_pos,div_lt_iff₀ (by linarith : (0:ℝ) < p-1)]
  linarith

abbrev PLabel (J : ℕ) (w : Fin m → ℝ) (H : ℝ) (R : ℕ) :=
  Fin J × ↥(labels w H) × Fin R

theorem atPrime (J : ℕ) (T : Fin m → ℕ) (p : Fin m → ℤ)
    (k : Fin K → ℕ) (idx : Fin K → Fin J) (b : Fin J → PadicComplex ℓ)
    (hb : ∀ i, ‖b i‖ ≤ 1) (y : Fin K → E)
    (sel : Row K v0 θ w H → Column w0 w H) (τ : E →ₐ[ℚ] PadicComplex ℓ)
    (Ξ : ℚ_[ℓ]) (hx : ‖Ξ‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2)
    (hy : ∀ i, τ (y i) = b (idx i) * (algebraMap ℚ_[ℓ] (PadicComplex ℓ) (ArtinHasse.pExp Ξ)) ^ k i)
    (t F : ℝ) (ht : 0 < t) (hv0 : 0 < v0) (hF : 0 < F)
    (hT : ∀ i, F * w i ≤ (T i : ℝ) * v0)
    (hpq : ∀ i, ‖(p i : ℚ_[ℓ]) - Ξ‖ ≤ Real.exp (-(t * w i)))
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (hθ : 0 < θ)
    (hH : 0 < H) (A η : ℝ) (hA : 0 < A) (hA1 : A ≤ 1)
    (hc : ((J * (⌊H / (localRate ℓ / t)⌋₊ + 1) *
      (realWeightedSimplex w (A*H)).card : ℕ):ℝ) ≤ η * Fintype.card (Row K v0 θ w H)) :
    ‖((scaleMat T p k y sel).map τ).det‖ ≤
      Real.exp ((Fintype.card (Row K v0 θ w H):ℝ) *
        (H * (t / F + kappaL ℓ 2 / v0 + t * θ) - (t*A) * (1-η) * H)) := by
  classical
  let I := Row K v0 θ w H
  let ι := algebraMap ℚ_[ℓ] (PadicComplex ℓ)
  let β (ρ : I) (i : Fin m) := ρ.2.1 i.succ
  let s (ρ : I) := ρ.2.1 0
  let α (σ : I) (i : Fin m) := (sel σ).1 i.succ
  let h (σ : I) := (sel σ).1 0
  let q : Fin m → ℕ := fun _ => 1
  let U (R : ℕ) (ρ : I) (x : PLabel J w H R) :=
    if x.1 = idx ρ.1 then ι (lam Ξ p q T (k ρ.1) (s ρ) (β ρ) x.2.1.1 x.2.2.val) else 0
  let V (R : ℕ) (x : PLabel J w H R) (σ : I) :=
    (b x.1)^(h σ) * ι (colCoef ℓ x.2.1.1 x.2.2.val (h σ) (α σ))
  let Z (R : ℕ) : Matrix I I (PadicComplex ℓ) := fun ρ σ => ∑ x, U R ρ x * V R x σ
  have hpartial (R : ℕ) (ρ σ : I) : Z R ρ σ =
      ∑ d ∈ Finset.range R, ∑ a ∈ labels w H,
      b (idx ρ.1) ^ h σ * ι (colCoef ℓ a d (h σ) (α σ)) *
        ι (lam Ξ p q T (k ρ.1) (s ρ) (β ρ) a d) := by
    unfold Z
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (idx ρ.1)]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [U,V,ite_true]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_coe_sort (labels w H)]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro i _ hi
      simp [U,hi]
    · simp
  have hlim : Tendsto Z atTop (𝓝 ((algMat T p k y sel).map τ)) := by
    refine tendsto_pi_nhds.2 (fun ρ => tendsto_pi_nhds.2 (fun σ => ?_))
    change Tendsto (fun R => Z R ρ σ) atTop _
    simp only [hpartial,Matrix.map_apply,algMat,map_mul,map_pow,hy,map_ratCast,baseEntry]
    exact (embedded_sum hx (b (idx ρ.1)) p q T (k ρ.1) (s ρ) (β ρ) (h σ) (α σ)
      (labels w H) (labels_column hw0 hw (sel σ))).tendsto_sum_nat
  let L := H * (t / F + kappaL ℓ 2 / v0 + t * θ)
  have hdet : ‖((algMat T p k y sel).map τ).det‖ ≤
      Real.exp ((Fintype.card I:ℝ)*(L - (t*A)*(1-η)*H)) := by
    have hlim' := (continuous_norm.tendsto _).comp
      (((Continuous.matrix_det continuous_id).tendsto _).comp hlim)
    refine le_of_tendsto' hlim' (fun R => ?_)
    let rate := localRate ℓ / t
    have hr : 0 < rate := div_pos (localRate_pos ℓ) ht
    let S := Finset.univ.filter fun x : PLabel J w H R =>
      x.2.1.val ∈ labels w (A*H) ∧ x.2.2.val ≤ ⌊H / rate⌋₊
    have hc' : (S.card:ℝ) ≤ η * Fintype.card I := by
      apply le_trans _ hc
      apply Nat.cast_le.mpr
      let f : ↥S → Fin J × ↥(labels w (A*H)) × Fin (⌊H/rate⌋₊+1) :=
        fun x => (x.1.1,⟨x.1.2.1.val,(Finset.mem_filter.mp x.2).2.1⟩,
          ⟨x.1.2.2.val,Nat.lt_succ_of_le (Finset.mem_filter.mp x.2).2.2⟩)
      have hi : Function.Injective f := by
        rintro ⟨⟨i,⟨a,ha⟩,d⟩,h1⟩ ⟨⟨j,⟨a',ha'⟩,d'⟩,h2⟩ h
        simp only [f,Prod.mk.injEq,Subtype.mk.injEq,Fin.mk.injEq] at h
        rcases h with ⟨rfl,rfl,hd⟩
        cases Fin.ext hd
        rfl
      simpa [I,rate,Fintype.card_prod,labels_card,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        using Fintype.card_le_of_injective f hi
    let wt (x : PLabel J w H R) := ∑ i, w i * (x.2.1.val i : ℝ)
    have hterm (ρ σ : I) (x : PLabel J w H R) : ‖U R ρ x * V R x σ‖ ≤
        Real.exp (L - (t * wt x + localRate ℓ * x.2.2.val)) := by
      unfold U V
      split
      swap
      · rw [zero_mul,norm_zero];exact (Real.exp_pos _).le
      rw [mul_comm]
      have hx' : ‖Ξ‖ ≤ (ℓ:ℝ)^(-((2:ℕ):ℤ)) := by
        rw [zpow_neg,zpow_natCast, ← inv_pow]
        rwa [Padic.norm_p] at hx
      apply (embedded_bound hx' (b x.1) (hb _) p q T ht.le hv0 hF hT
        (fun _ => hℓ.out.not_dvd_one) (by simpa [q] using hpq)
        (k ρ.1) (s ρ) (β ρ) x.2.1.val x.2.2.val (h σ) (α σ)).trans
      have hrw := row_weight_lt hv0 hθ hw ρ
      let wb := ∑ i, w i * (β ρ i : ℝ)
      have hwb : 0 ≤ wb := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
      change v0 * (s ρ:ℝ) + wb / θ < H at hrw
      have hwb' : wb ≤ H*θ := (div_le_iff₀ hθ).mp (by
        linarith [mul_nonneg hv0.le (Nat.cast_nonneg (α:=ℝ) (s ρ))])
      have hs : (s ρ:ℝ) ≤ H/v0 := (le_div_iff₀ hv0).mpr (by
        linarith [div_nonneg hwb hθ.le])
      have h1 : (s ρ:ℝ)*logRadius ℓ 2 t v0 F ≤ H*(t/F + kappaL ℓ 2 / v0) := by
        apply (mul_le_mul_of_nonneg_right hs (show 0 ≤ logRadius ℓ 2 t v0 F by
          unfold logRadius
          have hpos : 0 < (ℓ:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hℓ.out.one_lt)
          have := log_ell_pos (ℓ:=ℓ)
          positivity)).trans
        unfold logRadius kappaL
        exact le_of_eq (by field_simp)
      rw [Real.exp_le_exp]
      simp only [mul_sub,Finset.sum_sub_distrib]
      change -(t*wt x-t*wb) - _ + _ ≤ _
      unfold L localRate
      norm_num only [Nat.cast_ofNat]
      linarith [mul_le_mul_of_nonneg_left hwb' ht.le]
    refine ultradet (Z R) (U R) (V R) (fun _ _ => rfl) S L (t*A) H η
      (mul_pos ht hA).le hH.le hc' ?_ ?_
    · intro ρ σ x
      have hw' : 0 ≤ wt x := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
      have := localRate_pos ℓ
      exact (hterm ρ σ x).trans (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
    · intro ρ σ x hxs
      have hw' : 0 ≤ wt x := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
      apply (hterm ρ σ x).trans
      rw [Real.exp_le_exp]
      apply sub_le_sub_left
      by_cases hd : x.2.2.val ≤ ⌊H/rate⌋₊
      · have hwgt : A*H ≤ wt x := by
          by_contra! he
          exact hxs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_labels w hw _ _).mpr he.le,hd⟩)
        linarith [mul_le_mul_of_nonneg_left hwgt ht.le,
          mul_nonneg (localRate_pos ℓ).le (Nat.cast_nonneg (α:=ℝ) x.2.2.val)]
      · have hh : H / rate < (x.2.2.val:ℝ) := by
          by_contra! hc0
          exact hd (Nat.le_floor hc0)
        rw [div_lt_iff₀ hr] at hh
        unfold rate at hh
        rw [← mul_div_assoc] at hh
        have hhh := (lt_div_iff₀ ht).mp hh
        nlinarith [mul_le_mul_of_nonneg_left hA1 (mul_pos ht hH).le,mul_nonneg ht.le hw']
  have he : (scaleMat T p k y sel).map τ =
      (clearingDenominator w T H : PadicComplex ℓ) • (algMat T p k y sel).map τ := by
    ext
    simp [scaleMat]
  rw [he,Matrix.det_smul,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one (PadicComplex ℓ) (clearingDenominator w T H)) )).trans hdet

end
end AHProof
