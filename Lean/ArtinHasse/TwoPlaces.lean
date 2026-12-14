module
public import ArtinHasse.Minor
public import ArtinHasse.LocalLog
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace ArtinHasse.Rank
open Matrix
variable {K : Type} [NormedField K] {m : ℕ}

/-- Entry bounds may vary from row to row. -/
lemma det_rows (A : Matrix (Fin m) (Fin m) K) (r : Fin m → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ Real.exp (r i)) :
    ‖A.det‖ ≤ (m.factorial:ℝ) * Real.exp (∑ i, r i) := by
  classical
  rw [Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  have hcard : Fintype.card (Equiv.Perm (Fin m)) = m.factorial := by
    rw [Fintype.card_perm,Fintype.card_fin]
  rw [← hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ => ?_
  have he : ∀ u : K, ‖Equiv.Perm.sign σ • u‖ = ‖u‖ := by
    intro u
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
  rw [he,norm_prod,Real.exp_sum]
  rw [← Equiv.prod_comp σ (fun i => Real.exp (r i))]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

/-- A term of the row expansion of det(L+R) vanishes if more rows
are chosen from L than its rank. -/
lemma rows_le_rank (L B : Matrix (Fin m) (Fin m) K) (hb : B.det ≠ 0)
    (S : Finset (Fin m)) (h : ∀ i ∈ S, B i = L i) : S.card ≤ L.rank := by
  have hi := (linearIndependent_rows_of_det_ne_zero hb).comp
    ((↑) : S → Fin m) Subtype.val_injective
  have he : B.row ∘ ((↑) : S → Fin m) = L.row ∘ ((↑) : S → Fin m) := by
    funext i
    exact h i i.property
  rw [he] at hi
  have hi' : LinearIndependent K (L.submatrix ((↑) : S → Fin m) id).row := hi
  have hh := restrict_rows L ((↑) : S → Fin m)
  rwa [hi'.rank_matrix, Fintype.card_coe] at hh

/-- A common rank threshold at the real and p-adic places. Parameters
a and b bound the logarithmic sizes of the two pieces, in units of H. -/
def SplitAt (Z : Matrix (Fin m) (Fin m) K) (H a b : ℝ) : Prop :=
  ∃ L R : Matrix (Fin m) (Fin m) K, Z = L + R ∧ 74 * L.rank ≤ m ∧
    (∀ i j, ‖L i j‖ ≤ Real.exp (a*H)) ∧ (∀ i j, ‖R i j‖ ≤ Real.exp (b*H))

theorem det_split {Z : Matrix (Fin m) (Fin m) K} {H a b : ℝ}
    (hs : SplitAt Z H a b) (hab : b ≤ a) (hH : 0 < H) :
    ‖Z.det‖ ≤ 2^m * (m.factorial:ℝ) * Real.exp ((b + (a-b)/74)*m*H) := by
  classical
  obtain ⟨L,R,rfl,hr,hL,hR⟩ := hs
  let D : MultilinearMap (RingHom.id K) (fun _ : Fin m => Fin m → K) K :=
    detRowAlternating.toMultilinearMap
  change ‖D (L.row + R.row)‖ ≤ _
  rw [D.map_add_univ]
  refine (norm_sum_le _ _).trans ?_
  let U := Real.exp ((b + (a-b)/74)*m*H)
  calc
    _ ≤ ∑ _S : Finset (Fin m), (m.factorial:ℝ) * U := by
      apply Finset.sum_le_sum
      intro S _
      let B : Matrix (Fin m) (Fin m) K := Matrix.of (S.piecewise L.row R.row)
      change ‖B.det‖ ≤ _
      by_cases hz : B.det = 0
      · rw [hz,norm_zero]; unfold U; positivity
      have hcard := rows_le_rank L B hz S fun i hi => S.piecewise_eq_of_mem _ _ hi
      let r (i : Fin m) := if i ∈ S then a*H else b*H
      have hrow (i j : Fin m) : ‖B i j‖ ≤ Real.exp (r i) := by
        by_cases hi : i ∈ S
        · simpa [B,Matrix.row,r,hi,Finset.piecewise] using hL i j
        · simpa [B,Matrix.row,r,hi,Finset.piecewise] using hR i j
      apply (det_rows B r hrow).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      have hw : (74:ℝ) * S.card ≤ m := by exact_mod_cast (show 74*S.card ≤ m by omega)
      have he : ∑ i, r i = (S.card:ℝ) * (a-b)*H + m*b*H := by
        have he' (i : Fin m) : r i = (if i ∈ S then (a-b)*H else 0) + b*H := by
          unfold r; split <;> ring
        simp_rw [he']
        rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
            Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
        simp only [nsmul_eq_mul]
        ring
      rw [he]
      linarith [mul_nonneg (sub_nonneg.mpr hw) (mul_nonneg (sub_nonneg.mpr hab) hH.le)]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rw [mul_assoc]


lemma product_lower (p : ℕ) [hp : Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    1 ≤ ‖(n:ℝ)‖ * ‖(n:ℚ_[p])‖ := by
  have hn' : (n:ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_eq_abs,Padic.norm_eq_zpow_neg_valuation hn',Padic.valuation_intCast,
    zpow_neg,zpow_natCast, ← div_eq_mul_inv]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [one_le_div (by positivity)]
  have hd : (p:ℤ)^padicValInt p n ∣ n := padicValInt_dvd n
  exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)

/-- The same nonsingular integral matrix cannot have both low-rank
approximations. The proof uses the ordinary triangle inequality even at p. -/
theorem two_place_obstruction (p : ℕ) [hp : Fact p.Prime]
    (Z : Matrix (Fin m) (Fin m) ℤ) (hm : 0 < m) {H : ℝ} (hH : 0 < H)
    (hsize : (2:ℝ)^m * m.factorial ≤ Real.exp (m*H/200))
    (hreal : SplitAt (Z.map (Int.castRingHom ℝ)) H (201/200) (53/200))
    (hpad : SplitAt (Z.map (Int.castRingHom ℚ_[p])) H 0 (-3/10)) :
    Z.det = 0 := by
  by_contra hn
  have ha := det_split hreal (by norm_num) hH
  have hb := det_split hpad (by norm_num) hH
  have det_cast (F : Type) [Field F] : (Z.map (Int.castRingHom F)).det = (Z.det:F) :=
    ((Int.castRingHom F).map_det Z).symm
  rw [det_cast] at ha hb
  have u := ha.trans (mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le)
  have v := hb.trans (mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le)
  rw [← Real.exp_add] at u v
  have hl := (product_lower p hn).trans
    (mul_le_mul u v (norm_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.one_le_exp_iff] at hl
  have hmh : 0 < (m:ℝ)*H := by positivity
  linarith

end ArtinHasse.Rank
