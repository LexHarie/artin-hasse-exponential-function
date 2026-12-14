import Proof.Variance

/-! Projections of words. The fibre is counted in the whole word space,
even when only a subset of it passes the density tests. -/
open Finset Filter
namespace AHProof
noncomputable section

open scoped Classical
variable {D G Y : Type} [Fintype D] [Fintype G] [DecidableEq Y]

theorem image_count {n : ℕ} (P : Finset D) (r : D → Y)
    (hp : ∀ x ∈ P, ∃ y : D, y ≠ x ∧ r y = r x)
    (S : Finset (Fin n → D)) (δ : ℝ)
    (hs : ∀ w ∈ S, δ * n ≤ ((univ.filter fun i => w i ∈ P).card:ℝ)) :
    ((S.image (fun w i => r (w i))).card:ℝ) * (2:ℝ)^(δ*n) ≤ (Fintype.card D:ℝ)^n := by
  classical
  let R := fun w : Fin n → D => fun i => r (w i)
  let T := S.image R
  have big (b) (hb : b ∈ T) :
      (2:ℝ)^(δ*n) ≤ ((univ.filter fun w => R w = b).card:ℝ) := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    let t := fun i => univ.filter (fun x => r x = r (w i))
    have hsub : Fintype.piFinset t ⊆ (univ.filter fun u => R u = R w) := by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _, funext fun i =>
        (mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2⟩
    let I := univ.filter (fun i => w i ∈ P)
    have hmin : 2^I.card ≤ (Fintype.piFinset t).card := by
      rw [Fintype.card_piFinset, ← prod_const, prod_filter]
      apply Finset.prod_le_prod
      intro i hi
      have hwi : w i ∈ t i := mem_filter.mpr ⟨mem_univ _, rfl⟩
      split
      · rename_i h
        obtain ⟨y,hy,hr⟩ := hp _ h
        have hy' : y ∈ t i := mem_filter.mpr ⟨mem_univ _, hr⟩
        exact Finset.one_lt_card.mpr ⟨y,hy',w i,hwi,hy⟩
      · exact card_pos.mpr ⟨w i,hwi⟩
    have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (hs w hw)
    rw [Real.rpow_natCast] at e
    exact e.trans (by exact_mod_cast hmin.trans (card_le_card hsub))
  calc
    _ = ∑ _b ∈ T, (2:ℝ)^(δ*n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ b ∈ T, ((univ.filter fun w => R w = b).card:ℝ) := sum_le_sum big
    _ ≤ ∑ b ∈ univ.image R, ((univ.filter fun w => R w = b).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (image_mono R (subset_univ S)) (fun _ _ _ => by positivity)
    _ = _ := by
      have ht := card_eq_sum_card_fiberwise (s:=univ) (t:=univ.image R)
        (f:=R) (fun x hx => mem_image_of_mem R hx)
      rw [card_univ, Fintype.card_fun, Fintype.card_fin] at ht
      exact_mod_cast ht.symm

theorem simultaneous_packing [Nonempty D] (P : G → Finset D) (r : G → D → Y)
    (hp : ∀ g, ∀ x ∈ P g, ∃ y : D, y ≠ x ∧ r g y = r g x)
    (δ : ℝ) (h : ∀ g, δ * Fintype.card D < ((P g).card:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n → D),
      (Fintype.card D)^n ≤ 2*S.card ∧
      ∀ g, ((S.image (fun w i => r g (w i))).card:ℝ) * (2:ℝ)^(δ*n) ≤ (Fintype.card D:ℝ)^n := by
  filter_upwards [many_words P δ h] with n hn
  obtain ⟨S,hS,hg⟩ := hn
  exact ⟨S,hS,fun g => image_count (P g) (r g) (hp g) S δ (fun w hw => hg w hw g)⟩

end
end AHProof
