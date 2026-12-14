import Mathlib

/-! Counting retained words in the algebraic-centre construction. -/
open Finset Filter
namespace AHProof
noncomputable section
variable {D G : Type} [Fintype D] [Fintype G]

/-- Second moment over all words, with counting measure. -/
theorem second_moment (f : D → ℝ) (hf : ∑ x, f x = 0) (n : ℕ) :
    (∑ w : Fin n → D, (∑ i, f (w i))^2) =
    (n:ℝ) * (Fintype.card D:ℝ)^(n-1) * ∑ x, f x ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (n:=n) (fun _ => D)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_comm]
    have h (w : Fin n → D) :
        (∑ x : D, (∑ i, f (e (x,w) i)) ^ 2) =
        (∑ x, f x ^ 2) + (Fintype.card D:ℝ) * (∑ i, f (w i)) ^ 2 := by
      simp only [Fin.sum_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
        add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, hf, sum_const, card_univ, nsmul_eq_mul]
      ring
    simp_rw [h]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ih,
      Fintype.card_fun, Fintype.card_fin]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ, Nat.cast_mul, Nat.cast_pow]
      ring

open scoped Classical in
/-- Simultaneous density after discarding words with too few paired digits. -/
theorem many_words [Nonempty D] (P : G → Finset D) (δ : ℝ)
    (h : ∀ g, δ * Fintype.card D < ((P g).card:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n → D),
      (Fintype.card D)^n ≤ 2*S.card ∧
      ∀ w ∈ S, ∀ g, δ * n ≤ ((univ.filter fun i => w i ∈ P g).card:ℝ) := by
  let d : ℝ := Fintype.card D
  have hd : 0 < d := by unfold d; positivity
  let μ (g : G) := ((P g).card:ℝ) / d
  have hμ (g : G) : δ < μ g := (lt_div_iff₀ hd).mpr (h g)
  let f (g : G) (x : D) : ℝ := ((if x ∈ P g then 1 else 0) - μ g) / (μ g - δ)
  have hf (g : G) : ∑ x, f g x = 0 := by
    rw [← sum_div, sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
    simp only [filter_mem_eq_inter, univ_inter, μ]
    change (((P g).card:ℝ) - d * ((P g).card / d)) / _ = 0
    rw [mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  let V := ∑ g, ∑ x, f g x ^ 2
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*V/d))] with n hn hV
  let good (w : Fin n → D) := ∀ g, δ * n ≤ ((univ.filter fun i => w i ∈ P g).card:ℝ)
  let bad := univ.filter (fun w => ¬ good w)
  let L (w : Fin n → D) := ∑ g, (∑ i, f g (w i))^2
  have hL : ∀ w, 0 ≤ L w := fun w => sum_nonneg (fun _ _ => sq_nonneg _)
  have hb (w) (hw : w ∈ bad) : (n:ℝ)^2 ≤ L w := by
    have hng := (mem_filter.mp hw).2
    unfold good at hng
    push Not at hng
    obtain ⟨g,hg⟩ := hng
    apply le_trans _ (single_le_sum (f:=fun g => (∑ i, f g (w i))^2)
      (fun _ _ => sq_nonneg _) (mem_univ g))
    have hneg : ∑ i, f g (w i) ≤ -(n:ℝ) := by
      unfold f
      rw [← sum_div, sum_sub_distrib, sum_boole, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_le_iff₀ (sub_pos.mpr (hμ g))]
      linarith
    nlinarith [show (0:ℝ) ≤ n by positivity]
  have hu : (bad.card:ℝ)*n^2 ≤ n*d^(n-1)*V := by
    calc
      _ = ∑ _w ∈ bad, (n:ℝ)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ bad, L w := sum_le_sum hb
      _ ≤ ∑ w, L w := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => hL w)
      _ = _ := by
        unfold L V d
        rw [sum_comm, mul_sum]
        exact sum_congr rfl fun g _ => second_moment (f g) (hf g) n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 2 * bad.card ≤ (Fintype.card D)^n := by
    have hv : 2*V ≤ (n:ℝ)*d := (div_le_iff₀ hd).mp hV
    have hd' : d^(n-1)*d = d^n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hh : 2*(bad.card:ℝ) ≤ d^n := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn')
      rw [← hd']
      nlinarith only [hu, mul_le_mul_of_nonneg_left hv
        (show (0:ℝ) ≤ (n:ℝ)*d^(n-1) by positivity)]
    unfold d at hh
    exact_mod_cast hh
  refine ⟨univ.filter good, ?_, fun w hw => (mem_filter.mp hw).2⟩
  have ht := card_filter_add_card_filter_not (s:=univ) good
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at ht
  unfold bad at hl
  omega

end
end AHProof
