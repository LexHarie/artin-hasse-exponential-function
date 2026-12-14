module

public import ArtinHasse.Values
public import Mathlib.Analysis.Normed.Group.Ultra

@[expose] public section

/-! Precision of truncations, and the bounded-box form of the
irrationality criterion. In the criterion, ‖p‖^k is the p-adic threshold. -/
noncomputable section
namespace ArtinHasse
open PowerSeries Filter
variable {p : ℕ} [hp : Fact p.Prime]

theorem E_truncation {x : ℚ_[p]} (hx : ‖x‖ < 1) (k : ℕ) :
    ‖E x - ∑ i ∈ Finset.range k, coeff (R := ℚ_[p]) i (AH ℚ_[p] p) * x^i‖ ≤ ‖x‖^k := by
  unfold E value
  rw [← ((summable_AH_iff x).mpr hx).sum_add_tsum_nat_add k, add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [norm_mul, norm_coeff_AH, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)).trans
    (pow_le_pow_of_le_one (norm_nonneg x) hx.le (Nat.le_add_left k n))

/-- Every fixed box eventually contains only the trivial relation modulo p^k. -/
def escapes (y : ℚ_[p]) : Prop :=
  ∀ H : ℤ, ∀ᶠ k : ℕ in atTop, ∀ a b : ℤ, |a| ≤ H → |b| ≤ H →
    ‖(a : ℚ_[p]) + b*y‖ ≤ ‖(p : ℚ_[p])‖^k → a = 0 ∧ b = 0

theorem irrational_iff_escapes (y : ℚ_[p]) :
    (¬ ∃ q : ℚ, (q : ℚ_[p]) = y) ↔ escapes y := by
  constructor
  · intro hi H
    have hn (a b : ℤ) (he : (a : ℚ_[p]) + b*y = 0) : a = 0 ∧ b = 0 := by
      by_cases hb : b = 0
      · subst b
        exact ⟨by simpa using he, rfl⟩
      exfalso
      apply hi
      refine ⟨-(a:ℚ) / (b:ℚ), ?_⟩
      rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast,
          div_eq_iff (by exact_mod_cast hb), mul_comm]
      exact (eq_neg_of_add_eq_zero_right he).symm
    have hfin := Set.finite_Icc (-H) H
    have one (a b : ℤ) :
        ∀ᶠ k : ℕ in atTop, ‖(a : ℚ_[p]) + b*y‖ ≤ ‖(p : ℚ_[p])‖^k → a = 0 ∧ b = 0 := by
      by_cases he : (a : ℚ_[p]) + b*y = 0
      · exact Eventually.of_forall (fun _ _ => hn a b he)
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one
      exact (ht.eventually_lt_const (norm_pos_iff.mpr he)).mono
        (fun _ hlt hle => (not_le_of_gt hlt hle).elim)
    have hall : ∀ᶠ k : ℕ in atTop, ∀ a ∈ Set.Icc (-H) H, ∀ b ∈ Set.Icc (-H) H,
        ‖(a : ℚ_[p]) + b*y‖ ≤ ‖(p : ℚ_[p])‖^k → a = 0 ∧ b = 0 :=
      hfin.eventually_all.mpr fun a _ => hfin.eventually_all.mpr fun b _ => one a b
    exact hall.mono fun _ h a b ha hb => h a (abs_le.mp ha) b (abs_le.mp hb)
  · rintro he ⟨q,rfl⟩
    have hd : (q.den : ℚ_[p]) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hz : ((-q.num : ℤ) : ℚ_[p]) + (q.den:ℤ) * (q:ℚ_[p]) = 0 := by
      rw [Int.cast_neg, Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ hd, neg_add_cancel]
    obtain ⟨k,hk⟩ := (he (max |(-q.num : ℤ)| |(q.den:ℤ)|)).exists
    have hb := (hk _ _ (le_max_left _ _) (le_max_right _ _)
      (by rw [hz, norm_zero]; positivity)).2
    exact q.den_ne_zero (by exact_mod_cast hb)

end ArtinHasse
