module
public import ArtinHasse.LocalLog
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace ArtinHasse.Rank
variable {K : Type} [NormedField K] {m : ℕ}

lemma product_lower (p : ℕ) [hp : Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    1 ≤ ‖(n:ℝ)‖ * ‖(n:ℚ_[p])‖ := by
  have hn' : (n:ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_eq_abs,Padic.norm_eq_zpow_neg_valuation hn',Padic.valuation_intCast,
    zpow_neg,zpow_natCast, ← div_eq_mul_inv]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [one_le_div (by positivity)]
  have hd : (p:ℤ)^padicValInt p n ∣ n := padicValInt_dvd n
  exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)

end ArtinHasse.Rank
