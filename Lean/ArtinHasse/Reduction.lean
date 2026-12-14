module

public import ArtinHasse.Dwork
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-! The reduction of E, its nonrationality, and convergence in complete
normed extensions of the p-adic field. -/
noncomputable section
namespace ArtinHasse
open PowerSeries Filter

lemma map_eul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : PowerSeries R) :
    map f (eul A) = eul (map f A) := by
  have hd : map f (derivative (R := R) A) = derivative (R := S) (map f A) := by
    ext n
    rw [coeff_map, coeff_derivative, coeff_derivative, coeff_map, map_mul,
      map_add, map_natCast, map_one]
  rw [eul, map_mul, map_X, hd]
  rfl

lemma map_lacunary {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) :
    map f (lacunary R p) = lacunary S p := by
  classical
  ext n
  simp only [coeff_map, lacunary, coeff_mk]
  split <;> simp

variable {p : ℕ} [hp : Fact p.Prime]

def integralAH (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] := (AH_integral p).choose

lemma lift_AH : map (inc p) (integralAH p) = AH ℚ_[p] p := (AH_integral p).choose_spec

def reducedAH (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) := map (red p) (integralAH p)

theorem reduced_zero : constantCoeff (R := (ZMod p)) (reducedAH p) = 1 := by
  have hz : constantCoeff (R := ℤ_[p]) (integralAH p) = 1 := by
    apply PadicInt.ext
    change inc p _ = inc p 1
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_map, lift_AH,
        coeff_zero_eq_constantCoeff_apply, AH_zero, map_one]
  rw [reducedAH, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, hz, map_one]

theorem reduced_eq :
    X * derivative (R := (ZMod p)) (reducedAH p) = reducedAH p * lacunary (ZMod p) p := by
  have hi : eul (integralAH p) = integralAH p * lacunary ℤ_[p] p := by
    apply map_injective (inc p) (fun _ _ h => PadicInt.ext h)
    rw [map_eul, lift_AH, map_mul, lift_AH, map_lacunary, AH_eq hp.out.two_le]
  change eul (map (red p) (integralAH p)) = _
  rw [← map_eul, hi, map_mul, map_lacunary]
  rfl

theorem reduced_not_rational : ¬ RationalAtZero (reducedAH p) :=
  solution_not_rational hp.out.two_le _ reduced_zero reduced_eq

theorem reduced_no_recurrence (Q : Polynomial (ZMod p)) (hq : Q.coeff 0 ≠ 0) (N : ℕ) :
    ∃ n ≥ N, coeff (R := (ZMod p)) n ((Q : PowerSeries (ZMod p)) * reducedAH p) ≠ 0 :=
  no_eventual_recurrence hp.out.two_le _ reduced_zero reduced_eq Q hq N

lemma norm_coeff_AH (n : ℕ) :
    ‖coeff (R := ℚ_[p]) n (AH ℚ_[p] p)‖ = ‖coeff (R := ℤ_[p]) n (integralAH p)‖ := by
  rw [← lift_AH, coeff_map]
  rfl

theorem unit_coefficients (N : ℕ) : ∃ n ≥ N, ‖coeff (R := ℚ_[p]) n (AH ℚ_[p] p)‖ = 1 := by
  obtain ⟨n,hn,h⟩ := arbitrarily_late_nonzero hp.out.two_le _ reduced_zero reduced_eq N
  rw [reducedAH, coeff_map, ne_eq, red_zero_iff, ← PadicInt.norm_lt_one_iff_dvd] at h
  exact ⟨n,hn,(norm_coeff_AH n).trans (le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt h))⟩

/-- Includes divergence at every point of the unit sphere. -/
theorem summable_AH_extension_iff (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (t : K) :
    Summable (fun n : ℕ => algebraMap ℚ_[p] K (coeff (R := ℚ_[p]) n (AH ℚ_[p] p)) * t^n) ↔ ‖t‖ < 1 := by
  constructor
  · intro hs
    have ht := hs.tendsto_atTop_zero.norm.eventually_lt_const (by simp : ‖(0 : K)‖ < (1:ℝ))
    obtain ⟨N,hN⟩ := eventually_atTop.mp ht
    obtain ⟨n,hn,hu⟩ := unit_coefficients (p := p) N
    have h := hN n hn
    rw [norm_mul, norm_algebraMap', hu, one_mul, norm_pow] at h
    by_contra! hbad
    exact (not_le_of_gt h) (one_le_pow₀ hbad)
  · intro ht
    apply Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg t) ht)
    intro n
    rw [norm_mul, norm_algebraMap', norm_pow, norm_coeff_AH]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

theorem summable_AH_iff (t : ℚ_[p]) :
    Summable (fun n : ℕ => coeff (R := ℚ_[p]) n (AH ℚ_[p] p) * t^n) ↔ ‖t‖ < 1 :=
  summable_AH_extension_iff p t

end ArtinHasse
