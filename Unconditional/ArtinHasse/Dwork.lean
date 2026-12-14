module

public import ArtinHasse.Series
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-! Integrality in the p-adic field. Dwork's criterion is expressed
using a multiplier with constant coefficient one and reduction one. -/
noncomputable section
namespace ArtinHasse
open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]

abbrev inc (p : ℕ) [Fact p.Prime] := algebraMap ℤ_[p] ℚ_[p]
abbrev red (p : ℕ) [Fact p.Prime] := (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma red_zero_iff (x : ℤ_[p]) : red p x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, red, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]

lemma factorial_bound {n : ℕ} (hn : 0 < n) : padicValNat p n.factorial < n :=
  padicValNat_factorial_lt_of_ne_zero p hn.ne'

lemma correction_small {n : ℕ} (hn : 0 < n) :
    ‖coeff (R := ℚ_[p]) n (correction ℚ_[p] p)‖ < 1 := by
  have hfact : (n.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hreal : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [correction, coeff_mk, norm_div, div_lt_one (norm_pos_iff.mpr hfact),
    norm_pow, norm_neg, ← norm_pow, Padic.norm_p_pow,
    Padic.norm_eq_zpow_neg_valuation hfact, Padic.valuation_natCast]
  apply zpow_lt_zpow_right₀ hreal
  have h := factorial_bound (p := p) hn
  omega

lemma lift_correction (p : ℕ) [Fact p.Prime] :
    ∃ G : PowerSeries ℤ_[p], map (inc p) G = correction ℚ_[p] p ∧ map (red p) G = 1 := by
  let g : ℕ → ℤ_[p] := fun n => ⟨coeff (R := ℚ_[p]) n (correction ℚ_[p] p), by
    by_cases hn : n = 0
    · rw [hn, coeff_zero_eq_constantCoeff_apply, correction_zero]
      exact PadicInt.norm_le_one (1:ℤ_[p])
    · exact (correction_small (Nat.pos_of_ne_zero hn)).le⟩
  refine ⟨mk g, ?_, ?_⟩
  · ext n
    rw [coeff_map, coeff_mk]
    rfl
  · ext n
    rw [coeff_map, coeff_mk, coeff_one]
    split
    · subst n
      have hz : g 0 = 1 := by
        apply PadicInt.ext
        change coeff (R := ℚ_[p]) 0 (correction ℚ_[p] p) = _
        rw [coeff_zero_eq_constantCoeff_apply, correction_zero, PadicInt.coe_one]
      rw [hz, map_one]
    · rename_i h
      rw [red_zero_iff, ← PadicInt.norm_lt_one_iff_dvd]
      exact correction_small (p:=p) (Nat.pos_of_ne_zero h)

/-- Freshman's dream for series, obtained by applying the polynomial identity
to the degree-n truncation. -/
theorem frobenius_series (F : PowerSeries (ZMod p)) : F^p = dilate p F := by
  ext n
  have h : ∀ x : ZMod p, frobenius (ZMod p) p x = x := by
    intro x
    rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have he : coeff (R := (ZMod p)) n (F^p) =
      ((trunc (n+1) F)^p).coeff n := by
    rw [← Polynomial.coeff_coe, Polynomial.coe_pow, ← coeff_coe_trunc_of_lt
      (f := (trunc (n+1) F : PowerSeries (ZMod p))^p) n.lt_succ_self,
      trunc_trunc_pow, coeff_coe_trunc_of_lt n.lt_succ_self]
  rw [he, ← Polynomial.map_frobenius_expand p, Polynomial.coeff_map, h,
    Polynomial.coeff_expand hp.out.pos, coeff_trunc,
    ite_eq_left (Nat.lt_succ_of_le (Nat.div_le_self n p)), dilate_coeff]

/-- Remove the unknown coefficient before reducing modulo p. -/
lemma linear_term {K : Type*} [Field K] (A B G : PowerSeries K) (n k : ℕ)
    (ha : constantCoeff (R := K) A = 1) (hb : constantCoeff (R := K) B = 1)
    (hg : constantCoeff (R := K) G = 1)
    (h : ∀ i < n, coeff (R := K) i A = coeff (R := K) i B) :
    coeff (R := K) n (A^k*G) - coeff (R := K) n (B^k*G) =
      (coeff (R := K) n A - coeff (R := K) n B) * (k : K) := by
  have hl : ∀ i < n, coeff (R := K) i (A-B) = 0 := by
    intro i hi
    rw [map_sub, h i hi, sub_self]
  rw [← map_sub, ← sub_mul, ← geom_sum₂_mul,
    mul_comm _ (A-B), mul_assoc, mul_leading _ _ hl]
  simp [map_sum, ha, hb, hg]

/-- Dwork's integrality implication, for an arbitrary series over Q_p. -/
theorem dwork (F : PowerSeries ℚ_[p]) (G : PowerSeries ℤ_[p])
    (h0 : constantCoeff (R := ℚ_[p]) F = 1) (hg : constantCoeff (R := ℚ_[p]) (map (inc p) G) = 1)
    (hred : map (red p) G = 1) (he : dilate p F = F^p * map (inc p) G) :
    ∃ Z : PowerSeries ℤ_[p], map (inc p) Z = F := by
  have all : ∀ n, ∃ z : ℤ_[p], inc p z = coeff (R := ℚ_[p]) n F := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · exact ⟨1, by rw [hn, coeff_zero_eq_constantCoeff_apply, h0, map_one]⟩
      have hn' := Nat.pos_of_ne_zero hn
      let B : PowerSeries ℤ_[p] :=
        mk fun i => if h : i < n then (ih i h).choose else 0
      have low (i : ℕ) (hi : i < n) :
          coeff (R := ℚ_[p]) i F = coeff (R := ℚ_[p]) i (map (inc p) B) := by
        rw [coeff_map, coeff_mk, dite_eq_left hi]
        exact (ih i hi).choose_spec.symm
      have b0 : constantCoeff (R := ℚ_[p]) (map (inc p) B) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, ← low 0 hn', coeff_zero_eq_constantCoeff_apply, h0]
      have bn : coeff (R := ℚ_[p]) n (map (inc p) B) = 0 := by
        rw [coeff_map, coeff_mk, dite_eq_right (lt_irrefl n), map_zero]
      let z : ℤ_[p] := if p ∣ n then coeff (R := ℤ_[p]) (n/p) B else 0
      have hz : coeff (R := ℚ_[p]) n (dilate p F) = inc p z := by
        rw [dilate_coeff, low (n/p) (Nat.div_lt_self hn' hp.out.one_lt), coeff_map]
        simp [z, apply_ite (inc p)]
      have hmod : red p (z - coeff (R := ℤ_[p]) n (B^p*G)) = 0 := by
        rw [map_sub, ← coeff_map, map_mul, hred, mul_one, map_pow, frobenius_series,
          dilate_coeff, coeff_map]
        simp [z, apply_ite (red p)]
      obtain ⟨c, hc⟩ := (red_zero_iff _).mp hmod
      have ht := linear_term F (map (inc p) B) (map (inc p) G) n p h0 b0 hg low
      rw [← he, hz, bn, sub_zero, ← map_pow, ← map_mul, coeff_map, ← map_sub, hc,
        map_mul, map_natCast, mul_comm (p : ℚ_[p])] at ht
      exact ⟨c, mul_right_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p:ℚ_[p]) ≠ 0) ht⟩
  choose a ha using all
  refine ⟨mk a, ?_⟩
  ext n
  rw [coeff_map, coeff_mk, ha]

/-- Full Dieudonné–Dwork criterion in multiplicative form. -/
theorem dwork_iff (F : PowerSeries ℚ_[p]) (h0 : constantCoeff (R := ℚ_[p]) F = 1) :
    (∃ Z : PowerSeries ℤ_[p], map (inc p) Z = F) ↔
    ∃ G : PowerSeries ℤ_[p], constantCoeff (R := ℤ_[p]) G = 1 ∧ map (red p) G = 1 ∧
      dilate p F = F^p * map (inc p) G := by
  constructor
  · rintro ⟨Z,rfl⟩
    have hz : constantCoeff (R := ℤ_[p]) Z = 1 := by
      apply PadicInt.ext
      change inc p _ = inc p 1
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_map, coeff_zero_eq_constantCoeff_apply,
          h0, map_one]
    let B : PowerSeries ℤ_[p] :=
      mk fun n => if p ∣ n then coeff (R := ℤ_[p]) (n/p) Z else 0
    have hb {K : Type} [Field K] (f : ℤ_[p] →+* K) :
        map f B = dilate p (map f Z) := by
      ext n
      simp [B, coeff_map, dilate_coeff, apply_ite f]
    have hb0 : constantCoeff (R := ℤ_[p]) B = 1 := by
      unfold B
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk,
        ite_eq_left (dvd_zero _), Nat.zero_div, coeff_zero_eq_constantCoeff_apply, hz]
    have hu : IsUnit (Z^p) := isUnit_iff_constantCoeff.mpr (by simp [hz])
    obtain ⟨V,hv⟩ := hu.exists_right_inv
    have he : Z^p * (V * B) = B := by rw [← mul_assoc, hv, one_mul]
    refine ⟨V*B, ?_, ?_, ?_⟩
    · have hc := congrArg (constantCoeff (R := ℤ_[p])) he
      rw [map_mul, map_pow, hz, one_pow, one_mul, hb0] at hc
      exact hc
    · apply (hu.map (map (red p))).mul_right_inj.mp
      rw [← map_mul, he, hb, ← frobenius_series, map_pow, mul_one]
    · rw [← hb, ← map_pow, ← map_mul, he]
  · rintro ⟨G,hg,hr,he⟩
    exact dwork F G h0 (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hg, map_one]) hr he

/-- Full integrality of the series defined by the Artin--Hasse recurrence. -/
theorem AH_integral (p : ℕ) [h : Fact p.Prime] :
    ∃ Z : PowerSeries ℤ_[p], map (inc p) Z = AH ℚ_[p] p := by
  obtain ⟨G, hg, hr⟩ := lift_correction p
  apply dwork _ G AH_zero _ hr
  · rw [hg, AH_functional h.out.two_le]
  · rw [hg, correction_zero]

end ArtinHasse
