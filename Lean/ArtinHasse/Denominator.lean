module
public import ArtinHasse.LocalLog
public import ArtinHasse.TwoPlaces

@[expose] public section
noncomputable section
namespace ArtinHasse

variable {p : ℕ} [hp : Fact p.Prime]

/-- The one-prime, empty-D, positive principal-unit case of Theorem 3
of aiXiv 2612.02326 (release 3), equation (12). This proposition is an external
input. Both local errors are clamped at 1. The factor b/B is essential. -/
def AdelicDenominator (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a : ℚ, 0 < a → a ≠ 1 → ‖(a : ℚ_[p]) - 1‖ < 1 →
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ u b : ℕ, 0 < b → Nat.Coprime u b → H₀ ≤ max u b →
    let B : ℝ := (max u b : ℕ)
    B ^ (-(2+ε)) <
      ((b:ℝ) / B) * min 1 |Real.log (a:ℝ) - (u:ℝ)/b| *
        min 1 ‖unitLog (a:ℚ_[p]) - (u:ℚ_[p])/b‖

/-- A fixed exponent of 2 is sufficient here. Even at p=2, the
integer estimate follows by taking ε = 1 in the projective inequality. -/
def IntegerLogEstimate (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a : ℚ, 0 < a → a ≠ 1 → ‖(a : ℚ_[p]) - 1‖ < 1 →
  ∃ N : ℕ, ∀ A : ℕ, N < A → 1 ≤ ‖unitLog (a:ℚ_[p]) - A‖ * (A:ℝ)^2

theorem integer_log_estimate (ad : AdelicDenominator p) : IntegerLogEstimate p := by
  intro a ha ha1 hu
  obtain ⟨H,hH⟩ := ad a ha ha1 hu 1 one_pos
  refine ⟨H, fun A hA => ?_⟩
  have ha' : 1 ≤ A := by omega
  have hpos : 0 < (A:ℝ) := by exact_mod_cast ha'
  have hh := hH A 1 one_pos (Nat.coprime_one_right _) (by omega)
  dsimp only at hh
  rw [max_eq_left ha', Nat.cast_one,Nat.cast_one,div_one,div_one,
    show (2:ℝ)+1 = ((3:ℕ):ℝ) by norm_num,Real.rpow_neg hpos.le,Real.rpow_natCast] at hh
  have hr : ((A:ℝ)^3)⁻¹ < 1/(A:ℝ) * ‖unitLog (a:ℚ_[p]) - A‖ := by
    apply hh.trans_le
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
      (min_le_right _ _) (by positivity) (by positivity)
  rw [← one_div,div_mul_eq_mul_div,one_mul,div_lt_div_iff₀ (by positivity) hpos] at hr
  apply le_of_lt
  apply lt_of_mul_lt_mul_right _ hpos.le
  convert hr using 1
  ring

lemma nat_mul_small (k : ℕ) (z : ℚ_[p]) : ‖(k:ℚ_[p])*z‖ ≤ ‖z‖ := by
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  simpa using (Padic.norm_int_le_one (p:=p) (k:ℤ))

/-- An explicit form of the estimate needed in Section 11. It suffices
that some positive integral power of the exponential is rational. -/
theorem power_log_estimate_ne (il : IntegerLogEstimate p) {z : ℚ_[p]}
    (hz : ‖z‖ ≤ ‖(p:ℚ_[p])‖^2) (hne : z ≠ 0) {k : ℕ} (hk : 0 < k)
    {q : ℚ} (hq : (q:ℚ_[p]) = (pExp z)^k) :
    ∃ N : ℕ, ∀ A : ℕ, N < A →
      ((2*k:ℕ):ℝ)⁻¹ ^ 2 ≤ ‖z - A‖ * (A:ℝ)^p := by
  let t := 2*k
  have ht : 0 < t := Nat.mul_pos (by decide) hk
  let w := (t : ℚ_[p])*z
  have hw : ‖w‖ ≤ ‖(p:ℚ_[p])‖^2 := (nat_mul_small t z).trans hz
  have hw0 : w ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') hne
  have he : ((q^2:ℚ) : ℚ_[p]) = pExp w := by
    unfold w t
    rw [Rat.cast_pow,hq,(local_inverse hz).2.2,← pow_mul,Nat.mul_comm]
  have hunit : ‖((q^2:ℚ) : ℚ_[p]) - 1‖ < 1 := by
    rw [he]
    exact (local_inverse hw).1
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hunit
  have hlog : unitLog ((q^2:ℚ) : ℚ_[p]) = w := by
    rw [he]
    exact (local_inverse hw).2.1
  have hq1 : q^2 ≠ 1 := by
    intro h
    rw [h,Rat.cast_one,unitLog_one] at hlog
    exact hw0 hlog.symm
  obtain ⟨N,hN⟩ := il (q^2) (sq_pos_of_ne_zero hq0) hq1 hunit
  refine ⟨N, fun A hA => ?_⟩
  have h := hN (t*A) (hA.trans_le (Nat.le_mul_of_pos_left _ ht))
  rw [hlog, Nat.cast_mul t A, Nat.cast_mul t A, mul_pow, show w = (t:ℚ_[p])*z from rfl,
    ← mul_sub] at h
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hA' : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have h2 := h.trans (mul_le_mul_of_nonneg_right (nat_mul_small t (z - (A:ℚ_[p]))) (by positivity))
  change (t:ℝ)⁻¹ ^ 2 ≤ _
  rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ‖z - (A:ℚ_[p])‖ * ((t:ℝ)^2 * (A:ℝ)^2) := h2
    _ ≤ ‖z - (A:ℚ_[p])‖ * ((t:ℝ)^2 * (A:ℝ)^p) := by
      gcongr
      exact hp.out.two_le
    _ = _ := by ring

theorem power_log_estimate (il : IntegerLogEstimate p) {z : ℚ_[p]}
    (hz : ‖z‖ ≤ ‖(p:ℚ_[p])‖^2) {k : ℕ} (hk : 0 < k)
    {q : ℚ} (hq : (q:ℚ_[p]) = (pExp z)^k) :
    ∃ N : ℕ, ∀ A : ℕ, N < A →
      ((2*k:ℕ):ℝ)⁻¹ ^ 2 ≤ ‖z - A‖ * (A:ℝ)^p := by
  by_cases h : z = 0
  · subst z
    refine ⟨0,fun A hA => ?_⟩
    rw [zero_sub,norm_neg]
    have hpA : 0 < (A:ℝ) := by exact_mod_cast hA
    have ht : (1:ℝ) ≤ ((2*k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*k by omega)
    have hl : ((2*k:ℕ):ℝ)⁻¹ ^ 2 ≤ 1 := by
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
    have hprod := Rank.product_lower p (n:=(A:ℤ)) (by omega)
    rw [Real.norm_eq_abs, Int.cast_natCast,Int.cast_natCast,abs_of_pos hpA,mul_comm] at hprod
    apply hl.trans (hprod.trans _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ A by exact_mod_cast hA)
      (show 1 ≤ p from hp.out.pos)
  · exact power_log_estimate_ne il hz h hk hq

lemma scaled_ell_ne_zero (p : ℕ) [hp : Fact p.Prime] : (p:ℚ_[p])*ell p ≠ 0 := by
  apply mul_ne_zero (by exact_mod_cast hp.out.ne_zero)
  have h := ell_gap (p:=p) (Polynomial.X : Polynomial ℤ) Polynomial.X_ne_zero
    (by rw [Polynomial.natDegree_X]; exact hp.out.pos)
  rwa [Polynomial.aeval_X] at h

/-- This inference needs only the unweighted integer case for rational
principal units. It works uniformly for p = 2 and odd primes. -/
theorem no_rational_power (il : IntegerLogEstimate p) {k : ℕ} (hk : 0 < k) :
    ¬∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) ^ k := by
  rintro ⟨q,hq⟩
  let z := (p:ℚ_[p]) * ell p
  have hz : ‖z‖ ≤ ‖(p:ℚ_[p])‖^2 := by
    unfold z
    rw [norm_mul,sq]
    exact mul_le_mul_of_nonneg_left (ell_bound p) (norm_nonneg _)
  have he : ((q^p:ℚ) : ℚ_[p]) = pExp z ^ k := by
    unfold z
    rw [Rat.cast_pow,hq,scaled_ell_exp,pow_right_comm]
  obtain ⟨N,hN⟩ := power_log_estimate il hz hk he
  have hδ : 0 < ((2*k:ℕ):ℝ)⁻¹ ^ 2 := by positivity
  obtain ⟨C,hC⟩ := exists_pow_lt_of_lt_one hδ (Padic.norm_p_lt_one (p:=p))
  obtain ⟨A,hA,hlt⟩ := scaled_ell_approximations p C N
  exact (hN A hA).not_gt (hlt.trans hC)

/-- Conditional only on the indicated specialization of equation (12)
of the external adelic denominator preprint. -/
theorem powers_irrational_of_adelic (ad : AdelicDenominator p) {k : ℕ} (hk : 0 < k) :
    ¬∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) ^ k :=
  no_rational_power (integer_log_estimate ad) hk

theorem E_irrational_of_adelic (ad : AdelicDenominator p) :
    ¬∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) := by
  simpa only [pow_one] using powers_irrational_of_adelic ad (k:=1) one_pos


/-- A positive power being rational is equivalent to a nonzero integral
power being rational. Include the negative exponents by inversion. -/
theorem rational_zpow_of_integer (il : IntegerLogEstimate p) (n : ℤ) :
    (∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) ^ n) ↔ n = 0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases n with
    | ofNat k =>
      by_cases hk : k = 0
      · simp [hk]
      exfalso
      apply no_rational_power il (Nat.pos_of_ne_zero hk)
      exact ⟨q,by simpa using hq⟩
    | negSucc k =>
      exfalso
      apply no_rational_power il (Nat.succ_pos k)
      refine ⟨q⁻¹,?_⟩
      rw [Rat.cast_inv,hq,zpow_negSucc,inv_inv]
  · rintro rfl
    exact ⟨1,by simp⟩

theorem rational_zpow_iff (ad : AdelicDenominator p) (n : ℤ) :
    (∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) ^ n) ↔ n = 0 :=
  rational_zpow_of_integer (integer_log_estimate ad) n

end ArtinHasse
