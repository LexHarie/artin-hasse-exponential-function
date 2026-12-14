module
public import ArtinHasse.Composition
public import ArtinHasse.Isometry
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.Minpoly.Finite

@[expose] public section
noncomputable section
namespace ArtinHasse
variable {p : ℕ} [hp : Fact p.Prime]

/-- The integer partial sums through index m. -/
def partialL (p m : ℕ) := ∑ j ∈ Finset.range (m+1), p^(p^j-j)

omit hp in
lemma partialL_succ (m : ℕ) :
    partialL p (m+1) = partialL p m + p^(p^(m+1)-(m+1)) := Finset.sum_range_succ _ _

lemma partialL_strict : StrictMono (partialL p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [partialL_succ]
  exact Nat.lt_add_of_pos_right (pow_pos hp.out.pos _)

lemma index_mono : Monotone (fun j : ℕ => p^j-j) := by
  apply monotone_nat_of_le_succ
  intro j
  have h : p^j*2 ≤ p^(j+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp.out.two_le
  have := pow_pos hp.out.pos j
  omega

lemma partialL_le (m : ℕ) : partialL p m ≤ 2*p^(p^m-m) := by
  induction m with
  | zero => simp [partialL]; omega
  | succ m ih =>
    rw [partialL_succ, two_mul]
    apply Nat.add_le_add_right
    rcases m with _ | m
    · have h := Nat.pow_le_pow_right hp.out.pos (index_mono (p:=p) (Nat.zero_le 1))
      simpa [partialL] using h
    apply ih.trans
    have h : p^(m+1)*2 ≤ p^(m+1+1) := by rw [pow_succ _ (m+1)]; exact Nat.mul_le_mul_left _ hp.out.two_le
    have h2 : 2 ≤ p^(m+1) := hp.out.two_le.trans (le_self_pow₀ hp.out.pos (by omega))
    have ht : m+1 < p^(m+1) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le _)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hp.out.two_le).trans (by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hp.out.pos (by omega))

/-- The gain from the linear term in the exponents persists at degree p. -/
lemma index_gap {C m : ℕ} (hm : C+2*p+1 < m) :
    C + (p^m-m+2)*p < p^(m+1)-(m+1) := by
  have ht : m < p^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le _)
  have h := Nat.mul_le_mul_left m hp.out.two_le
  have h' := Nat.mul_le_mul_right p ht.le
  rw [pow_succ, Nat.add_mul, Nat.sub_mul]
  omega

open PowerSeries in
lemma ell_series : HasSum (fun j : ℕ => (p:ℚ_[p])^(p^j-j)) (ell p) := by
  classical
  have hi : Function.Injective (fun j : ℕ => p^j) := (pow_right_strictMono₀ hp.out.one_lt).injective
  have hh := log_power_sum (p:=p) (x:=(p:ℚ_[p])) rfl 1
  rw [pow_one] at hh
  have hb := hh.of_norm.comp_injective hi
  simp only [Function.comp_def, logTerm] at hb
  unfold ell value
  rw [← hi.tsum_eq]
  · simp_rw [logTerm]; exact hb.hasSum
  intro n hn
  by_contra h
  exact hn (by dsimp only; rw [logAH, coeff_mk,lacunary,coeff_mk,
    ite_eq_right (show ¬∃ j : ℕ, p^j=n from h),zero_div,zero_mul])

theorem ell_error (m : ℕ) :
    ‖ell p - (partialL p m:ℚ_[p])‖ ≤ ‖(p:ℚ_[p])‖^(p^(m+1)-(m+1)) := by
  have hh := (ell_series (p:=p)).summable.sum_add_tsum_nat_add (m+1)
  rw [ell_series.tsum_eq] at hh
  rw [← hh, partialL, Nat.cast_sum]
  simp only [Nat.cast_pow, add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro j
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (index_mono (Nat.le_add_left _ _))

open Polynomial

lemma int_poly_estimate (P : Polynomial ℤ) {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖aeval x P - aeval y P‖ ≤ ‖x-y‖ := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (Padic.nonarchimedean _ _).trans (max_le ha hb)
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one a)).trans ?_
    cases n with
    | zero => simp
    | succ n => simpa using power_estimate hx hy n

theorem eval_dvd {P : Polynomial ℤ} (h : aeval (ell p) P = 0) (m : ℕ) :
    (p:ℤ)^(p^(m+1)-(m+1)) ∣ P.eval (partialL p m : ℤ) := by
  have hn : ‖(partialL p m : ℚ_[p])‖ ≤ 1 := by
    simpa using (Padic.norm_int_le_one (p:=p) (partialL p m))
  have hv := (int_poly_estimate P ((ell_bound p).trans Padic.norm_p_lt_one.le) hn).trans (ell_error m)
  have he := aeval_algebraMap_apply ℚ_[p] (partialL p m:ℤ) P
  change aeval ((partialL p m : ℤ) : ℚ_[p]) P = ((P.eval (partialL p m : ℤ) : ℤ) : ℚ_[p]) at he
  rw [Int.cast_natCast] at he
  rw [h, he, zero_sub, norm_neg, ← norm_pow, Padic.norm_p_pow] at hv
  exact (Padic.norm_int_le_pow_iff_dvd _ _).mp hv

lemma eval_growth (P : Polynomial ℤ) (hd : P.natDegree ≤ p) (m : ℕ) :
    |P.eval (partialL p m : ℤ)| ≤ (∑ i ∈ P.support, |P.coeff i|) * (p:ℤ)^((p^m-m+2)*p) := by
  rw [eval_eq_sum, sum_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg _), pow_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hh : partialL p m ≤ p^(p^m-m+2) := by
    apply (partialL_le m).trans
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hp.out.two_le.trans (le_self_pow₀ hp.out.pos (by decide)))
  have hi' := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hd
  exact_mod_cast (Nat.pow_le_pow_left hh i).trans (Nat.pow_le_pow_right (pow_pos hp.out.pos _) hi')

/-- No equation over the integers of degree at most p, including the endpoint. -/
theorem ell_gap (P : Polynomial ℤ) (hne : P ≠ 0) (hd : P.natDegree ≤ p) :
    aeval (ell p) P ≠ 0 := by
  intro h
  obtain ⟨b,hb⟩ := P.roots.toFinset.finite_toSet.bddAbove
  let N := ∑ i ∈ P.support, |P.coeff i|
  let m := N.natAbs+2*p+2+b.natAbs
  have hN : N ≤ (p:ℤ)^N.natAbs := by
    have ht : N.natAbs < p^N.natAbs := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le _)
    exact Int.le_natAbs.trans (by exact_mod_cast ht.le)
  have hp1 : 1 < (p:ℤ) := by exact_mod_cast hp.out.one_lt
  have he : |P.eval (partialL p m : ℤ)| < (p:ℤ)^(p^(m+1)-(m+1)) := by
    apply (eval_growth P hd m).trans_lt
    apply (mul_le_mul_of_nonneg_right hN (by positivity)).trans_lt
    rw [← pow_add]
    exact pow_lt_pow_right₀ hp1 (index_gap (by unfold m; omega))
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (eval_dvd h m) (by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos (pow_pos (by omega : (0:ℤ)<p) _)]
    exact he)
  have hle : (partialL p m : ℤ) ≤ b :=
    hb (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hz))
  have hs : m ≤ partialL p m := partialL_strict.id_le _
  have hmb : b.natAbs < m := by unfold m; omega
  omega

theorem ell_not_mem (F : IntermediateField ℚ ℚ_[p]) [FiniteDimensional ℚ F]
    (hd : Module.finrank ℚ F ≤ p) : ell p ∉ F := by
  intro h
  let a : F := ⟨ell p,h⟩
  let P := minpoly ℚ a
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have hQ : Q ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp
    (minpoly.ne_zero (IsIntegral.of_finite ℚ a))
  have hdeg : Q.natDegree ≤ p := by
    have hs := IsLocalization.integerNormalization_support (nonZeroDivisors ℤ) P
      (natDegree_mem_support_of_nonzero hQ)
    exact (le_natDegree_of_ne_zero (mem_support_iff.mp hs)).trans ((minpoly.natDegree_le a).trans hd)
  apply ell_gap Q hQ hdeg
  apply IsLocalization.integerNormalization_aeval_eq_zero
  change aeval (F.val a) (minpoly ℚ a) = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

end ArtinHasse
