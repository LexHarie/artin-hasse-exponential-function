module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The logarithmic-derivative argument in the section on functional transcendence.
The coefficient field is arbitrary. The series S below has ones exactly at powers of p.
The hypothesis on F is an identity of formal series, with no analytic evaluation. -/
noncomputable section
open PowerSeries
namespace ArtinHasse

variable {K : Type*} [Field K] {p : ℕ}

/-- A fraction at the origin, with a denominator invertible as a series. -/
def RationalAtZero (F : PowerSeries K) : Prop :=
  ∃ P Q : Polynomial K, Q.coeff 0 ≠ 0 ∧ (Q : PowerSeries K) * F = (P : PowerSeries K)

/-- The series x + x^p + x^(p²) + ... for p ≥ 2. -/
def lacunary (K : Type*) [CommRing K] (p : ℕ) : PowerSeries K := by
  classical
  exact mk fun n => if ∃ j : ℕ, p^j = n then 1 else 0

lemma coeff_power (p j : ℕ) : coeff (R := K) (p^j) (lacunary K p) = 1 := by
  classical
  rw [lacunary, coeff_mk, ite_eq_left ⟨j, rfl⟩]

lemma coeff_gap (hp : 2 ≤ p) {k n : ℕ} (hl : p^k < n) (hr : n < p^(k+1)) :
    coeff (R := K) n (lacunary K p) = 0 := by
  classical
  rw [lacunary, coeff_mk, ite_eq_right]
  rintro ⟨j, rfl⟩
  rcases le_or_gt j k with h | h
  · exact not_le_of_gt hl (Nat.pow_le_pow_right (by omega) h)
  · exact not_le_of_gt hr (Nat.pow_le_pow_right (by omega) h)

/-- At the right endpoint of a long gap only the constant term of Q contributes. -/
lemma isolate (hp : 2 ≤ p) (Q : Polynomial K) (k : ℕ) (hk : Q.natDegree ≤ k) :
    coeff (R := K) (p^(k+1)) ((Q : PowerSeries K) * lacunary K p) = Q.coeff 0 := by
  have big : k < p^k := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp k)
  have sep : p^k * 2 ≤ p^(k+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hp
  rw [coeff_mul, Finset.sum_eq_single_of_mem (0,p^(k+1)) (by simp)]
  · simp only [Polynomial.coeff_coe, coeff_power, mul_one]
  · rintro ⟨i,j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    change i + j = p^(k+1) at hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext rfl (by simpa using hij))
    change coeff (R := K) i (Q : PowerSeries K) * coeff (R := K) j (lacunary K p) = 0
    rw [Polynomial.coeff_coe]
    by_cases h : Q.natDegree < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]
    · rw [coeff_gap hp (k := k) (by omega) (by omega), mul_zero]

theorem lacunary_not_rational (K : Type*) [Field K] (hp : 2 ≤ p) :
    ¬ RationalAtZero (lacunary K p) := by
  rintro ⟨P, Q, hq, he⟩
  let k := max P.natDegree Q.natDegree
  have deg : P.natDegree < p^(k+1) := by
    have h : k+1 < p^(k+1) :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp (k+1))
    exact lt_trans (Nat.lt_succ_of_le (le_max_left _ _)) h
  apply hq
  rw [← isolate hp Q k (le_max_right _ _), he, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt deg]

/-- The logarithmic-derivative step. This applies in positive characteristic too. -/
theorem solution_not_rational (hp : 2 ≤ p) (F : PowerSeries K)
    (h0 : constantCoeff (R := K) F = 1)
    (hlog : X * derivative (R := K) F = F * lacunary K p) :
    ¬ RationalAtZero F := by
  rintro ⟨P, Q, hq, he⟩
  have hP : P.coeff 0 ≠ 0 := by
    rw [← Polynomial.constantCoeff_coe, ← he, map_mul, h0, mul_one,
        Polynomial.constantCoeff_coe]
    exact hq
  apply lacunary_not_rational K hp
  refine ⟨Polynomial.X * (Q * Polynomial.derivative P - P * Polynomial.derivative Q),
    Q * P, ?_, ?_⟩
  · rw [← Polynomial.constantCoeff_coe, Polynomial.coe_mul, map_mul,
        Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe]
    exact mul_ne_zero hq hP
  · simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, ← derivative_coe]
    rw [← he, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    calc
      _ = (Q : PowerSeries K)^2 * (F * lacunary K p) := by ring
      _ = _ := by rw [← hlog]; ring

/-- Multiplication by a fixed polynomial encodes a constant-coefficient recurrence.
For every Q with nonzero constant term, QF still has arbitrarily late nonzero terms. -/
theorem no_eventual_recurrence (hp : 2 ≤ p) (F : PowerSeries K)
    (h0 : constantCoeff (R := K) F = 1) (hlog : X * derivative (R := K) F = F * lacunary K p)
    (Q : Polynomial K) (hq : Q.coeff 0 ≠ 0) (N : ℕ) :
    ∃ n ≥ N, coeff (R := K) n ((Q : PowerSeries K) * F) ≠ 0 := by
  by_contra! h
  apply solution_not_rational hp F h0 hlog
  refine ⟨trunc N ((Q : PowerSeries K) * F), Q, hq, ?_⟩
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · exact h n (by omega)

theorem arbitrarily_late_nonzero (hp : 2 ≤ p) (F : PowerSeries K)
    (h0 : constantCoeff (R := K) F = 1) (hlog : X * derivative (R := K) F = F * lacunary K p)
    (N : ℕ) : ∃ n ≥ N, coeff (R := K) n F ≠ 0 := by
  simpa using no_eventual_recurrence hp F h0 hlog 1 (by simp) N

end ArtinHasse
