module

public import ArtinHasse.Series

@[expose] public section

/-! Identify the normalized solution with the actual formal exponential
by finite truncation in each degree. No convergence assumption enters. -/
noncomputable section
namespace ArtinHasse
open PowerSeries
variable {K : Type*} [Field K] {L : PowerSeries K} {p : ℕ}

/-- The sum of L^i / i! for 0 ≤ i < m. -/
def partialExp (L : PowerSeries K) (m : ℕ) :=
  ∑ i ∈ Finset.range m, C (R := K) (i.factorial : K)⁻¹ * L^i

/-- For a series with zero constant term this is exp(L). -/
def formalExp (L : PowerSeries K) :=
  PowerSeries.mk fun n => coeff (R := K) n (partialExp L (n+1))

lemma partialExp_succ (L : PowerSeries K) (m : ℕ) :
    partialExp L (m+1) = partialExp L m + C (R := K) (m.factorial : K)⁻¹ * L^m :=
  Finset.sum_range_succ _ _

lemma exp_stable (h0 : constantCoeff (R := K) L = 0) {n m : ℕ} (hn : n < m) :
    coeff (R := K) n (partialExp L m) = coeff (R := K) n (formalExp L) := by
  rw [formalExp, coeff_mk]
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [partialExp_succ, map_add, ih, coeff_C_mul]
    obtain ⟨B,hB⟩ := X_dvd_iff.mpr h0
    rw [hB, mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero, add_zero]

variable [CharZero K]

lemma eul_term (L : PowerSeries K) (i : ℕ) :
    eul (C (R := K) ((i+1).factorial : K)⁻¹ * L^(i+1)) =
    C (R := K) (i.factorial : K)⁻¹ * L^i * eul L := by
  have hs : ((i+1 : ℕ) : K) ≠ 0 := by exact_mod_cast i.succ_ne_zero
  have he : (((i+1).factorial : K)⁻¹ * ((i+1:ℕ) : K)) = (i.factorial:K)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  rw [eul_mul]
  have hc (b : K) : eul (C (R := K) b) = 0 := by simp [eul]
  rw [hc, mul_zero, add_zero, eul, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
    Nat.add_sub_cancel, eul]
  calc
    _ = (C (R := K) ((i+1).factorial : K)⁻¹ * ((i+1:ℕ) : PowerSeries K)) * L^i * (X * derivative (R := K) L) := by ring
    _ = _ := by rw [← map_natCast (C (R := K)), ← map_mul, he]

lemma partialExp_eul (L : PowerSeries K) (m : ℕ) :
    eul (partialExp L (m+1)) = partialExp L m * eul L := by
  induction m with
  | zero => simp [partialExp, eul]
  | succ m ih =>
    have hadd (F G : PowerSeries K) : eul (F+G) = eul F + eul G := by
      rw [eul, map_add, mul_add]; rfl
    rw [partialExp_succ L (m+1), hadd, ih, eul_term, partialExp_succ, add_mul]

lemma formalExp_eul (h0 : constantCoeff (R := K) L = 0) :
    eul (formalExp L) = formalExp L * eul L := by
  ext n
  rw [eul_coeff, ← exp_stable h0 (show n < n+1+1 by omega), ← eul_coeff, partialExp_eul,
      coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  change i+j=n at hij
  dsimp only
  rw [exp_stable h0 (show i < n+1 by omega)]

/-- Coefficient 1/n at powers n = p^j and zero elsewhere. -/
def logAH (K : Type*) [Field K] (p : ℕ) :=
  PowerSeries.mk fun n => coeff (R := K) n (lacunary K p) / (n:K)

lemma logAH_eul (hp : 2 ≤ p) : eul (logAH K p) = lacunary K p := by
  ext n
  rw [eul_coeff, logAH, coeff_mk]
  by_cases hn : n = 0
  · rw [hn, coeff_zero_eq_constantCoeff_apply, lacunary_zero hp, zero_div, zero_mul]
  · rw [div_mul_cancel₀ _ (by exact_mod_cast hn)]

theorem AH_eq_formalExp (hp : 2 ≤ p) :
    AH K p = formalExp (logAH K p) := by
  apply unique_solution (lacunary_zero hp) _ (AH_eq hp)
  · rw [← logAH_eul hp]
    apply formalExp_eul
    rw [← coeff_zero_eq_constantCoeff_apply, logAH, coeff_mk, Nat.cast_zero, div_zero]
  · rw [AH_zero, ← coeff_zero_eq_constantCoeff_apply, formalExp, coeff_mk]
    simp [partialExp]

end ArtinHasse
