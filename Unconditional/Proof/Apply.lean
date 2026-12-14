import Proof.Select
import ArtinHasse.Denominator

noncomputable section
namespace ArtinHasse
variable {p : ℕ} [hp : Fact p.Prime]

lemma ordinary_sum {x : ℚ_[p]} (hx : ‖x‖ ≤ ‖(p:ℚ_[p])‖^2) :
    HasSum (fun n : ℕ => x^n / (n.factorial:ℚ_[p])) (pExp x) := by
  obtain ⟨y,hy,rfl⟩ := small_form hx
  obtain ⟨B,hB,_⟩ := lift_correction p
  have h := (abs_summable hy B).of_norm
  rw [hB] at h
  unfold pExp
  apply Summable.hasSum
  exact h.congr (fun i => by
    rw [correction, PowerSeries.coeff_mk, div_mul_eq_mul_div, mul_pow, mul_comm])

lemma makeLogData {w : ℚ_[p]} {R : ℚ}
    (hw : ‖w‖ ≤ ‖(p:ℚ_[p])‖^2) (he : (R:ℚ_[p]) = pExp w) :
    RidoutPadic.LogData p R w 2 := by
  refine ⟨?_,?_,?_⟩
  · have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    push_cast
    linarith
  · rw [zpow_neg,zpow_natCast, ← inv_pow]
    rwa [Padic.norm_p] at hw
  · intro m
    rw [he,← (local_inverse hw).2.2 m]
    exact ordinary_sum ((nat_mul_small m w).trans hw)

theorem power_relative (inter : AHProof.MinorSupply) {z : ℚ_[p]}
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
  obtain ⟨N,hN⟩ := AHProof.integer_estimate inter p (q^2) w 2
    (sq_pos_of_ne_zero hq0) hq1 (makeLogData hw he)
  refine ⟨N, fun A hA => ?_⟩
  have h := hN (t*A) (hA.trans_le (Nat.le_mul_of_pos_left _ ht))
  rw [Nat.cast_mul t A, Nat.cast_mul t A, mul_pow, show w = (t:ℚ_[p])*z from rfl,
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

theorem no_rat_relative (inter : AHProof.MinorSupply) {k : ℕ} (hk : 0 < k) :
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
  obtain ⟨N,hN⟩ := power_relative inter hz (scaled_ell_ne_zero p) hk he
  have hδ : 0 < ((2*k:ℕ):ℝ)⁻¹ ^ 2 := by positivity
  obtain ⟨C,hC⟩ := exists_pow_lt_of_lt_one hδ (Padic.norm_p_lt_one (p:=p))
  obtain ⟨A,hA,hlt⟩ := scaled_ell_approximations p C N
  exact (hN A hA).not_gt (hlt.trans hC)


theorem rational_zpow_relative (inter : AHProof.MinorSupply) (n : ℤ) :
    (∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) ^ n) ↔ n = 0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases n with
    | ofNat k =>
      by_cases hk : k = 0
      · simp [hk]
      exfalso
      apply no_rat_relative (p:=p) inter (Nat.pos_of_ne_zero hk)
      exact ⟨q,by simpa using hq⟩
    | negSucc k =>
      exfalso
      apply no_rat_relative (p:=p) inter (Nat.succ_pos k)
      refine ⟨q⁻¹,?_⟩
      rw [Rat.cast_inv,hq,zpow_negSucc,inv_inv]
  · rintro rfl
    exact ⟨1,by simp⟩
end ArtinHasse
