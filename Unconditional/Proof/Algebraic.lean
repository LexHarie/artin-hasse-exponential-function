import Proof.Apply
namespace ArtinHasse
variable (p : ℕ) [hp : Fact p.Prime]

/-- The proposed algebraic extension is kept separate from the rational theorem. -/
def AlgebraicIntegerEstimate (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ z : ℚ_[p], ‖z‖ ≤ ‖(p:ℚ_[p])‖^2 → IsAlgebraic ℚ (pExp z) →
    ∃ N : ℕ, ∀ A : ℕ, N < A → 1 ≤ ‖z - A‖ * (A:ℝ)^2

theorem transcendental_of_estimate (bound : AlgebraicIntegerEstimate p) :
    Transcendental ℚ (E (p:ℚ_[p])) := by
  intro h
  let z := (p:ℚ_[p])*ell p
  have hz : ‖z‖ ≤ ‖(p:ℚ_[p])‖^2 := by
    unfold z
    rw [norm_mul,sq]
    exact mul_le_mul_of_nonneg_left (ell_bound p) (norm_nonneg _)
  have he : IsAlgebraic ℚ (pExp z) := by
    unfold z
    rw [scaled_ell_exp]
    exact h.pow p
  obtain ⟨N,hN⟩ := bound z hz he
  obtain ⟨A,hA,hlt⟩ := scaled_ell_approximations p 0 N
  rw [pow_zero] at hlt
  have h1 : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  exact hlt.not_ge ((hN A hA).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 hp.out.two_le) (norm_nonneg _)))

theorem zpow_transcendental_of_estimate (bound : AlgebraicIntegerEstimate p)
    {n : ℤ} (hn : n ≠ 0) : Transcendental ℚ (E (p:ℚ_[p]) ^ n) := by
  intro h
  apply transcendental_of_estimate p bound
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at h
    exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero (show k ≠ 0 by simpa using hn)) h
  | negSucc k =>
    rw [zpow_negSucc] at h
    have hi := h.inv
    rw [inv_inv] at hi
    exact IsAlgebraic.of_pow (Nat.succ_pos k) hi
end ArtinHasse
