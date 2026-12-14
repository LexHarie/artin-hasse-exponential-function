import Proof.Geometry
import Proof.Algebraic
import Proof.Parameters
import Proof.Code
import Proof.Norm
import Proof.Embedded
import Proof.Ordinary

namespace ArtinHasse

/-- The strengthened integer approximation estimate for rational exponentials.
The input is the value of the exponential on the p²-ball. -/
theorem rational_exponential_estimate (p : ℕ) [Fact p.Prime]
    (w : ℚ_[p]) (a : ℚ) (hw : ‖w‖ ≤ ‖(p:ℚ_[p])‖^2)
    (ha : 0 < a) (ha1 : a ≠ 1) (he : (a : ℚ_[p]) = pExp w) :
    ∃ N : ℕ, ∀ A : ℕ, N < A → 1 ≤ ‖w - A‖ * (A:ℝ)^2 :=
  AHProof.integer_estimate AHProof.minor_supply p a w 2 ha ha1 (makeLogData hw he)

/-- No rational value of a nonzero integral power, including negative powers. -/
theorem rational_power_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) ^ n) ↔ n = 0 :=
  rational_zpow_relative AHProof.minor_supply n

theorem E_p_irrational (p : ℕ) [Fact p.Prime] :
    ¬ ∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) := by
  simpa using (not_iff_not.mpr (rational_power_iff p 1)).mpr one_ne_zero

end ArtinHasse

