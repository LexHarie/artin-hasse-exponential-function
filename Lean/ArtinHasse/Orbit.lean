module

public import ArtinHasse.Values
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-! Algebraicity along the p-power orbit. The sole unproved mathematical
input is made an explicit argument of the last theorems. It is the instance
of Mahler's theorem asserting that exp_p(-p²) is transcendental over ℚ. -/
noncomputable section
namespace ArtinHasse
variable {p : ℕ} [hp : Fact p.Prime] {a : ℕ}

/-- The j-th value E(a^(p^j)). -/
def orbit (p : ℕ) [Fact p.Prime] (a j : ℕ) : ℚ_[p] := E (((a^(p^j) : ℕ) : ℚ_[p]))

lemma orbit_dvd (ha : p ∣ a) (j : ℕ) : p ∣ a^(p^j) :=
  dvd_pow ha (pow_ne_zero j hp.out.ne_zero)

theorem orbit_step (ha : p ∣ a) (j : ℕ) :
    orbit p a (j+1) = orbit p a j ^ p * expNegPSq p ^ (a^(p^j)/p) := by
  unfold orbit
  rw [pow_succ p, pow_mul, Nat.cast_pow, E_step _ (orbit_dvd ha j)]

lemma orbit_nonzero (ha : p ∣ a) (j : ℕ) : orbit p a j ≠ 0 :=
  E_ne_zero (multiple_in_disc (orbit_dvd ha j))

lemma step_pos (ha : p ∣ a) (hpos : 0 < a) (j : ℕ) : 0 < a^(p^j)/p :=
  Nat.div_pos (Nat.le_of_dvd (pow_pos hpos _) (orbit_dvd ha j)) hp.out.pos

/-- All accumulated exponential factors are strictly positive powers of
the same number. This excludes cancellation between steps. -/
theorem orbit_factor (ha : p ∣ a) (hpos : 0 < a) {i j : ℕ} (hij : i < j) :
    ∃ m : ℕ, 0 < m ∧ orbit p a j = orbit p a i ^ (p^(j-i)) * expNegPSq p ^ m := by
  induction j, hij using Nat.le_induction with
  | base =>
    refine ⟨_, step_pos ha hpos i, ?_⟩
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one, orbit_step ha]
  | succ j h ih =>
    obtain ⟨m,hm,he⟩ := ih
    refine ⟨m*p + a^(p^j)/p, Nat.add_pos_right _ (step_pos ha hpos j), ?_⟩
    rw [orbit_step ha j, he, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
      show j + 1 - i = j - i + 1 by omega, pow_succ p]

theorem no_algebraic_pair (ha : p ∣ a) (hpos : 0 < a)
    (mahler : Transcendental ℚ (expNegPSq p)) {i j : ℕ} (hij : i < j)
    (hi : IsAlgebraic ℚ (orbit p a i)) (hj : IsAlgebraic ℚ (orbit p a j)) : False := by
  obtain ⟨m,hm,he⟩ := orbit_factor ha hpos hij
  rw [he] at hj
  have hreg : orbit p a i ^ (p^(j-i)) ∈ nonZeroDivisors ℚ_[p] :=
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (orbit_nonzero ha i))
  exact mahler (IsAlgebraic.of_pow hm (IsAlgebraic.of_mul hreg (hi.pow _) hj))

/-- At most one index is algebraic, conditional only on the displayed
special case of Mahler's theorem. -/
theorem orbit_at_most_one (ha : p ∣ a) (hpos : 0 < a)
    (mahler : Transcendental ℚ (expNegPSq p)) :
    Set.Subsingleton {i : ℕ | IsAlgebraic ℚ (orbit p a i)} := by
  intro i hi j hj
  by_contra h
  rcases lt_or_gt_of_ne h with hij | hji
  · exact no_algebraic_pair ha hpos mahler hij hi hj
  · exact no_algebraic_pair ha hpos mahler hji hj hi

/-- The same statement for every fixed positive power, including squares. -/
theorem orbit_powers_at_most_one (ha : p ∣ a) (hpos : 0 < a)
    (mahler : Transcendental ℚ (expNegPSq p)) {k : ℕ} (hk : 0 < k) :
    Set.Subsingleton {i : ℕ | IsAlgebraic ℚ ((orbit p a i)^k)} := by
  intro i hi j hj
  exact @orbit_at_most_one p hp a ha hpos mahler i
    (IsAlgebraic.of_pow hk hi) j (IsAlgebraic.of_pow hk hj)

end ArtinHasse
