module
public import ArtinHasse.Lacunary

@[expose] public section
noncomputable section
namespace ArtinHasse
variable {p : ℕ} [hp : Fact p.Prime]

/-- Integer approximations better than any fixed positive multiple of A^(-p).
The height A on the left is measured at the real place. -/
def GoodApproximations (z : ℚ_[p]) : Prop :=
  ∀ C N : ℕ, ∃ A : ℕ, N < A ∧ ‖z - A‖ * (A:ℝ)^p < ‖(p:ℚ_[p])‖^C

theorem scaled_ell_approximations (p : ℕ) [hp : Fact p.Prime] :
    GoodApproximations ((p:ℚ_[p]) * ell p) := by
  intro C N
  let m := C+2*p+2+N
  let A := p * partialL p m
  have hA : N < A := calc
    N < m := by unfold m; omega
    _ ≤ partialL p m := partialL_strict.id_le _
    _ ≤ A := Nat.le_mul_of_pos_left _ hp.out.pos
  have hB : A ≤ p^(p^m-m+2) := calc
    A ≤ p * (2*p^(p^m-m)) := Nat.mul_le_mul_left p (partialL_le m)
    _ ≤ p * (p*p^(p^m-m)) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ hp.out.two_le)
    _ = p^(p^m-m+2) := by rw [pow_add p (p^m-m) 2, sq]; ring
  refine ⟨A,hA,?_⟩
  let a := p^m-m+2
  let b := p^(m+1)-(m+1)
  have hg : C + a*p < b := index_gap (by unfold m; omega)
  have hE : ‖(p:ℚ_[p]) * ell p - A‖ ≤ ‖(p:ℚ_[p])‖^b := by
    unfold A
    rw [Nat.cast_mul, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) Padic.norm_p_lt_one.le).trans (ell_error m)
  have hP : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hD : (A:ℝ)^p ≤ (p:ℝ)^(a*p) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB) _
  apply (mul_le_mul hE hD (by positivity) (by positivity)).trans_lt
  have ht := pow_right_strictAnti₀ (show 0 < ‖(p:ℚ_[p])‖ by rw [Padic.norm_p]; positivity)
    Padic.norm_p_lt_one hg
  apply (mul_lt_mul_of_pos_right ht (show 0 < (p:ℝ)^(a*p) by positivity)).trans_eq
  dsimp only
  rw [pow_add, mul_assoc, Padic.norm_p, inv_pow, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]

theorem scaled_ell_exp (p : ℕ) [Fact p.Prime] :
    pExp ((p:ℚ_[p]) * ell p) = E (p:ℚ_[p]) ^ p :=
  (E_pow_eq_exp (p:=p) (x:=(p:ℚ_[p])) rfl).symm

/-- What algebraicity of a positive power would force for a logarithm.
This is a necessary condition and makes no Diophantine assumption. -/
theorem consequence_of_algebraic_power {k : ℕ} (hk : 0 < k)
    (h : IsAlgebraic ℚ (E (p:ℚ_[p]) ^ k)) :
    ∃ z : ℚ_[p], ‖z‖ ≤ ‖(p:ℚ_[p])‖^2 ∧ IsAlgebraic ℚ (pExp z) ∧ GoodApproximations z := by
  refine ⟨(p:ℚ_[p]) * ell p, ?_, ?_, scaled_ell_approximations p⟩
  · rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left (ell_bound p) (norm_nonneg _)
  · rw [scaled_ell_exp]
    exact (IsAlgebraic.of_pow hk h).pow p

/-- A sufficient additional estimate for irrationality. The estimate is
a hypothesis. It is not a consequence proved here of Schanuel's assertion. -/
theorem irrational_power_of_log_bound {k : ℕ} (hk : 0 < k)
    (bound : ∀ z : ℚ_[p], ‖z‖ ≤ ‖(p:ℚ_[p])‖^2 → IsAlgebraic ℚ (pExp z) →
      ∃ C N : ℕ, ∀ A : ℕ, N < A → ‖(p:ℚ_[p])‖^C ≤ ‖z - A‖ * (A:ℝ)^p) :
    ¬∃ q : ℚ, (q : ℚ_[p]) = E (p:ℚ_[p]) ^ k := by
  rintro ⟨q,hq⟩
  have ha : IsAlgebraic ℚ (E (p:ℚ_[p]) ^ k) := by
    rw [← hq]
    exact isAlgebraic_algebraMap q
  obtain ⟨z,hz,he,hh⟩ := consequence_of_algebraic_power hk ha
  obtain ⟨C,N,hb⟩ := bound z hz he
  obtain ⟨A,hA,hlt⟩ := hh C N
  exact (hb A hA).not_gt hlt

/-- The instance of Schlickewei's p-adic Subspace Theorem used here.
A primitive vector (A,1) with A |z-A|_p ≤ 1/A must lie on one of
finitely many rational lines, provided z is algebraic. -/
def SubspaceInput (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ z : ℚ_[p], IsAlgebraic ℚ z → ∃ s : Finset (ℚ × ℚ),
    ∀ A : ℕ, 0 < A → ‖z - A‖ * (A:ℝ)^2 ≤ 1 →
      ∃ t ∈ s, t ≠ (0,0) ∧ t.1 * (A:ℚ) + t.2 = 0

theorem ell_transcendental (sub : SubspaceInput p) : Transcendental ℚ (ell p) := by
  intro h
  obtain ⟨s,hs⟩ := sub ((p:ℚ_[p])*ell p) ((isIntegral_natCast (R:=ℚ) _).isAlgebraic.mul h)
  let slope := fun t : ℚ × ℚ => -t.2 / t.1
  obtain ⟨b,hb⟩ := (s.finite_toSet.image slope).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt b
  obtain ⟨A,hA,hlt⟩ := scaled_ell_approximations p 0 N
  rw [pow_zero] at hlt
  have ha : 0 < A := by omega
  have ha' : (1:ℝ) ≤ A := by exact_mod_cast ha
  obtain ⟨⟨x,y⟩,ht,hn,he⟩ := hs A ha
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha' hp.out.two_le) (norm_nonneg _)).trans hlt.le)
  change x * (A:ℚ) + y = 0 at he
  have hx : x ≠ 0 := by
    intro hx
    subst x
    simp only [zero_mul, zero_add] at he
    exact hn (by rw [he])
  have hsl : slope (x,y) = A := (div_eq_iff hx).mpr (by dsimp; linarith)
  have hs' : (A:ℚ) ≤ b := hb ⟨(x,y),ht,hsl⟩
  exact hA.not_ge (by exact_mod_cast (hs'.trans hN.le))

end ArtinHasse
