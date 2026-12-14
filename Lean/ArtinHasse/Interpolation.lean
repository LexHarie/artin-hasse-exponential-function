module
public import ArtinHasse.Labels
public import ArtinHasse.Denominator

@[expose] public section
noncomputable section
namespace ArtinHasse
open Real
variable {p : ℕ} [hp : Fact p.Prime]

/-- Weight attached to the integer u = p A in Appendix B. -/
def logWeight (p A : ℕ) : ℝ := ⌈log ((p:ℝ)*A)⌉₊

/-- A failure of the A⁻² estimate supplies the exponent 9/5 after rescaling.
The threshold is uniform in the p-adic target. -/
lemma rescale_integer (p : ℕ) [hp : Fact p.Prime] :
    ∃ N : ℕ, ∀ A : ℕ, N < A → ∀ x : ℚ_[p], ‖x - A‖ * (A:ℝ)^2 < 1 →
      ‖(p:ℚ_[p]) * (x - A)‖ ≤ exp (-(9/5) * logWeight p A) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (9 * (log p + 1)))
  refine ⟨N,fun A hA x hx => ?_⟩
  have ha : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have ha0 : (0:ℝ) < A := by linarith
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.pos
  have hg : 9 * (log p + 1) ≤ log A := by
    have h := log_le_log (exp_pos _) (hN.le.trans (Nat.cast_le.mpr hA.le))
    rwa [log_exp] at h
  have hw : logWeight p A < log p + log A + 1 := by
    have h := Nat.ceil_lt_add_one (log_nonneg (one_le_mul_of_one_le_of_one_le hp1 ha))
    rw [← log_mul (by linarith : (p:ℝ) ≠ 0) ha0.ne']
    exact h
  apply (nat_mul_small p (x - (A:ℚ_[p]))).trans
  apply le_of_mul_le_mul_right _ (show 0 < (A:ℝ)^2 by positivity)
  apply hx.le.trans
  have he : exp (-(9/5)*logWeight p A + log ((A:ℝ)^2)) ≥ 1 := by
    rw [ge_iff_le,one_le_exp_iff, log_pow]
    push_cast
    linarith
  rwa [exp_add, exp_log (by positivity : (0:ℝ) < (A:ℝ)^2)] at he

namespace Rank

/-- Data left to the interpolation and coefficient estimates of Appendix B.
The same matrix and expansions work for every rate between zero and 9/5
attained by the selected integers. No asymptotic log lower bound is a field. -/
structure ExpansionData (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (S : Set ℕ) where
  chosen : Finset ℕ
  hasPoint : chosen.Nonempty
  fromS : ∀ A ∈ chosen, A ∈ S
  M : ℕ
  mpos : 0 < M
  H : ℝ
  hpos : 0 < H
  Z : Matrix (Fin M) (Fin M) ℤ
  nonsingular : Z.det ≠ 0
  size : 2^M * (M.factorial:ℝ) ≤ exp (M*H/200)
  r : ℕ
  rc : Fin M → Fin r → ℝ
  rv : Fin r → Fin M → ℝ
  rwgt : Fin r → ℝ
  realSet : Finset (Fin r)
  realCount : 74 * realSet.card ≤ M
  realSmall : (r:ℝ) ≤ exp (H/400)
  realWeight : ∀ t, 0 ≤ rwgt t
  realHigh : ∀ t ∉ realSet, 37/50*H < rwgt t
  realSum : ∀ i j, (Z i j : ℝ) = ∑ t, rc i t * rv t j
  realTerm : ∀ i j t, ‖rc i t * rv t j‖ ≤ exp (H - rwgt t + H/400)
  l : ℕ
  pc : Fin M → (Fin l × ℕ) → ℚ_[p]
  pv : (Fin l × ℕ) → Fin M → ℚ_[p]
  pwgt : Fin l → ℝ
  padicSet : Finset (Fin l × ℕ)
  padicCount : 74 * padicSet.card ≤ M
  padicHigh : ∀ t ∉ padicSet, 37/50*H < pwgt t.1 ∨ 4*H < (t.2:ℝ)
  padicSum : ∀ i j, HasSum (fun t => pc i t * pv t j) (Z i j : ℚ_[p])
  padicTerm : ∀ ν : ℝ, 0 ≤ ν → ν ≤ 9/5 →
    (∀ A ∈ chosen, ‖(p:ℚ_[p]) * (x - A)‖ ≤ exp (-ν*logWeight p A)) →
    ∀ i j t, ‖pc i t * pv t j‖ ≤ exp (-((t.2:ℝ)/2)*log p -
      ν * max 0 (pwgt t.1 - 9/16*H) + H/200)

variable {x : ℚ_[p]} {S : Set ℕ}

theorem real_expansion (d : ExpansionData p x S) :
    SplitAt (d.Z.map (Int.castRingHom ℝ)) d.H (201/200) (53/200) := by
  have h (i j : Fin d.M) (t : Fin d.r) :
      (Fintype.card (Fin d.r):ℝ) * ‖d.rc i t * d.rv t j‖ ≤
        exp (d.H/400 + (d.H - d.rwgt t + d.H/400)) := by
    rw [Fintype.card_fin,exp_add]
    exact mul_le_mul d.realSmall (d.realTerm i j t) (norm_nonneg _) (exp_pos _).le
  apply real_labels d.Z d.H d.rc d.rv d.realSet d.realCount d.realSum
  · intro i j t _
    exact (h i j t).trans (exp_le_exp.mpr (by linarith [d.realWeight t]))
  · intro i j t ht
    exact (h i j t).trans (exp_le_exp.mpr (by linarith [d.realHigh t ht]))

theorem padic_expansion (d : ExpansionData p x S)
    (he : ∀ A ∈ d.chosen, ‖(p:ℚ_[p]) * (x - A)‖ ≤ exp (-(9/5)*logWeight p A)) :
    SplitAt (d.Z.map (Int.castRingHom ℚ_[p])) d.H 0 (-3/10) := by
  apply padic_labels p d.Z d.hpos d.pc d.pv d.padicSet d.padicCount d.padicSum
  intro i j t ht
  apply (d.padicTerm (9/5) (by norm_num) le_rfl he i j t).trans
  apply exp_le_exp.mpr
  have hlog : 1/2 ≤ log p := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1 - (2:ℝ)⁻¹)
      ((one_sub_inv_le_log_of_pos (by norm_num)).trans (log_le_log (by norm_num) hp2))
  have hdec := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (t.2:ℝ)/2 by positivity)
  have ht0 : 0 ≤ (t.2:ℝ) := Nat.cast_nonneg _
  rcases d.padicHigh t ht with h | h
  · linarith [le_max_right (0:ℝ) (d.pwgt t.1 - 9/16*d.H), d.hpos]
  · linarith [le_max_left (0:ℝ) (d.pwgt t.1 - 9/16*d.H), d.hpos]

theorem expansion_obstruction (d : ExpansionData p x S) :
    ¬ ∀ A ∈ d.chosen, ‖(p:ℚ_[p]) * (x - A)‖ ≤ exp (-(9/5)*logWeight p A) := by
  intro h
  exact d.nonsingular (two_place_obstruction p d.Z d.mpos d.hpos d.size
    (real_expansion d) (padic_expansion d h))

end Rank

/-- The unmechanized construction in Appendix B. S may be any unbounded
set of positive integers. There is no approximation assumption on S. -/
def InterpolationInput (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a : ℚ, 0 < a → a ≠ 1 → ‖(a:ℚ_[p])-1‖ < 1 →
  ∀ S : Set ℕ, (∀ A ∈ S, 0 < A) → (∀ N : ℕ, ∃ A ∈ S, N < A) →
    Nonempty (Rank.ExpansionData p (unitLog (a:ℚ_[p])) S)

theorem integer_log_of_interpolation (mi : InterpolationInput p) :
    IntegerLogEstimate p := by
  intro a ha h1 hu
  obtain ⟨N,hN⟩ := rescale_integer p
  let x := unitLog (a:ℚ_[p])
  let S : Set ℕ := {A | N < A ∧ ‖x - A‖ * (A:ℝ)^2 < 1}
  by_contra! h
  have hS : ∀ M : ℕ, ∃ A ∈ S, M < A := by
    intro M
    obtain ⟨A,hA,he⟩ := h (max N M)
    exact ⟨A,⟨(le_max_left _ _).trans_lt hA,he⟩,(le_max_right _ _).trans_lt hA⟩
  obtain ⟨d⟩ := mi a ha h1 hu S (fun _ h => Nat.zero_lt_of_lt h.1) hS
  apply Rank.expansion_obstruction d
  intro A hA
  obtain ⟨hgt,hlt⟩ := d.fromS A hA
  exact hN A hgt x hlt

theorem rational_zpow_of_interpolation (mi : InterpolationInput p) (n : ℤ) :
    (∃ q : ℚ, (q:ℚ_[p]) = E (p:ℚ_[p]) ^ n) ↔ n = 0 :=
  rational_zpow_of_integer (integer_log_of_interpolation mi) n

end ArtinHasse

