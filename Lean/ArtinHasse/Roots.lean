module
public import ArtinHasse.Lacunary
public import ArtinHasse.Schanuel

@[expose] public section
noncomputable section
namespace ArtinHasse
open Polynomial IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]

/-- The precise part of the p-adic Schanuel assertion that is used. -/
def smallSchanuel (p d : ℕ) [Fact p.Prime] : Prop :=
  Twists.SchanuelOn ℚ_[p] d (fun z => ‖z‖ ≤ ‖(p:ℚ_[p])‖^2) pExp

lemma root_degree {ζ : ℚ_[p]} (hz : ζ^(p-1) = 1) :
    IsIntegral ℚ ζ ∧ (minpoly ℚ ζ).natDegree ≤ p - 1 ∧ ‖ζ‖ = 1 := by
  have ho := hp.out.one_lt
  have hn : p-1 ≠ 0 := by omega
  have hm := monic_X_pow_sub_C (1:ℚ) hn
  have he : aeval ζ ((X:ℚ[X])^(p-1) - C 1) = 0 := by simp [hz]
  have hi : IsIntegral ℚ ζ := ⟨_,hm,he⟩
  refine ⟨hi, ?_, (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp ?_⟩
  · have ht := natDegree_le_of_dvd (minpoly.dvd ℚ ζ he) hm.ne_zero
    rwa [natDegree_X_pow_sub_C] at ht
  · rw [← norm_pow,hz,norm_one,one_pow]

/-- The two families of actual Artin–Hasse values. The order assumption
allows any (p-1)-st root, and hence in particular a primitive one. -/
theorem twisted_values {ζ : ℚ_[p]} (hz : ζ^(p-1) = 1)
    (sch : smallSchanuel p (minpoly ℚ ζ).natDegree) :
    let d := (minpoly ℚ ζ).natDegree
    let A := fun i : Fin d => E (ζ^i.val * (p:ℚ_[p]))
    let B := fun i : Fin d => E (ζ^i.val * (p:ℚ_[p])^p)
    ∃ S : Set ℚ_[p], S ⊆ Set.range A ∪ Set.range B ∧
      AlgebraicIndependent ℚ ((↑) : S → ℚ_[p]) ∧ 2*d ≤ S.ncard + 1 := by
  intro d A B
  obtain ⟨hi,hd,hn⟩ := root_degree hz
  let F := IntermediateField.adjoin ℚ ({ζ} : Set ℚ_[p])
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hi
  have hl : ell p ∉ F := ell_not_mem F ((IntermediateField.adjoin.finrank hi).le.trans
    (hd.trans (Nat.sub_le _ _)))
  let u := fun i : Fin d => ζ^i.val * (p:ℚ_[p])
  have hu (i : Fin d) : u i ∈ F :=
    F.mul_mem (pow_mem (show ζ ∈ F from mem_adjoin_simple_self ℚ ζ) i.val) (F.natCast_mem _)
  have hpn : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hind : LinearIndependent ℚ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply Fintype.linearIndependent_iff.mp (linearIndependent_pow (K:=ℚ) ζ) g
    simp only [u, ← smul_mul_assoc, ← Finset.sum_mul] at hg
    exact (mul_eq_zero.mp hg).resolve_right hpn
  have hz' (i : Fin d) : (ζ^i.val)^p = ζ^i.val := by
    have hw : ζ^p = ζ := by
      calc
        ζ^p = ζ^(p-1+1) := by rw [Nat.sub_add_cancel hp.out.pos]
        _ = ζ := by rw [pow_succ, hz, one_mul]
    rw [pow_right_comm, hw]
  have hun (i : Fin d) : ‖u i‖ = ‖(p:ℚ_[p])‖ := by
    unfold u
    rw [norm_mul, norm_pow, hn, one_pow, one_mul]
  apply Twists.twist_count F u A B (-(p:ℚ_[p])) (ell p) p _ pExp sch hind hu
    (F.neg_mem (F.natCast_mem p)) (neg_ne_zero.mpr hpn) hl
  · intro i
    exact (hi.isAlgebraic.pow _).mul (isIntegral_natCast (R:=ℚ) _).isAlgebraic
  · exact (isIntegral_natCast (R:=ℚ) _).isAlgebraic.neg
  · intro i
    rw [norm_mul,hun,sq]
    exact mul_le_mul_of_nonneg_left (ell_bound p) (norm_nonneg _)
  · intro i
    rw [norm_mul,hun,norm_neg,sq]
  · intro i
    change pExp (u i * ell p) = E (u i)^p
    rw [E_pow_eq_exp (hun i)]
    unfold u
    rw [twist_log (hz' i)]
    congr 1
    ring
  · intro i
    have hs := (hun i).trans_lt Padic.norm_p_lt_one
    change pExp (u i * -(p:ℚ_[p])) = B i / E (u i)^p
    rw [eq_div_iff (pow_ne_zero _ (E_ne_zero hs)), mul_comm]
    change E (u i)^p * pExp (u i * -(p:ℚ_[p])) = E (ζ^i.val * (p:ℚ_[p])^p)
    rw [← correction_value, ← E_functional hs]
    unfold u
    rw [mul_pow,hz']

end ArtinHasse
