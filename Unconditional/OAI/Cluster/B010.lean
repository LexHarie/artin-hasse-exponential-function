-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B009
import OAI.Cluster.B003
import OAI.Cluster.B000
import OAI.NumberTheory.PiExponent.Polynomials.PolynomialFrame

-- Begin OAI.NumberTheory.PiExponent.Polynomials.PowerCoverBasis
section
namespace OAI

namespace PiExponent.PowerCover
noncomputable section

variable {σ : Type*} [Fintype σ] {k : Type*} [CommSemiring k]

def decompositionAddEquiv (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    MvPolynomial σ k ≃+ ((∀ i, Fin (w i)) →₀ MvPolynomial σ k) :=
  (AddMonoidAlgebra.coeffAddEquiv : MvPolynomial σ k ≃+ ((σ →₀ ℕ) →₀ k)).trans <|
    (Finsupp.domCongr ((exponentEquiv w hw).trans (Equiv.prodComm _ _))).trans <|
      Finsupp.curryAddEquiv.trans <|
        Finsupp.mapRange.addEquiv AddMonoidAlgebra.coeffAddEquiv.symm

@[simp] theorem decompositionAddEquiv_monomial (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (a : σ →₀ ℕ) (c : k) :
    decompositionAddEquiv w hw (MvPolynomial.monomial a c) =
      Finsupp.single (residue w hw a) (MvPolynomial.monomial (quotient w a) c) := by
  classical
  simp [decompositionAddEquiv, MvPolynomial.monomial, Finsupp.curry_single]

theorem decompositionAddEquiv_power_mul (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p q : MvPolynomial σ k) :
    decompositionAddEquiv w hw (powerSubstitution w p * q) =
      p • decompositionAddEquiv w hw q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    induction q using MvPolynomial.induction_on' with
    | monomial b d =>
      simp only [powerSubstitution_monomial, MvPolynomial.monomial_mul_monomial,
        decompositionAddEquiv_monomial]
      rw [add_comm (scale w a) b, quotient_add_scale w hw, residue_add_scale]
      simp [Finsupp.smul_single, smul_eq_mul, MvPolynomial.monomial_mul_monomial, add_comm]
    | add q r hq hr =>
      simp only [mul_add, map_add, smul_add, hq, hr]
  | add p r hp hr =>
    simp only [map_add, add_mul, add_smul, hp, hr]

def PowerModule (_weights : σ → ℕ) (k : Type*) [CommSemiring k] := MvPolynomial σ k

instance (w : σ → ℕ) : CommSemiring (PowerModule w k) :=
  inferInstanceAs (CommSemiring (MvPolynomial σ k))

def toPolynomial (w : σ → ℕ) : PowerModule w k ≃+* MvPolynomial σ k :=
  RingEquiv.refl _

instance powerAlgebra (w : σ → ℕ) : Algebra (MvPolynomial σ k) (PowerModule w k) :=
  ((toPolynomial w).symm.toRingHom.comp
    (powerSubstitution w).toRingHom).toAlgebra

omit [Fintype σ] in
@[simp] theorem toPolynomial_smul (w : σ → ℕ) (p : MvPolynomial σ k)
    (q : PowerModule w k) :
    toPolynomial w (p • q) =
      powerSubstitution w p * toPolynomial w q := rfl

def decomposition (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    PowerModule w k ≃ₗ[MvPolynomial σ k] ((∀ i, Fin (w i)) →₀ MvPolynomial σ k) :=
  ((toPolynomial w).toAddEquiv.trans (decompositionAddEquiv w hw)).toLinearEquiv <| by
    intro p q
    exact decompositionAddEquiv_power_mul w hw p (toPolynomial w q)

def basis (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    Module.Basis (∀ i, Fin (w i)) (MvPolynomial σ k) (PowerModule w k) where
  repr := decomposition w hw

theorem basis_toPolynomial (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (r : ∀ i, Fin (w i)) :
    toPolynomial w (basis (k := k) w hw r) = MvPolynomial.monomial (combine w (0, r)) 1 := by
  apply (decompositionAddEquiv w hw).injective
  rw [decompositionAddEquiv_monomial, quotient_combine w hw, residue_combine]
  change (basis (k := k) w hw).repr (basis w hw r) = _
  simp

theorem module_free (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    Module.Free (MvPolynomial σ k) (PowerModule w k) :=
  Module.Free.of_basis (basis w hw)

theorem module_finite (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    Module.Finite (MvPolynomial σ k) (PowerModule w k) := by
  classical
  exact Module.Finite.of_basis (basis w hw)

theorem finrank (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    [StrongRankCondition (MvPolynomial σ k)] :
    Module.finrank (MvPolynomial σ k) (PowerModule w k) = ∏ i, w i := by
  classical
  rw [Module.finrank_eq_card_basis (basis w hw)]
  simp [Fintype.card_pi]

end

noncomputable instance {σ k : Type*} [CommRing k] (w : σ → ℕ) :
    CommRing (PowerModule w k) :=
  inferInstanceAs (CommRing (MvPolynomial σ k))

end PiExponent.PowerCover

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.TranslatedPowerCover
section
namespace OAI

namespace PiExponent.TranslatedPowerCover

open WeightedBezout
open scoped BigOperators

noncomputable section

variable {σ k : Type*} [Fintype σ] [Field k]

def Ring (_weights : σ → ℕ) (_center : σ → k) := MvPolynomial σ k

instance (w : σ → ℕ) (a : σ → k) : CommRing (Ring w a) :=
  inferInstanceAs (CommRing (MvPolynomial σ k))

def toPolynomial (w : σ → ℕ) (a : σ → k) : Ring w a ≃+* MvPolynomial σ k :=
  RingEquiv.refl _

instance (w : σ → ℕ) (a : σ → k) : Algebra (MvPolynomial σ k) (Ring w a) :=
  ((toPolynomial w a).symm.toRingHom.comp
    (translatedPowerSubstitution w a).toRingHom).toAlgebra

def decomposition (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Ring w a ≃ₗ[MvPolynomial σ k] ((∀ i, Fin (w i)) →₀ MvPolynomial σ k) :=
  (((toPolynomial w a).toAddEquiv.trans (PowerCover.decompositionAddEquiv w hw)).trans
    (Finsupp.mapRange.addEquiv (translationEquiv a).symm.toAddEquiv)).toLinearEquiv <| by
      intro p q
      have hsub : translatedPowerSubstitution w a p =
          PowerCover.powerSubstitution w (translationEquiv a p) := by
        rw [translatedPowerSubstitution_factor]
        rfl
      change (Finsupp.mapRange.addEquiv (translationEquiv a).symm.toAddEquiv)
          (PowerCover.decompositionAddEquiv w hw
            (translatedPowerSubstitution w a p * toPolynomial w a q)) = _
      rw [hsub, PowerCover.decompositionAddEquiv_power_mul]
      ext r
      simp [Finsupp.smul_apply, smul_eq_mul]

def basis (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Module.Basis (∀ i, Fin (w i)) (MvPolynomial σ k) (Ring w a) where
  repr := decomposition w a hw

theorem module_free (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Module.Free (MvPolynomial σ k) (Ring w a) :=
  Module.Free.of_basis (basis w a hw)

theorem module_finite (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Module.Finite (MvPolynomial σ k) (Ring w a) := by
  classical
  exact Module.Finite.of_basis (basis w a hw)

theorem finrank (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Module.finrank (MvPolynomial σ k) (Ring w a) = ∏ i, w i := by
  classical
  rw [Module.finrank_eq_card_basis (basis w a hw)]
  simp [Fintype.card_pi]

end
end PiExponent.TranslatedPowerCover

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.FrameResidueDirections
section
namespace OAI

noncomputable section
namespace PiExponent

open scoped BigOperators
open PiExponentApprox NormalBasisRigidity

theorem residue_polynomialFrame_eq_frameBasis_dot {E : Type*} [Field E]
    (m : ℕ) (phi : FramePolynomial m →+* E)
    (hy : phi (MvPolynomial.X (0 : Fin (m + 1))) ≠ 0)
    (j : Fin (m + 1)) (p : FramePolynomial m) :
    phi (polynomialFrame m j p) =
      ∑ i, frameBasis m (phi (MvPolynomial.X 0)) hy j i *
        phi (MvPolynomial.pderiv i p) := by
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [polynomialFrame_zero, logarithmicDerivation_apply, map_add, map_mul,
      map_sum, Fin.sum_univ_succ]
    simp only [frameBasis_zero_zero, frameBasis_zero_succ, one_mul]
  · rw [polynomialFrame_pos m l.succ (Fin.succ_ne_zero l), frameBasis_succ]
    simp [Pi.basisFun_apply, Pi.single_apply]

end PiExponent
end

end OAI
end
