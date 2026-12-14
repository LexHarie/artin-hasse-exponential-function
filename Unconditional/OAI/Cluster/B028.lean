-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B000
import OAI.Cluster.B001
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.PiExponent.Approximation.WeightSeparationConstant
import OAI.Cluster.B002
import SupportCore
import Mathlib.RingTheory.MvPowerSeries.Derivative

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeNormalRigidity
section
namespace OAI

noncomputable section

namespace PiExponent
open Module MvPolynomial NormalBasisRigidity

variable {C : Type*} [Field C] [CharZero C] [IsAlgClosed C] {m : ℕ}

abbrev primeNormalProjection (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime] :=
  (polynomialTangent (polynomialResidueMap Q) Q).mkQ

noncomputable def primeCoordinateNormals
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime] :
    Fin (m + 1) → PolynomialNormal (polynomialResidueMap Q) Q :=
  fun i => primeNormalProjection Q (Pi.basisFun (PolynomialResidueField Q) _ i)

noncomputable def primeLogarithmicNormals
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime]
    (hy : polynomialResidueMap Q (X (0 : Fin (m + 1))) ≠ 0) :
    Fin (m + 1) → PolynomialNormal (polynomialResidueMap Q) Q :=
  fun i => primeNormalProjection Q
    (frameBasis m (polynomialResidueMap Q (X 0)) hy i)

theorem zeroth_coordinate_constant_of_normal_separation
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime]
    (hy : polynomialResidueMap Q (X (0 : Fin (m + 1))) ≠ 0)
    (hq : primeNormalProjection Q ≠ 0)
    (hexclude : ∀ A B : Finset (Fin (m + 1)),
      IsNormalBasis (K := PolynomialResidueField Q) (primeCoordinateNormals Q) A →
      IsNormalBasis (K := PolynomialResidueField Q) (primeLogarithmicNormals Q hy) B →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  let φ := polynomialResidueMap Q
  let q := primeNormalProjection Q
  have : Algebra.EssFiniteType C (PolynomialResidueField Q) :=
    polynomialResidueField_essFiniteType Q
  have hd := normal_basis_differential_dichotomy m (φ (X 0)) hy q
    (Submodule.mkQ_surjective _) hq hexclude
  rcases hd with hzero | ⟨i, hlog⟩
  · have hD : KaehlerDifferential.D C (PolynomialResidueField Q) (φ (X 0)) = 0 :=
      differential_eq_zero_of_polynomialTangent φ Q
        (polynomialResidueMap_eq_zero Q) 0 (fun t ht =>
          hzero t ((Submodule.Quotient.mk_eq_zero _).mpr ht))
    obtain ⟨c, hc⟩ := constant_of_differential_eq_zero (φ (X 0)) hD
    exact ⟨c, coordinate_sub_constant_mem_prime Q 0 c hc⟩
  · obtain ⟨c, hc⟩ := constant_of_prime_polynomialTangent Q i.succ 0
      (fun t ht => hlog t ((Submodule.Quotient.mk_eq_zero _).mpr ht))
    exact ⟨c, coordinate_sub_constant_mem_prime Q 0 c hc⟩

theorem zeroth_coordinate_constant_of_normal_weight_comparison
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime]
    (hy : polynomialResidueMap Q (X (0 : Fin (m + 1))) ≠ 0)
    (hq : primeNormalProjection Q ≠ 0)
    (w cost : Fin (m + 1) → ℝ) (M : ℝ)
    (hcomparison : ∀ A B,
      IsNormalBasis (K := PolynomialResidueField Q) (primeCoordinateNormals Q) A →
      IsNormalBasis (K := PolynomialResidueField Q) (primeLogarithmicNormals Q hy) B →
      (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j)
    (hseparated : ∀ A B : Finset (Fin (m + 1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  apply zeroth_coordinate_constant_of_normal_separation Q hy hq
  exact weighted_normalBasis_exclusion (primeCoordinateNormals Q)
    (primeLogarithmicNormals Q hy) w cost M hcomparison hseparated

theorem prime_component_constant_of_weight_comparison
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime]
    (hQ : Q ≠ ⊥) (hy : X (0 : Fin (m + 1)) ∉ Q)
    (w cost : Fin (m + 1) → ℝ) (M : ℝ)
    (hcomparison : ∀ A B,
      IsNormalBasis (K := PolynomialResidueField Q) (primeCoordinateNormals Q) A →
      IsNormalBasis (K := PolynomialResidueField Q)
        (primeLogarithmicNormals Q (fun h => hy ((polynomialResidueMap_eq_zero_iff Q _).mp h))) B →
      (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j)
    (hseparated : ∀ A B : Finset (Fin (m + 1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  exact zeroth_coordinate_constant_of_normal_weight_comparison Q
    (fun h => hy ((polynomialResidueMap_eq_zero_iff Q _).mp h))
    (polynomialPrimeNormal_mkQ_ne_zero Q hQ) w cost M hcomparison hseparated

omit [CharZero C] [IsAlgClosed C] in
theorem constant_coordinate_eq_one_of_center
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) (a : Fin (m + 1) → C)
    (ha : a 0 = 1) (hpoint : ∀ p ∈ Q, MvPolynomial.eval a p = 0)
    (hconstant : ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q) :
    X (0 : Fin (m + 1)) - 1 ∈ Q := by
  obtain ⟨c, hc⟩ := hconstant
  have he := hpoint _ hc
  simp only [eval_sub, eval_X, eval_C, ha, sub_eq_zero] at he
  simpa only [← he, map_one] using hc

end PiExponent

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.FibreNormalRigidity
section
namespace OAI

noncomputable section
namespace PiExponent
open Module MvPolynomial NormalBasisRigidity

variable {C ι : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
theorem coordinate_constant_of_unique_normal_basis
    (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]
    (hq : (polynomialTangent (polynomialResidueMap Q) Q).mkQ ≠ 0)
    (hunique : ∀ A B : Finset ι,
      IsNormalBasis (K := PolynomialResidueField Q)
        (fun j => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
          (Pi.basisFun (PolynomialResidueField Q) ι j)) A →
      IsNormalBasis (K := PolynomialResidueField Q)
        (fun j => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
          (Pi.basisFun (PolynomialResidueField Q) ι j)) B → A = B) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  let φ := polynomialResidueMap Q
  let q := (polynomialTangent φ Q).mkQ
  let b := Pi.basisFun (PolynomialResidueField Q) ι
  have hex : ∃ i, q (b i) ≠ 0 := by
    by_contra! h
    apply hq
    exact b.ext h
  obtain ⟨i, hi⟩ := hex
  obtain ⟨A, hiA, hA⟩ := exists_normalBasis_containing (fun j => q (b j))
    (polynomialNormal_span φ Q b) i hi
  have hmand : ∀ B, IsNormalBasis (K := PolynomialResidueField Q) (fun j => q (b j)) B → i ∈ B := by
    intro B hB
    rw [← hunique A B hA hB]
    exact hiA
  have htangent : ∀ t ∈ polynomialTangent φ Q, t i = 0 := by
    intro t ht
    have hh := mandatory_coordinate_eq_zero b q (polynomialNormal_span φ Q b)
      i hmand t ((Submodule.Quotient.mk_eq_zero _).mpr ht)
    simpa only [b, Pi.basisFun_repr] using hh
  have hD := differential_eq_zero_of_polynomialTangent φ Q
    (polynomialResidueMap_eq_zero Q) i htangent
  have : Algebra.EssFiniteType C (PolynomialResidueField Q) :=
    polynomialResidueField_essFiniteType Q
  obtain ⟨c, hc⟩ := constant_of_differential_eq_zero (φ (X i)) hD
  exact ⟨i, c, coordinate_sub_constant_mem_prime Q i c hc⟩

theorem coordinate_constant_of_normal_discrepancy_excluded
    (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]
    (hq : (polynomialTangent (polynomialResidueMap Q) Q).mkQ ≠ 0)
    (hexclude : ∀ A B : Finset ι,
      IsNormalBasis (K := PolynomialResidueField Q)
        (fun j => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
          (Pi.basisFun (PolynomialResidueField Q) ι j)) A →
      IsNormalBasis (K := PolynomialResidueField Q)
        (fun j => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
          (Pi.basisFun (PolynomialResidueField Q) ι j)) B →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  apply coordinate_constant_of_unique_normal_basis Q hq
  exact normalBasis_unique_of_discrepancy_excluded _ hexclude

omit [CharZero C] [IsAlgClosed C] [Fintype ι] [LinearOrder ι] in

theorem coordinate_constant_at_most_one_center {J : Type*}
    (Q : Ideal (MvPolynomial ι C)) (centers : J → ι → C)
    (i : ι) (c : C) (hc : X i - MvPolynomial.C c ∈ Q)
    (hinj : Function.Injective (fun j => centers j i))
    (j k : J)
    (hj : ∀ p ∈ Q, MvPolynomial.eval (centers j) p = 0)
    (hk : ∀ p ∈ Q, MvPolynomial.eval (centers k) p = 0) : j = k := by
  have hjc := hj _ hc
  have hkc := hk _ hc
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hjc hkc
  exact hinj (hjc.trans hkc.symm)

end PiExponent

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.GenericNormalRigidity
section
namespace OAI

noncomputable section
namespace PiExponent
open Module MvPolynomial NormalBasisRigidity

variable {C E ι : Type*} [Field C] [CharZero C] [Field E] [Algebra C E] [Fintype ι]

theorem polynomialNormal_mkQ_ne_zero_of_kernel
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥) :
    (polynomialTangent φ Q).mkQ ≠ 0 := by
  classical
  intro hzero
  have htop : polynomialTangent φ Q = ⊤ := by
    rw [← Submodule.ker_mkQ (polynomialTangent φ Q), hzero, LinearMap.ker_zero]
  apply hQ
  apply ideal_eq_bot_of_pderiv_stable Q
  · intro h
    have hh := (hker 1).mpr (by rw [h]; trivial)
    exact (one_ne_zero : (1 : E) ≠ 0) (by simpa only [map_one] using hh)
  · intro p hp i
    apply (hker _).mp
    have ht : (Pi.single i 1 : ι → E) ∈ polynomialTangent φ Q := by rw [htop]; trivial
    change polynomialJacobian φ Q (Pi.single i 1) = 0 at ht
    have hh := congrFun ht ⟨p, hp⟩
    simpa [polynomialJacobian, Pi.single_apply] using hh

theorem constant_zeroth_coordinate_of_generic_normal_separation
    [IsAlgClosed C] [Algebra.EssFiniteType C E] {m : ℕ}
    (φ : MvPolynomial (Fin (m + 1)) C →ₐ[C] E)
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hy : φ (X (0 : Fin (m + 1))) ≠ 0)
    (hexclude : ∀ A B : Finset (Fin (m + 1)),
      IsNormalBasis (K := E)
        (fun j => (polynomialTangent φ Q).mkQ (Pi.basisFun E _ j)) A →
      IsNormalBasis (K := E)
        (fun j => (polynomialTangent φ Q).mkQ (frameBasis m (φ (X 0)) hy j)) B →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  let q := (polynomialTangent φ Q).mkQ
  have hvan : ∀ p ∈ Q, φ p = 0 := fun p hp => (hker p).mpr hp
  have hd := normal_basis_differential_dichotomy m (φ (X 0)) hy q
    (Submodule.mkQ_surjective _) (polynomialNormal_mkQ_ne_zero_of_kernel φ Q hker hQ) hexclude
  have hconst : ∃ c : C, algebraMap C E c = φ (X (0 : Fin (m + 1))) := by
    rcases hd with hzero | ⟨i, hlog⟩
    · exact constant_of_differential_eq_zero (φ (X 0))
        (differential_eq_zero_of_polynomialTangent φ Q hvan 0
          (fun t ht => hzero t ((Submodule.Quotient.mk_eq_zero _).mpr ht)))
    · exact constant_of_logarithmic_differential (φ (X i.succ)) (φ (X 0))
        (logarithmic_differential_of_polynomialTangent φ Q hvan i.succ 0
          (fun t ht => hlog t ((Submodule.Quotient.mk_eq_zero _).mpr ht)))
  obtain ⟨c, hc⟩ := hconst
  refine ⟨c, (hker _).mp ?_⟩
  simp only [map_sub, MvPolynomial.algHom_C, hc, sub_self]

end PiExponent

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.GenericFibreRigidity
section
namespace OAI

noncomputable section

namespace PiExponent

open Module MvPolynomial NormalBasisRigidity

variable {C E ι : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  [Field E] [Algebra C E] [Algebra.EssFiniteType C E]
  [Fintype ι] [LinearOrder ι]

abbrev genericCoordinateNormals (φ : MvPolynomial ι C →ₐ[C] E)
    (Q : Ideal (MvPolynomial ι C)) : ι → PolynomialNormal φ Q :=
  fun i => (polynomialTangent φ Q).mkQ (Pi.basisFun E ι i)

omit [LinearOrder ι] in
theorem coordinate_constant_of_generic_unique_normal_basis
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hunique : ∀ A B : Finset ι,
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B → A = B) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  let q := (polynomialTangent φ Q).mkQ
  let b := Pi.basisFun E ι
  have hq : q ≠ 0 := polynomialNormal_mkQ_ne_zero_of_kernel φ Q hker hQ
  have hex : ∃ i, q (b i) ≠ 0 := by
    by_contra! h
    apply hq
    exact b.ext h
  obtain ⟨i, hi⟩ := hex
  obtain ⟨A, hiA, hA⟩ := exists_normalBasis_containing (fun j => q (b j))
    (polynomialNormal_span φ Q b) i hi
  have hmand : ∀ B, IsNormalBasis (K := E) (fun j => q (b j)) B → i ∈ B := by
    intro B hB
    rw [← hunique A B hA hB]
    exact hiA
  have htangent : ∀ t ∈ polynomialTangent φ Q, t i = 0 := by
    intro t ht
    have hh := mandatory_coordinate_eq_zero b q (polynomialNormal_span φ Q b)
      i hmand t ((Submodule.Quotient.mk_eq_zero _).mpr ht)
    simpa only [b, Pi.basisFun_repr] using hh
  have hD := differential_eq_zero_of_polynomialTangent φ Q
    (fun p hp => (hker p).mpr hp) i htangent
  obtain ⟨c, hc⟩ := constant_of_differential_eq_zero (φ (X i)) hD
  refine ⟨i, c, (hker _).mp ?_⟩
  simp only [map_sub, MvPolynomial.algHom_C, hc, sub_self]

theorem coordinate_constant_of_generic_normal_separation
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hexclude : ∀ A B : Finset ι,
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  apply coordinate_constant_of_generic_unique_normal_basis φ Q hker hQ
  exact normalBasis_unique_of_discrepancy_excluded _ hexclude

theorem coordinate_constant_of_generic_normal_weight_comparison
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (w cost : ι → ℝ) (M : ℝ)
    (hcomparison : ∀ A B,
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B →
      (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j)
    (hseparated : ∀ A B : Finset ι, A.card = B.card →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  apply coordinate_constant_of_generic_normal_separation φ Q hker hQ
  intro A B hA hB i hiA hiB hlarge
  exact (not_lt_of_ge (hcomparison A B hA hB))
    (hseparated A B (hA.card_eq.trans hB.card_eq.symm) i hiA hiB hlarge)

theorem generic_normal_separation_at_most_one_center {J : Type*}
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hexclude : ∀ A B : Finset ι,
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False)
    (centers : J → ι → C) (hinj : ∀ i, Function.Injective (fun j => centers j i))
    (j k : J)
    (hj : ∀ p ∈ Q, MvPolynomial.eval (centers j) p = 0)
    (hk : ∀ p ∈ Q, MvPolynomial.eval (centers k) p = 0) : j = k := by
  obtain ⟨i, c, hc⟩ := coordinate_constant_of_generic_normal_separation φ Q hker hQ hexclude
  exact coordinate_constant_at_most_one_center Q centers i c hc (hinj i) j k hj hk

end PiExponent

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.OrdinaryComponentRigidity
section
namespace OAI

noncomputable section
namespace PiExponent.OrdinaryComponentRigidity

open scoped BigOperators
open NormalBasisRigidity DerivativeIdeals

def NormalProductComparison {n : ℕ} (Q : Ideal (OrdinaryDerivatives.Polynomial n)) [Q.IsPrime]
    (w cost : Fin n → ℝ) (M : ℝ) : Prop :=
  ∀ A B : Finset (Fin n),
    IsNormalBasis (K := Q.ResidueField) (genericCoordinateNormals (primeResidueMap Q) Q) A →
    IsNormalBasis (K := Q.ResidueField) (genericCoordinateNormals (primeResidueMap Q) Q) B →
    (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j

def PersistentNormalComparison {n : ℕ} (w cost : Fin n → ℝ) (M delta : ℝ)
    (f : OrdinaryDerivatives.Polynomial n) (d : ℕ)
    (P : Ideal (OrdinaryDerivatives.Polynomial n)) : Prop :=
  ∀ r : ℕ, r < d + 2 → ∀ Q : Ideal (OrdinaryDerivatives.Polynomial n), ∀ hQ : Q.IsPrime,
    Q ≤ P →
    Q ∈ (OrdinaryDerivatives.ideal n cost ((r : ℝ) * delta) f).minimalPrimes →
    Q ∈ (OrdinaryDerivatives.ideal n cost (((r : ℝ) + 1) * delta) f).minimalPrimes →
    1 ≤ Q.height → Q.height ≤ d →
    (∀ p ∈ OrdinaryDerivatives.ideal n cost ((r : ℝ) * delta) f,
      ∀ l : List (Fin n), wordCost cost l ≤ delta → OrdinaryDerivatives.word n l p ∈ Q) →
    @NormalProductComparison n Q hQ w cost M

theorem coordinate_constant_of_persistent_comparison {n : ℕ}
    (w cost : Fin n → ℝ) (M delta : ℝ) (hcost : ∀ i, 0 ≤ cost i) (hdelta : 0 ≤ delta)
    (f : OrdinaryDerivatives.Polynomial n) (hf : f ≠ 0) (d : ℕ)
    (P : Ideal (OrdinaryDerivatives.Polynomial n)) (hP : P.IsPrime) (hheight : P.height ≤ d)
    (hvanish : ∀ l : List (Fin n), wordCost cost l ≤ ((d : ℝ) + 2) * delta →
      OrdinaryDerivatives.word n l f ∈ P)
    (hcomparison : PersistentNormalComparison w cost M delta f d P)
    (hseparated : ∀ A B : Finset (Fin n), A.card = B.card →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ i : Fin n, ∃ c : ℂ, MvPolynomial.X i - MvPolynomial.C c ∈ P := by
  obtain ⟨r, hr, Q, hQr, hQnext, hQP, hQlo, hQhi, hpersist⟩ :=
    OrdinaryDerivatives.exists_persistent_component cost hcost delta hdelta f hf
      d P hP hheight hvanish
  let : Q.IsPrime := hQr.isPrime
  let : Algebra.EssFiniteType ℂ Q.ResidueField :=
    Algebra.EssFiniteType.comp ℂ (OrdinaryDerivatives.Polynomial n) Q.ResidueField
  have hfQ : f ∈ Q := hQr.le
    (self_mem_derivativeIdeal (OrdinaryDerivatives.partialFrame n) cost ((r : ℝ) * delta) f
      (mul_nonneg (Nat.cast_nonneg r) hdelta))
  have hQ0 : Q ≠ ⊥ := by
    intro h
    exact hf (by simpa only [h, Ideal.mem_bot] using hfQ)
  have hcomp := hcomparison r hr Q inferInstance hQP hQr hQnext hQlo hQhi hpersist
  have hker (p : OrdinaryDerivatives.Polynomial n) : primeResidueMap Q p = 0 ↔ p ∈ Q :=
    Ideal.algebraMap_residueField_eq_zero
  obtain ⟨i, c, hc⟩ := coordinate_constant_of_generic_normal_weight_comparison
    (primeResidueMap Q) Q hker hQ0 w cost M hcomp hseparated
  exact ⟨i, c, hQP hc⟩

theorem at_most_one_center_of_persistent_comparison {n : ℕ}
    (w cost : Fin n → ℝ) (M delta : ℝ) (hcost : ∀ i, 0 ≤ cost i) (hdelta : 0 ≤ delta)
    (f : OrdinaryDerivatives.Polynomial n) (hf : f ≠ 0) (d : ℕ)
    (P : Ideal (OrdinaryDerivatives.Polynomial n)) (hP : P.IsPrime) (hheight : P.height ≤ d)
    (hvanish : ∀ l : List (Fin n), wordCost cost l ≤ ((d : ℝ) + 2) * delta →
      OrdinaryDerivatives.word n l f ∈ P)
    (hcomparison : PersistentNormalComparison w cost M delta f d P)
    (hseparated : ∀ A B : Finset (Fin n), A.card = B.card →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j)
    {J : Type*} (centers : J → Fin n → ℂ)
    (hinj : ∀ i, Function.Injective (fun j => centers j i))
    (j l : J) (hj : ∀ p ∈ P, MvPolynomial.eval (centers j) p = 0)
    (hl : ∀ p ∈ P, MvPolynomial.eval (centers l) p = 0) : j = l := by
  obtain ⟨i, c, hc⟩ := coordinate_constant_of_persistent_comparison
    w cost M delta hcost hdelta f hf d P hP hheight hvanish hcomparison hseparated
  have hjc := hj _ hc
  have hlc := hl _ hc
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hjc hlc
  exact hinj i (hjc.trans hlc.symm)

end PiExponent.OrdinaryComponentRigidity
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.TransverseWeightedMultiplicity
section
namespace OAI

noncomputable section
namespace PiExponent.TransverseWeightedMultiplicity

open scoped BigOperators

theorem eventually_uniform_rectangularCutoff_two_le (m : ℕ)
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 < cost i)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ k : ℕ, 0 < k → k ≤ m →
      ∀ B : Fin k → Fin (m + 1), ∀ i,
        2 ≤ rectangularCutoff (fun j => cost (B j)) (epsilon * N) i := by
  have ht : Filter.Tendsto (fun N : ℝ => epsilon * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hepsilon
  have hb : ∀ᶠ N : ℝ in Filter.atTop, ∀ j : Fin (m + 1),
      (m : ℝ) * cost j < epsilon * N :=
    Filter.eventually_all.mpr (fun j =>
      ht.eventually (Filter.eventually_gt_atTop ((m : ℝ) * cost j)))
  filter_upwards [hb] with N hN
  intro k hk hkm B i
  have hdim : (k : ℝ) ≤ m := by exact_mod_cast hkm
  apply two_le_rectangularCutoff hk (fun j => cost (B j)) (fun j => hcost _) i
  exact (mul_le_mul_of_nonneg_right hdim (hcost _).le).trans_lt (hN (B i))

theorem rectangularCutoff_budget {k : ℕ} (hk : 0 < k)
    (kappa : Fin k → ℝ) (hkappa : ∀ i, 0 < kappa i)
    (T : ℝ) (hT : 0 < T) :
    ∑ i, ((rectangularCutoff kappa T i - 1 : ℕ) : ℝ) * kappa i ≤ T := by
  have hpos := rectangularCutoff_pos hk kappa hkappa hT
  have hlt : ∀ i, rectangularCutoff kappa T i - 1 < rectangularCutoff kappa T i := by
    intro i
    exact Nat.sub_lt (hpos i) (by norm_num)
  have h := rectangularCutoff_weight_lt hk kappa hkappa
    (fun i => rectangularCutoff kappa T i - 1) hlt
  simpa only [mul_comm] using h.le

theorem rectangular_weight_product_comparison {k : ℕ} (hk : 0 < k)
    (rho kappa : Fin k → ℝ) (epsilon N L : ℝ)
    (hrho : ∀ i, 0 < rho i) (hkappa : ∀ i, 0 < kappa i)
    (hepsilon : 0 < epsilon) (hN : 0 < N)
    (hlower : (epsilon * N) ^ k / ((k : ℝ) ^ k * ∏ i, kappa i) ≤ L)
    (hupper : L ≤ N ^ k / ∏ i, rho i) :
    (∏ i, rho i) ≤ (k : ℝ) ^ k * (∏ i, kappa i) / epsilon ^ k := by
  have hA : 0 < ∏ i, rho i := Finset.prod_pos (fun i _ => hrho i)
  have hB : 0 < (k : ℝ) ^ k * ∏ i, kappa i :=
    mul_pos (pow_pos (by exact_mod_cast hk) _) (Finset.prod_pos (fun i _ => hkappa i))
  have h := (div_le_div_iff₀ hB hA).mp (hlower.trans hupper)
  rw [mul_pow] at h
  apply (le_div_iff₀ (pow_pos hepsilon k)).mpr
  apply (mul_le_mul_iff_right₀ (pow_pos hN k)).mp
  calc
    N ^ k * ((∏ i, rho i) * epsilon ^ k) =
        epsilon ^ k * N ^ k * ∏ i, rho i := by ring
    _ ≤ N ^ k * ((k : ℝ) ^ k * ∏ i, kappa i) := h

theorem weight_comparison_of_rectangular_count {k : ℕ} (hk : 0 < k)
    (rho kappa : Fin k → ℝ) (epsilon N : ℝ) (L : ℕ)
    (hrho : ∀ i, 0 < rho i) (hkappa : ∀ i, 0 < kappa i)
    (hepsilon : 0 < epsilon) (hN : 0 < N)
    (hlower : (∏ i, rectangularCutoff kappa (epsilon * N) i : ℕ) ≤ L)
    (hupper : (L : ℝ) ≤ N ^ k / ∏ i, rho i) :
    (∏ i, rho i) ≤ (k : ℝ) ^ k * (∏ i, kappa i) / epsilon ^ k := by
  apply rectangular_weight_product_comparison hk rho kappa epsilon N L
    hrho hkappa hepsilon hN _ hupper
  have hv := rectangularCutoff_product_lower hk kappa hkappa (mul_pos hepsilon hN)
  apply hv.trans
  exact_mod_cast hlower

theorem rectangular_comparison_le_separation_constant {m k : ℕ}
    (hkm : k ≤ m) (kappa : Fin k → ℝ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkappa : ∀ i, 0 ≤ kappa i) :
    (k : ℝ) ^ k * (∏ i, kappa i) / (sigma / ((m : ℝ) + 2)) ^ k ≤
      (2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2)) * ∏ i, kappa i := by
  have h := PiExponentApprox.rectangular_multiplicity_constant_le_enlarged
    m k sigma hsigma hkm
  have hp : 0 ≤ ∏ i, kappa i := Finset.prod_nonneg (fun i _ => hkappa i)
  have hh := mul_le_mul_of_nonneg_right h hp
  convert hh using 1
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow, inv_inv]
  ring

end PiExponent.TransverseWeightedMultiplicity
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.NormalBasisProducts
section
namespace OAI

noncomputable section
namespace PiExponent.NormalBasisProducts

open scoped BigOperators
open NormalBasisRigidity TransverseWeightedMultiplicity

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def enumeration (A B : Finset ι) (hcard : A.card = B.card) : Fin A.card → ι :=
  fun i => (B.equivFin.symm (Fin.cast hcard i)).val

theorem enumeration_linearIndependent {v : ι → V} (A B : Finset ι)
    (hcard : A.card = B.card) (hB : IsNormalBasis (K := K) v B) :
    LinearIndependent K (fun i => v (enumeration A B hcard i)) := by
  have hli : LinearIndependent K (fun i : B => v i) := hB.1
  exact hli.comp (fun i => B.equivFin.symm (Fin.cast hcard i))
    (B.equivFin.symm.injective.comp (Fin.cast_injective hcard))

theorem prod_equivFin {M : Type*} [CommMonoid M] (A : Finset ι) (f : ι → M) :
    (∏ i : Fin A.card, f (A.equivFin.symm i)) = ∏ i ∈ A, f i := by
  calc
    _ = ∏ i : A, f i := Fintype.prod_equiv A.equivFin.symm _ _ (fun _ => rfl)
    _ = _ := Finset.prod_coe_sort A f

theorem prod_enumeration {M : Type*} [CommMonoid M]
    (A B : Finset ι) (hcard : A.card = B.card) (f : ι → M) :
    (∏ i : Fin A.card, f (enumeration A B hcard i)) = ∏ i ∈ B, f i := by
  calc
    _ = ∏ i : Fin B.card, f (B.equivFin.symm i) :=
      Fintype.prod_equiv (finCongr hcard) _ _ (fun _ => rfl)
    _ = _ := prod_equivFin B f

theorem eventually_uniform_cutoff (n : ℕ)
    (cost : Fin n → ℝ) (hcost : ∀ i, 0 < cost i)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ k : ℕ, 0 < k → k ≤ n →
      ∀ B : Fin k → Fin n, ∀ i,
        2 ≤ rectangularCutoff (fun j => cost (B j)) (epsilon * N) i := by
  have ht : Filter.Tendsto (fun N : ℝ => epsilon * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hepsilon
  have hb : ∀ᶠ N : ℝ in Filter.atTop, ∀ j : Fin n,
      (n : ℝ) * cost j < epsilon * N :=
    Filter.eventually_all.mpr (fun j =>
      ht.eventually (Filter.eventually_gt_atTop ((n : ℝ) * cost j)))
  filter_upwards [hb] with N hN
  intro k hk hkn B i
  have hdim : (k : ℝ) ≤ n := by exact_mod_cast hkn
  apply two_le_rectangularCutoff hk (fun j => cost (B j)) (fun j => hcost _) i
  exact (mul_le_mul_of_nonneg_right hdim (hcost _).le).trans_lt (hN (B i))

theorem rectangular_factor_le_constant (m k : ℕ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkm : k ≤ m + 2) :
    (k : ℝ) ^ k * (((m : ℝ) + 2) / sigma) ^ k ≤
      2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2) := by
  have hbase : 0 ≤ ((m : ℝ) + 2) / sigma := by positivity
  have hdim : (k : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hkm
  have hp : (k : ℝ) ^ k ≤ ((m : ℝ) + 2) ^ (m + 2) := by
    calc
      _ ≤ ((m : ℝ) + 2) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg k) hdim k
      _ ≤ _ := pow_le_pow_right₀ (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) hkm
  have hfactor : (k : ℝ) ^ k ≤ 2 * ((m : ℝ) + 2) ^ (m + 2) := hp.trans (by
    have h : 0 ≤ ((m : ℝ) + 2) ^ (m + 2) := by positivity
    linarith)
  have hpow : (((m : ℝ) + 2) / sigma) ^ k ≤
      (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2) := by
    calc
      _ ≤ (1 + ((m : ℝ) + 2) / sigma) ^ k :=
        pow_le_pow_left₀ hbase (le_add_of_nonneg_left zero_le_one) k
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right hbase) hkm
  exact mul_le_mul hfactor hpow (pow_nonneg hbase _) (by positivity)

theorem rectangular_comparison_le_constant {m k : ℕ}
    (hkm : k ≤ m + 2) (kappa : Fin k → ℝ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkappa : ∀ i, 0 ≤ kappa i) :
    (k : ℝ) ^ k * (∏ i, kappa i) / (sigma / ((m : ℝ) + 2)) ^ k ≤
      (2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2)) * ∏ i, kappa i := by
  have h := rectangular_factor_le_constant m k sigma hsigma hkm
  have hp : 0 ≤ ∏ i, kappa i := Finset.prod_nonneg (fun i _ => hkappa i)
  have hh := mul_le_mul_of_nonneg_right h hp
  convert hh using 1
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow, inv_inv]
  ring

end PiExponent.NormalBasisProducts
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.TaylorRectangular
section
namespace OAI

noncomputable section
namespace PiExponent.TaylorRectangular

open scoped BigOperators
open CommutingTaylor
open PiExponentApprox

section General
variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K]

theorem residueTaylor_mem_rectangular (m : ℕ) (D : Fin m → Derivation ℚ R R)
    (ρ : R →+* K) (n : Fin m → ℕ) (a : R)
    (ha : ∀ α : Fin m →₀ ℕ, (∀ i, α i < n i) → ρ (mixedIter m D α a) = 0) :
    residueTaylorFin m D ρ a ∈ TransverseMultiplicity.rectangularIdeal n := by
  intro α hα
  rw [coeff_residueTaylorFin, ha α hα]
  rw [Algebra.smul_def]
  exact mul_zero _

theorem residueTaylor_quotient_eq_zero (m : ℕ) (D : Fin m → Derivation ℚ R R)
    (ρ : R →+* K) (n : Fin m → ℕ) (a : R)
    (ha : ∀ α : Fin m →₀ ℕ, (∀ i, α i < n i) → ρ (mixedIter m D α a) = 0) :
    Ideal.Quotient.mk (TransverseMultiplicity.rectangularIdeal n)
      (residueTaylorFin m D ρ a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (residueTaylor_mem_rectangular m D ρ n a ha)

end General

def rationalFrame (m : ℕ) (i : Fin (m + 1)) :
    Derivation ℚ (FramePolynomial m) (FramePolynomial m) :=
  (polynomialFrame m i).restrictScalars ℚ

@[simp] theorem rationalFrame_apply (m : ℕ) (i : Fin (m + 1)) (a : FramePolynomial m) :
    rationalFrame m i a = polynomialFrame m i a := rfl

theorem rationalFrame_commute (m : ℕ) (i j : Fin (m + 1)) :
    Commute (rationalFrame m i).toLinearMap (rationalFrame m j).toLinearMap := by
  apply LinearMap.ext
  intro a
  exact polynomialFrame_commute m i j a

def derivativeWord {ι : Type*} : (k : ℕ) → (Fin k → ι) → (Fin k →₀ ℕ) → List ι
  | 0, _, _ => []
  | k+1, B, α => derivativeWord k (fun i => B i.succ) α.tail ++ List.replicate (α 0) (B 0)

theorem frameWord_append (m : ℕ) (u v : List (Fin (m + 1))) (a : FramePolynomial m) :
    polynomialFrameWord m (u ++ v) a = polynomialFrameWord m u (polynomialFrameWord m v a) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [polynomialFrameWord_cons, ih]

theorem frameWord_replicate (m : ℕ) (i : Fin (m + 1)) (n : ℕ) (a : FramePolynomial m) :
    polynomialFrameWord m (List.replicate n i) a = iter (rationalFrame m i) n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem mixedIter_eq_frameWord (m k : ℕ) (B : Fin k → Fin (m + 1))
    (α : Fin k →₀ ℕ) (a : FramePolynomial m) :
    mixedIter k (fun i => rationalFrame m (B i)) α a =
      polynomialFrameWord m (derivativeWord k B α) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [mixedIter, LinearMap.comp_apply, derivativeWord, frameWord_append,
      frameWord_replicate]
    exact ih (fun i => B i.succ) α.tail _

theorem derivativeWord_cost (m k : ℕ) (B : Fin k → Fin (m + 1))
    (α : Fin k →₀ ℕ) (cost : Fin (m + 1) → ℝ) :
    frameWordCost cost (derivativeWord k B α) = ∑ i, (α i : ℝ) * cost (B i) := by
  induction k with
  | zero => simp [derivativeWord, frameWordCost]
  | succ k ih =>
    simp only [derivativeWord, frameWordCost, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate]
    change frameWordCost cost (derivativeWord k (fun i => B i.succ) α.tail) +
      (α 0) • cost (B 0) = _
    rw [ih, Fin.sum_univ_succ]
    simp only [Finsupp.tail_apply, nsmul_eq_mul]
    ring

theorem derivativeWord_cost_le (m k : ℕ) (B : Fin k → Fin (m + 1))
    (α : Fin k →₀ ℕ) (cost : Fin (m + 1) → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (hα : ∀ i, α i < n i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ) :
    frameWordCost cost (derivativeWord k B α) ≤ δ := by
  rw [derivativeWord_cost]
  apply le_trans _ hn
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (hcost _)
  exact_mod_cast (by have := hα i; omega : α i ≤ n i - 1)

theorem frame_residueTaylor_ideal_le {K : Type*} [Field K] [Algebra ℚ K]
    (m k : ℕ) (B : Fin k → Fin (m + 1)) (ρ : FramePolynomial m →+* K)
    (I : Ideal (FramePolynomial m)) (cost : Fin (m + 1) → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin (m + 1)), frameWordCost cost word ≤ δ →
      ρ (polynomialFrameWord m word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal n).comap
      (residueTaylorFin k (fun i => rationalFrame m (B i)) ρ) := by
  intro a ha
  apply residueTaylor_mem_rectangular
  intro α hα
  rw [mixedIter_eq_frameWord]
  exact hvanish a ha _ (derivativeWord_cost_le m k B α cost n δ hcost hα hn)

def costRectangle (m k : ℕ) (B : Fin k → Fin (m + 1))
    (cost : Fin (m + 1) → ℝ) (δ : ℝ) (i : Fin k) : ℕ :=
  ⌊δ / ((k : ℝ) * cost (B i))⌋₊ + 1

@[simp] theorem costRectangle_pos (m k : ℕ) (B : Fin k → Fin (m + 1))
    (cost : Fin (m + 1) → ℝ) (δ : ℝ) (i : Fin k) :
    0 < costRectangle m k B cost δ i := Nat.zero_lt_succ _

theorem costRectangle_budget (m k : ℕ) (B : Fin k → Fin (m + 1))
    (cost : Fin (m + 1) → ℝ) (δ : ℝ)
    (hk : 0 < k) (hc : ∀ i, 0 < cost (B i)) (hδ : 0 ≤ δ) :
    ∑ i, ((costRectangle m k B cost δ i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hi (i : Fin k) :
      ((costRectangle m k B cost δ i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ / k := by
    simp only [costRectangle, Nat.add_sub_cancel]
    have hf := Nat.floor_le (div_nonneg hδ (mul_pos hkR (hc i)).le)
    have hmul := (le_div_iff₀ (mul_pos hkR (hc i))).mp hf
    apply (le_div_iff₀ hkR).2
    nlinarith
  calc
    _ ≤ ∑ _i : Fin k, δ / (k : ℝ) := Finset.sum_le_sum (fun i _ => hi i)
    _ = δ := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp

theorem costRectangle_product_lower (m k : ℕ) (B : Fin k → Fin (m + 1))
    (cost : Fin (m + 1) → ℝ) (δ : ℝ)
    (hk : 0 < k) (hc : ∀ i, 0 < cost (B i)) (hδ : 0 ≤ δ) :
    δ ^ k / ((k : ℝ) ^ k * ∏ i, cost (B i)) ≤
      ((∏ i, costRectangle m k B cost δ i : ℕ) : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ = ∏ i : Fin k, δ / ((k : ℝ) * cost (B i)) := by
      simp [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    _ ≤ ∏ i : Fin k, (costRectangle m k B cost δ i : ℝ) := by
      apply Finset.prod_le_prod₀ (fun i _ => div_nonneg hδ (mul_pos hkR (hc i)).le)
      intro i hi
      simpa [costRectangle] using
        (Nat.lt_floor_add_one (δ / ((k : ℝ) * cost (B i)))).le
    _ = _ := by simp

theorem frame_residueTaylor_costRectangle_ideal_le {K : Type*} [Field K] [Algebra ℚ K]
    (m k : ℕ) (B : Fin k → Fin (m + 1)) (ρ : FramePolynomial m →+* K)
    (I : Ideal (FramePolynomial m)) (cost : Fin (m + 1) → ℝ) (δ : ℝ)
    (hk : 0 < k) (hcost : ∀ i, 0 ≤ cost i) (hc : ∀ i, 0 < cost (B i)) (hδ : 0 ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin (m + 1)), frameWordCost cost word ≤ δ →
      ρ (polynomialFrameWord m word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal (costRectangle m k B cost δ)).comap
      (residueTaylorFin k (fun i => rationalFrame m (B i)) ρ) :=
  frame_residueTaylor_ideal_le m k B ρ I cost _ δ hcost
    (costRectangle_budget m k B cost δ hk hc hδ) hvanish

end PiExponent.TaylorRectangular

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.OrdinaryTaylor
section
namespace OAI

noncomputable section
namespace PiExponent.OrdinaryTaylor

open scoped BigOperators
open CommutingTaylor TaylorRectangular DerivativeIdeals
open PiExponentApprox

section General
variable {R K ι : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K]

theorem wordDerivative_append (D : ι → Derivation ℚ R R)
    (u v : List ι) (a : R) :
    wordDerivative D (u ++ v) a = wordDerivative D u (wordDerivative D v a) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, wordDerivative_cons, ih]

theorem wordDerivative_replicate (D : ι → Derivation ℚ R R)
    (i : ι) (n : ℕ) (a : R) :
    wordDerivative D (List.replicate n i) a = iter (D i) n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, wordDerivative_cons, ih, iter_succ]

theorem mixedIter_eq_wordDerivative (D : ι → Derivation ℚ R R)
    (k : ℕ) (B : Fin k → ι) (α : Fin k →₀ ℕ) (a : R) :
    mixedIter k (fun i => D (B i)) α a = wordDerivative D (derivativeWord k B α) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [mixedIter, LinearMap.comp_apply, derivativeWord,
      wordDerivative_append, wordDerivative_replicate]
    exact ih (fun i => B i.succ) α.tail _

theorem derivativeWord_wordCost (k : ℕ) (B : Fin k → ι)
    (α : Fin k →₀ ℕ) (cost : ι → ℝ) :
    wordCost cost (derivativeWord k B α) = ∑ i, (α i : ℝ) * cost (B i) := by
  induction k with
  | zero => simp [derivativeWord, wordCost]
  | succ k ih =>
    simp only [derivativeWord, wordCost, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate]
    change wordCost cost (derivativeWord k (fun i => B i.succ) α.tail) +
      (α 0) • cost (B 0) = _
    rw [ih, Fin.sum_univ_succ]
    simp only [Finsupp.tail_apply, nsmul_eq_mul]
    ring

theorem derivativeWord_wordCost_le (k : ℕ) (B : Fin k → ι)
    (α : Fin k →₀ ℕ) (cost : ι → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (hα : ∀ i, α i < n i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ) :
    wordCost cost (derivativeWord k B α) ≤ δ := by
  rw [derivativeWord_wordCost]
  apply le_trans _ hn
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (hcost _)
  exact_mod_cast (by have := hα i; omega : α i ≤ n i - 1)

theorem residueTaylor_ideal_le (D : ι → Derivation ℚ R R)
    (k : ℕ) (B : Fin k → ι) (ρ : R →+* K) (I : Ideal R)
    (cost : ι → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List ι, wordCost cost word ≤ δ →
      ρ (wordDerivative D word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal n).comap
      (residueTaylorFin k (fun i => D (B i)) ρ) := by
  intro a ha
  apply residueTaylor_mem_rectangular
  intro α hα
  rw [mixedIter_eq_wordDerivative]
  exact hvanish a ha _ (derivativeWord_wordCost_le k B α cost n δ hcost hα hn)

theorem persistent_ideal_le (D : ι → Derivation ℚ R R)
    (k : ℕ) (B : Fin k → ι) (ρ : R →+* K) (Q : Ideal R)
    (cost : ι → ℝ) (bound δ : ℝ) (F : R) (n : Fin k → ℕ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hpersist : derivativeIdeal D cost (bound + δ) F ≤ Q)
    (hQ : Q ≤ RingHom.ker ρ) :
    derivativeIdeal D cost bound F ≤ (TransverseMultiplicity.rectangularIdeal n).comap
      (residueTaylorFin k (fun i => D (B i)) ρ) := by
  apply residueTaylor_ideal_le D k B ρ _ cost n δ hcost hn
  intro a ha word hw
  exact hQ (derivative_vanishes_on_persistent_ideal D cost hcost bound δ F a Q ha hpersist word hw)

end General

variable {K : Type*} [Field K] [Algebra ℚ K]

def ordinaryTaylor (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.Polynomial m →+* K) :
    OrdinaryDerivatives.Polynomial m →+* MvPowerSeries (Fin k) K :=
  residueTaylorFin k (fun i => OrdinaryDerivatives.partialFrame m (B i)) ρ

omit [Algebra ℚ K] in
@[simp] theorem ordinaryTaylor_constant (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.Polynomial m →+* K) (a : OrdinaryDerivatives.Polynomial m) :
    MvPowerSeries.constantCoeff (ordinaryTaylor m k B ρ a) = ρ a :=
  constantCoeff_residueTaylorFin _ _ _ _

omit [Algebra ℚ K] in
@[simp] theorem ordinaryTaylor_firstCoefficient (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.Polynomial m →+* K) (i : Fin k)
    (a : OrdinaryDerivatives.Polynomial m) :
    MvPowerSeries.coeff (Finsupp.single i 1) (ordinaryTaylor m k B ρ a) =
      ρ (MvPolynomial.pderiv (B i) a) :=
  coeff_single_residueTaylorFin _ _ _ _ _

theorem mixedIter_eq_ordinaryWord (m k : ℕ) (B : Fin k → Fin m)
    (α : Fin k →₀ ℕ) (a : OrdinaryDerivatives.Polynomial m) :
    mixedIter k (fun i => OrdinaryDerivatives.partialFrame m (B i)) α a =
      OrdinaryDerivatives.word m (derivativeWord k B α) a :=
  mixedIter_eq_wordDerivative (OrdinaryDerivatives.partialFrame m) k B α a

theorem ordinaryTaylor_ideal_le (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.Polynomial m →+* K) (I : Ideal (OrdinaryDerivatives.Polynomial m))
    (cost : Fin m → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin m), wordCost cost word ≤ δ →
      ρ (OrdinaryDerivatives.word m word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal n).comap (ordinaryTaylor m k B ρ) :=
  residueTaylor_ideal_le (OrdinaryDerivatives.partialFrame m) k B ρ I cost n δ hcost hn hvanish

theorem ordinary_residueTaylor_ideal_le (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.Polynomial m →+* K) (I : Ideal (OrdinaryDerivatives.Polynomial m))
    (cost : Fin m → ℝ) (box : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hbudget : ∑ i, ((box i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin m), wordCost cost word ≤ δ →
      ρ (OrdinaryDerivatives.word m word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal box).comap
      (residueTaylorFin k (fun i => OrdinaryDerivatives.partialFrame m (B i)) ρ) :=
  ordinaryTaylor_ideal_le m k B ρ I cost box δ hcost hbudget hvanish

theorem ordinary_persistent_ideal_le (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.Polynomial m →+* K) (Q : Ideal (OrdinaryDerivatives.Polynomial m))
    (cost : Fin m → ℝ) (bound δ : ℝ) (F : OrdinaryDerivatives.Polynomial m)
    (n : Fin k → ℕ) (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hpersist : OrdinaryDerivatives.ideal m cost (bound + δ) F ≤ Q)
    (hQ : Q ≤ RingHom.ker ρ) :
    OrdinaryDerivatives.ideal m cost bound F ≤
      (TransverseMultiplicity.rectangularIdeal n).comap (ordinaryTaylor m k B ρ) :=
  persistent_ideal_le (OrdinaryDerivatives.partialFrame m) k B ρ Q cost bound δ F n
    hcost hn hpersist hQ

end PiExponent.OrdinaryTaylor
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.RectangularCotangent
section
namespace OAI

noncomputable section

namespace PiExponentApprox.TransverseMultiplicity

open MvPowerSeries

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]

abbrev RectangularRing (n : σ → ℕ) :=
  MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n

omit [Fintype σ] [DecidableEq σ] in
theorem rectangularPositive (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) : ∀ i, 0 < n i :=
  fun i => lt_of_lt_of_le (by norm_num) (hn i)

def rectangularAugmentationIdeal (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    Ideal (RectangularRing (K := K) n) :=
  RingHom.ker (rectangularAugmentation (K := K) n (rectangularPositive n hn))

def unitRectIndex (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) (i : σ) : RectIndex n :=
  ⟨Finsupp.single i 1, by
    intro j
    by_cases h : j = i
    · subst j
      simpa using (show 1 < n i by have := hn i; omega)
    · simpa [Finsupp.single_eq_of_ne h] using rectangularPositive n hn j⟩

def rectangularFirstCoefficients (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    RectangularRing (K := K) n →ₗ[K] (σ → K) where
  toFun f i := rectangularQuotientCoefficients (K := K) n f (unitRectIndex n hn i)
  map_add' f g := by ext i; exact congrFun (map_add (rectangularQuotientCoefficients (K := K) n) f g) _
  map_smul' a f := by ext i; exact congrFun (map_smul (rectangularQuotientCoefficients (K := K) n) a f) _

omit [Fintype σ] in
@[simp] theorem rectangularFirstCoefficients_mk (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (f : MvPowerSeries σ K) (i : σ) :
    rectangularFirstCoefficients (K := K) n hn (Ideal.Quotient.mk (rectangularIdeal (K := K) n) f) i =
      coeff (Finsupp.single i 1) f := rfl

omit [Fintype σ] [DecidableEq σ] in

theorem firstCoeff_mul (f g : MvPowerSeries σ K) (i : σ) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
        constantCoeff g * coeff (Finsupp.single i 1) f := by
  have hh := congrArg (constantCoeff : MvPowerSeries σ K →+* K)
    ((MvPowerSeries.pderiv i).leibniz f g)
  simpa only [smul_eq_mul, map_add, map_mul,
    ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add,
    Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one] using hh

theorem rectangular_reconstruct (n : σ → ℕ) (f : RectangularRing (K := K) n) :
    f = ∑ d : RectIndex n,
      Ideal.Quotient.mk (rectangularIdeal (K := K) n)
        (monomial d.val (rectangularQuotientCoefficients (K := K) n f d)) := by
  apply (rectangularQuotientCoefficients_bijective (K := K) n).1
  rw [map_sum]
  funext e
  simp only [Finset.sum_apply, rectangularQuotientCoefficients_mk]
  change rectangularQuotientCoefficients (K := K) n f e =
    ∑ d : RectIndex n, coeff e.val
      (monomial d.val (rectangularQuotientCoefficients (K := K) n f d))
  symm
  rw [Finset.sum_eq_single e]
  · simp only [coeff_monomial_same]
  · intro d _ hde
    have hne : e.val ≠ d.val := by
      intro he
      exact hde (Subtype.ext he.symm)
    simp only [coeff_monomial, ite_eq_right hne]
  · intro h
    exact (h (Finset.mem_univ e)).elim

theorem rectangular_monomial_mem_square (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (d : σ →₀ ℕ) (a : K) (hd : d ≠ 0)
    (hunit : ∀ i, d ≠ Finsupp.single i 1) :
    Ideal.Quotient.mk (rectangularIdeal (K := K) n) (monomial d a) ∈
      (rectangularAugmentationIdeal (K := K) n hn) ^ 2 := by
  have hex : ∃ i, d i ≠ 0 := by
    by_contra! hh
    exact hd (by ext i; exact hh i)
  obtain ⟨i, hi⟩ := hex
  let e : σ →₀ ℕ := d - Finsupp.single i 1
  have he : e + Finsupp.single i 1 = d := Finsupp.sub_add_single_one_cancel hi
  have he0 : e ≠ 0 := by
    intro h
    apply hunit i
    simpa [h] using he.symm
  have hleft : Ideal.Quotient.mk (rectangularIdeal (K := K) n) (monomial (Finsupp.single i 1) (1 : K)) ∈
      rectangularAugmentationIdeal (K := K) n hn := by
    change constantCoeff (monomial (Finsupp.single i 1) (1 : K)) = 0
    have hsingle : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have hh := congrArg (fun d : σ →₀ ℕ => d i) h
      simp at hh
    simp [← coeff_zero_eq_constantCoeff, coeff_monomial, hsingle]
  have hright : Ideal.Quotient.mk (rectangularIdeal (K := K) n) (monomial e a) ∈
      rectangularAugmentationIdeal (K := K) n hn := by
    change constantCoeff (monomial e a) = 0
    simp [← coeff_zero_eq_constantCoeff, coeff_monomial, Ne.symm he0]
  rw [pow_two]
  have hh := Ideal.mul_mem_mul hleft hright
  convert hh using 1
  rw [← map_mul, monomial_mul_monomial, one_mul, add_comm, he]

theorem rectangular_mem_square_of_first_zero (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (f : RectangularRing (K := K) n)
    (hf : f ∈ rectangularAugmentationIdeal (K := K) n hn)
    (hfirst : rectangularFirstCoefficients (K := K) n hn f = 0) :
    f ∈ (rectangularAugmentationIdeal (K := K) n hn) ^ 2 := by
  rw [rectangular_reconstruct n f]
  apply Ideal.sum_mem
  intro d hd
  by_cases hd0 : d.val = 0
  · have hc : rectangularQuotientCoefficients (K := K) n f d = 0 := by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective f
      change coeff d.val F = 0
      rw [hd0]
      exact hf
    simp [hc]
  · by_cases hu : ∃ i, d.val = Finsupp.single i 1
    · obtain ⟨i, hi⟩ := hu
      have hc : rectangularQuotientCoefficients (K := K) n f d = 0 := by
        have hh := congrFun hfirst i
        change rectangularQuotientCoefficients (K := K) n f (unitRectIndex n hn i) = 0 at hh
        have he : d = unitRectIndex n hn i := Subtype.ext hi
        simpa only [he] using hh
      simp [hc]
    · exact rectangular_monomial_mem_square n hn d.val _ hd0 (by simpa using hu)

def rectangularIdealFirstCoefficients (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    rectangularAugmentationIdeal (K := K) n hn →ₗ[K] (σ → K) :=
  (rectangularFirstCoefficients (K := K) n hn).comp
    ((rectangularAugmentationIdeal (K := K) n hn).subtype.restrictScalars K)

omit [Fintype σ] in
theorem rectangularIdealFirstCoefficients_mul (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (f g : rectangularAugmentationIdeal (K := K) n hn) :
    rectangularIdealFirstCoefficients (K := K) n hn (f * g) = 0 := by
  obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective f.val
  obtain ⟨G, hG⟩ := Ideal.Quotient.mk_surjective g.val
  have hFc : constantCoeff F = 0 := by
    have hf := f.property
    change rectangularAugmentation (K := K) n (rectangularPositive n hn) f.val = 0 at hf
    simpa only [← hF, rectangularAugmentation_mk] using hf
  have hGc : constantCoeff G = 0 := by
    have hg := g.property
    change rectangularAugmentation (K := K) n (rectangularPositive n hn) g.val = 0 at hg
    simpa only [← hG, rectangularAugmentation_mk] using hg
  ext i
  change rectangularFirstCoefficients (K := K) n hn (f.val * g.val) i = 0
  rw [← hF, ← hG, ← map_mul, rectangularFirstCoefficients_mk, firstCoeff_mul, hFc, hGc]
  simp

def rectangularCotangentFirstCoefficients (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    (rectangularAugmentationIdeal (K := K) n hn).Cotangent →ₗ[K] (σ → K) :=
  Ideal.Cotangent.lift (rectangularIdealFirstCoefficients (K := K) n hn)
    (rectangularIdealFirstCoefficients_mul n hn)

omit [Fintype σ] in
@[simp] theorem rectangularCotangentFirstCoefficients_toCotangent
    (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (f : rectangularAugmentationIdeal (K := K) n hn) :
    rectangularCotangentFirstCoefficients (K := K) n hn
      ((rectangularAugmentationIdeal (K := K) n hn).toCotangent f) =
        rectangularFirstCoefficients (K := K) n hn f.val := rfl

theorem rectangularCotangentFirstCoefficients_injective
    (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    Function.Injective (rectangularCotangentFirstCoefficients (K := K) n hn) := by
  have hz : ∀ z, rectangularCotangentFirstCoefficients (K := K) n hn z = 0 → z = 0 := by
    intro z hz
    obtain ⟨f, rfl⟩ := (rectangularAugmentationIdeal (K := K) n hn).toCotangent_surjective z
    apply ((rectangularAugmentationIdeal (K := K) n hn).toCotangent_eq_zero f).mpr
    exact rectangular_mem_square_of_first_zero n hn f.val f.property hz
  intro x y h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, h, sub_self]

end PiExponentApprox.TransverseMultiplicity

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeNormalKernel
section
namespace OAI

noncomputable section

namespace PiExponent

variable {C ι : Type*} [Field C] [Fintype ι]
variable (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]

theorem primeLocalDirectional_polynomial (v : ι → Q.ResidueField) (p : MvPolynomial ι C) :
    primeLocalDirectional Q v
      (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p) =
      ∑ i, v i * primeResidueMap Q (MvPolynomial.pderiv i p) := by
  calc
    _ = ∑ i, v i * primeLocalPartial Q i
        (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p) := by
      change (Derivation.coeFnAddMonoidHom (∑ i, v i • primeLocalPartial Q i)) _ = _
      rw [map_sum, Finset.sum_apply]
      rfl
    _ = _ := by simp only [primeLocalPartial_polynomial]; rfl

theorem primeLocalDirectional_maximalIdeal_eq_zero
    (v : ι → Q.ResidueField) (hv : v ∈ polynomialTangent (primeResidueMap Q) Q)
    (x : IsLocalRing.maximalIdeal (Localization.AtPrime Q)) :
    primeLocalDirectional Q v x = 0 := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj Q.primeCompl (x : Localization.AtPrime Q)
  have hamem : algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) a ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
    rw [← hs]
    exact Ideal.mul_mem_right _ _ x.2
  have haQ : a ∈ Q :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q a).mp hamem
  have hDa : primeLocalDirectional Q v
      (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) a) = 0 := by
    rw [primeLocalDirectional_polynomial]
    have hh := congrFun hv (⟨a, haQ⟩ : Q)
    simpa only [polynomialJacobian, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      mul_comm] using hh
  have hx0 : algebraMap (Localization.AtPrime Q) Q.ResidueField x = 0 := by
    change IsLocalRing.residue (Localization.AtPrime Q) x = 0
    exact (IsLocalRing.residue_eq_zero_iff (x : Localization.AtPrime Q)).mpr x.2
  have hs0 : algebraMap (MvPolynomial ι C) Q.ResidueField (s : MvPolynomial ι C) ≠ 0 := by
    intro hz
    exact s.2 (Ideal.algebraMap_residueField_eq_zero.mp hz)
  have hD := congrArg (primeLocalDirectional Q v) hs
  rw [Derivation.leibniz, hDa, Algebra.smul_def, Algebra.smul_def, hx0,
    zero_mul, zero_add, ← IsScalarTower.algebraMap_apply] at hD
  exact (mul_eq_zero.mp hD).resolve_left hs0

theorem primeNormalPairing_ker_eq_tangent :
    LinearMap.ker (primeNormalPairing Q) = polynomialTangent (primeResidueMap Q) Q := by
  apply le_antisymm (primeNormalPairing_ker_le_tangent Q)
  intro v hv
  change primeNormalPairing Q v = 0
  ext x
  obtain ⟨a, rfl⟩ := (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).toCotangent_surjective x
  rw [primeNormalPairing_toCotangent]
  exact primeLocalDirectional_maximalIdeal_eq_zero Q v hv a

end PiExponent

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.PrimeTaylorCotangent
section
namespace OAI

noncomputable section

namespace PiExponent

open PiExponentApprox.TransverseMultiplicity MvPowerSeries

variable {C ι σ : Type*} [Field C] [CharZero C] [Fintype ι]
variable [Fintype σ] [DecidableEq σ]
variable (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]

omit [Fintype ι] [Fintype σ] in
theorem primeRectangular_maps_maximal
    (tau : Localization.AtPrime Q →+* MvPowerSeries σ Q.ResidueField)
    (hzero : ∀ x, constantCoeff (tau x) = algebraMap (Localization.AtPrime Q) Q.ResidueField x)
    (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    IsLocalRing.maximalIdeal (Localization.AtPrime Q) ≤
      (rectangularAugmentationIdeal (K := Q.ResidueField) n hn).comap
        (rectangularTaylorAlgHom n tau) := by
  apply rectangularTaylorAlgHom_maps_residueIdeal n (rectangularPositive n hn)
    tau (algebraMap (Localization.AtPrime Q) Q.ResidueField) hzero
  exact le_of_eq (IsLocalRing.ker_residue (R := Localization.AtPrime Q)).symm

theorem prime_rectangular_mapCotangent_surjective
    (tau : Localization.AtPrime Q →+* MvPowerSeries σ Q.ResidueField)
    (hzero : ∀ x, constantCoeff (tau x) = algebraMap (Localization.AtPrime Q) Q.ResidueField x)
    (v : σ → ι → Q.ResidueField)
    (hv : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ (v j)))
    (hfirst : ∀ j x, coeff (Finsupp.single j 1) (tau x) = primeLocalDirectional Q (v j) x)
    (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    Function.Surjective
      (Ideal.mapCotangent (IsLocalRing.maximalIdeal (Localization.AtPrime Q))
        (rectangularAugmentationIdeal (K := Q.ResidueField) n hn)
        (rectangularTaylorAlgHom n tau) (primeRectangular_maps_maximal Q tau hzero n hn)) := by
  intro z
  obtain ⟨x, hx⟩ := prime_cotangent_evaluation_surjective Q v hv
    (rectangularCotangentFirstCoefficients n hn z)
  refine ⟨x, ?_⟩
  apply rectangularCotangentFirstCoefficients_injective n hn
  rw [← hx]
  obtain ⟨a, rfl⟩ :=
    (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).toCotangent_surjective x
  funext j
  rw [Ideal.mapCotangent_toCotangent, rectangularCotangentFirstCoefficients_toCotangent]
  change rectangularFirstCoefficients n hn
    (Ideal.Quotient.mk (rectangularIdeal (K := Q.ResidueField) n) (tau a.1)) j = _
  rw [rectangularFirstCoefficients_mk, hfirst]
  exact (primeNormalPairing_toCotangent Q (v j) a).symm

omit [CharZero C] [Fintype σ] [DecidableEq σ] in

theorem prime_localizedTaylor_firstCoefficient
    (tau : MvPolynomial ι C →+* MvPowerSeries σ Q.ResidueField)
    (hzero : ∀ p, constantCoeff (tau p) =
      algebraMap (Localization.AtPrime Q) Q.ResidueField
        (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p))
    (v : σ → ι → Q.ResidueField)
    (hfirst : ∀ j p, coeff (Finsupp.single j 1) (tau p) =
      ∑ i, v j i * primeResidueMap Q (MvPolynomial.pderiv i p))
    (j : σ) (x : Localization.AtPrime Q) :
    coeff (Finsupp.single j 1)
      (localizedTaylorMap Q.primeCompl tau
        (algebraMap (Localization.AtPrime Q) Q.ResidueField) hzero x) =
      primeLocalDirectional Q (v j) x := by
  apply localizedTaylorMap_linearCoefficient Q.primeCompl tau
    (algebraMap (Localization.AtPrime Q) Q.ResidueField) hzero j
      (primeLocalDirectional Q (v j))
  · intro a b
    simp only [Derivation.leibniz, Algebra.smul_def]
  · intro p
    rw [hfirst, primeLocalDirectional_polynomial]

end PiExponent

end

end OAI
end
