-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import OAI.Cluster.B029
import OAI.Cluster.B060
import OAI.Cluster.B049
import OAI.Cluster.B050
import OAI.Cluster.B036
import OAI.Cluster.B051
import OAI.Cluster.B061
import OAI.Cluster.B035
import OAI.Cluster.B038
import OAI.Cluster.B052
import OAI.Cluster.B033
import OAI.Cluster.B016
import OAI.Cluster.B020

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.RetainedMinimalPrimeFamily
section
namespace OAI

namespace PiExponentJets.W22

open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {k σ : Type u} [Field k] [Fintype σ]

def RetainedMinimalPrime (I T : Ideal (MvPolynomial σ k)) :=
  {Q : Ideal (MvPolynomial σ k) // Q ∈ I.minimalPrimes ∧ Q ≤ T}

namespace RetainedMinimalPrime

variable {I T : Ideal (MvPolynomial σ k)}

noncomputable instance finiteFamily (I T : Ideal (MvPolynomial σ k)) :
    Fintype (RetainedMinimalPrime I T) := by
  have hfinite : {Q : Ideal (MvPolynomial σ k) | Q ∈ I.minimalPrimes ∧ Q ≤ T}.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k) I).subset
      (fun _ h => h.1)
  exact hfinite.fintype

instance (Q : RetainedMinimalPrime I T) : Q.val.IsPrime := Q.property.1.1.1

noncomputable def toComponent
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) (Q : RetainedMinimalPrime I T) :
    ProjectiveComponent k σ :=
  ⟨Q.val, Q.property.1.1.1,
    PiExponentSiegel.W17.ConeLocalLength.minimalPrime_isHomogeneous I Q.val hI Q.property.1,
    v, fun h => hv (Q.property.2 h)⟩

omit [Fintype σ] in
@[simp] theorem toComponent_val
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) (Q : RetainedMinimalPrime I T) :
    (toComponent hI v hv Q).val = Q.val := rfl

omit [Fintype σ] in
theorem toComponent_injective
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) :
    Function.Injective (toComponent hI v hv : RetainedMinimalPrime I T → ProjectiveComponent k σ) := by
  intro Q R h
  exact Subtype.ext (congrArg (fun P : ProjectiveComponent k σ => P.val) h)

end RetainedMinimalPrime

namespace RetainedPrimeCycle

noncomputable def canonicalRetainedCut
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) : ProperCut C where
  polynomial := f
  polynomialDegree := d
  positiveDegree := hd
  homogeneous := hf
  avoidsParent := havoid
  dimensionIndex := s
  parentDegree := hparent
  Child := fun a => RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T
  finiteChild := fun _ => inferInstance
  child := fun a => RetainedMinimalPrime.toComponent
    (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv
  distinctChild := fun a => RetainedMinimalPrime.toComponent_injective
    (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv
  minimalChild := fun _ Q => Q.property.1
  childDegree := fun a Q => actualHP_natDegree_of_prime_dimension Q.val
    (RetainedMinimalPrime.toComponent
      (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv Q).homogeneous
    v (fun h => hv (Q.property.2 h)) s (hchildDim a Q)

theorem canonicalRetainedCut_covers
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) :
    (canonicalRetainedCut C f d hd hf havoid s hparent T v hv hchildDim).CoversBelow T := by
  intro a Q hQ hQT
  exact ⟨⟨Q, hQ, hQT⟩, rfl⟩

theorem canonicalRetainedCut_next_le_target
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) :
    ∀ x, ((canonicalRetainedCut C f d hd hf havoid s hparent T v hv hchildDim).next.component x).val ≤ T := by
  intro x
  exact x.2.property.2

end RetainedPrimeCycle
end PiExponentJets.W22

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.EquidimensionalRetainedCut
section
namespace OAI

namespace PiExponentJets.W22.RetainedPrimeCycle

attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]

theorem retainedChild_dimension
    (C : RetainedPrimeCycle.{u,u,u} k σ) (f : MvPolynomial σ k)
    (havoid : ∀ a, f ∉ (C.component a).val) (s : ℕ)
    (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (a : C.Index)
    (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T) :
    ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ) := by
  obtain ⟨N, hN⟩ := actualHP_eventually (C.component a).val (C.component a).homogeneous
  have hPdim := W24.prime_hilbert_natDegree_add_one_eq_krullDim (C.component a).val
    (C.component a).homogeneous (C.component a).coordinate (C.component a).coordinate_not_mem
    (actualHP (C.component a).val (C.component a).homogeneous) (N+1)
    (fun n hn => (hN n (by omega)).symm)
  have hdim : ringKrullDim (MvPolynomial σ k ⧸ (C.component a).val) = (s+2 : ℕ) := by
    calc
      _ = ((actualHP (C.component a).val (C.component a).homogeneous).natDegree + 1 :
          WithBot ℕ∞) := hPdim.symm
      _ = ((s+2 : ℕ) : WithBot ℕ∞) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (by rw [hparent a])
  exact W24.minimal_prime_hypersurface_dimension k σ (C.component a).val Q.val f
    (havoid a) (by simpa only [sup_comm] using Q.property.1) s hdim

noncomputable def equidimensionalRetainedCut
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) : ProperCut C :=
  canonicalRetainedCut C f d hd hf havoid s hparent T v hv
    (retainedChild_dimension C f havoid s hparent T)

theorem equidimensionalRetainedCut_covers
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    (equidimensionalRetainedCut C f d hd hf havoid s hparent T v hv).CoversBelow T :=
  canonicalRetainedCut_covers C f d hd hf havoid s hparent T v hv
    (retainedChild_dimension C f havoid s hparent T)

end PiExponentJets.W22.RetainedPrimeCycle

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.NaturalMultiplicityPropagation
section
namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra

theorem minimal_cut_of_intermediate_parent
    {A : Type*} [CommRing A] (I P Q : Ideal A) (x : A)
    (hQ : Q ∈ (I ⊔ Ideal.span {x}).minimalPrimes) (hIP : I ≤ P) (hPQ : P ≤ Q) :
    Q ∈ (P ⊔ Ideal.span {x}).minimalPrimes := by
  refine ⟨⟨hQ.1.1, sup_le hPQ (le_sup_right.trans hQ.1.2)⟩, ?_⟩
  intro K hK hKQ
  exact hQ.2 ⟨hK.1, (sup_le_sup hIP le_rfl).trans hK.2⟩ hKQ

universe u
variable {k σ : Type u} [Field k] [Fintype σ]

omit [Fintype σ] in
theorem cut_ideal_homogeneous
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d) :
    (I ⊔ Ideal.span {x}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  simpa only [sup_comm] using primeCut_isHomogeneous I hI x hx

theorem natural_local_onecut_recurrence
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d)
    (hQ : Q ∈ (I ⊔ Ideal.span {x}).minimalPrimes)
    (hdim : ringKrullDim (Localization.AtPrime Q ⧸
      I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = 1)
    (hregular : Function.Injective
      (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q) x))) :
    actualLocalLength (I ⊔ Ideal.span {x}) Q =
      ∑ P : MinimalParentsBelow I Q, actualLocalLength I P.val *
        actualLocalLength (P.val ⊔ Ideal.span {x}) Q := by
  have hrec := localized_onecut_parent_recurrence I Q x hdim hregular
  have hsum : globalParentCutSum I Q x =
      ((∑ P : MinimalParentsBelow I Q, actualLocalLength I P.val *
        actualLocalLength (P.val ⊔ Ideal.span {x}) Q : ℕ) : ℕ∞) := by
    unfold globalParentCutSum
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro P _
    have hP := PiExponentSiegel.W17.ConeLocalLength.minimalPrime_isHomogeneous
      I P.val hI P.property.1
    have hQP := minimal_cut_of_intermediate_parent I P.val Q x hQ
      P.property.1.1.2 P.property.2
    rw [actualLocalLength_spec I P.val hI P.property.1,
      actualLocalLength_spec (P.val ⊔ Ideal.span {x}) Q
        (cut_ideal_homogeneous P.val hP x hx) hQP, Nat.cast_mul]
  rw [actualLocalLength_spec (I ⊔ Ideal.span {x}) Q
    (cut_ideal_homogeneous I hI x hx) hQ, hsum] at hrec
  exact_mod_cast hrec

noncomputable def parentChildIncidenceEquiv
    (I T : Ideal (MvPolynomial σ k)) (x : MvPolynomial σ k) :
    (Σ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T, MinimalParentsBelow I Q.val) ≃
      (Σ P : RetainedMinimalPrime I T,
        {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}) where
  toFun z := ⟨⟨z.2.val, z.2.property.1, z.2.property.2.trans z.1.property.2⟩,
    z.1, z.2.property.2⟩
  invFun z := ⟨z.2.val, z.1.val, z.1.property.1, z.2.property⟩
  left_inv := by rintro ⟨Q,P⟩; rfl
  right_inv := by rintro ⟨P,Q⟩; rfl

end PiExponentJets.W22

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.MultiplicityCycles
section
namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]

noncomputable def actualMultiplicityCycle
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    RetainedPrimeCycle.{u,u,u} k σ where
  Index := RetainedMinimalPrime I T
  finiteIndex := inferInstance
  component := RetainedMinimalPrime.toComponent hI v hv
  coefficient := fun P => actualLocalLength I P.val

theorem actualMultiplicityCycle_coefficient
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (P : RetainedMinimalPrime I T) :
    (actualMultiplicityCycle I hI T v hv).coefficientAt
      (RetainedMinimalPrime.toComponent hI v hv P) = actualLocalLength I P.val := by
  unfold RetainedPrimeCycle.coefficientAt
  change (∑ Q : RetainedMinimalPrime I T,
    if RetainedMinimalPrime.toComponent hI v hv Q = RetainedMinimalPrime.toComponent hI v hv P
      then actualLocalLength I Q.val else 0) = _
  rw [Finset.sum_eq_single P]
  · exact ite_eq_left rfl
  · intro Q _ hQP
    exact ite_eq_right (fun heq => hQP (RetainedMinimalPrime.toComponent_injective hI v hv heq))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ P))

theorem actualMultiplicityCycle_cut_expansion
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hdim : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      ringKrullDim (Localization.AtPrime Q.val ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1)
    (hregular : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      Function.Injective (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) x))) :
    (actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv).degree =
      ∑ P : RetainedMinimalPrime I T, (actualLocalLength I P.val : ℚ) *
        ∑ Q : {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val},
          (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val.val : ℚ) *
          (RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv Q.val).hilbertDegree := by
  let D := actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv
  have hrec (Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T) :=
    natural_local_onecut_recurrence I Q.val hI x hx Q.property.1 (hdim Q) (hregular Q)
  calc
    D.degree = ∑ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
        ∑ P : MinimalParentsBelow I Q.val,
          (actualLocalLength I P.val : ℚ) *
            (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val : ℚ) *
              (D.component Q).hilbertDegree := by
      unfold RetainedPrimeCycle.degree
      apply Finset.sum_congr rfl
      intro Q _
      let : Q.val.IsPrime := Q.property.1.1.1
      change (actualLocalLength (I ⊔ Ideal.span {x}) Q.val : ℚ) * (D.component Q).hilbertDegree = _
      rw [hrec Q, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro P _
      rw [Nat.cast_mul]
    _ = ∑ z : (Σ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
        MinimalParentsBelow I Q.val),
          (actualLocalLength I z.2.val : ℚ) *
            (actualLocalLength (z.2.val ⊔ Ideal.span {x}) z.1.val : ℚ) *
              (D.component z.1).hilbertDegree := by rw [Fintype.sum_sigma]
    _ = ∑ z : (Σ P : RetainedMinimalPrime I T,
        {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}),
          (actualLocalLength I z.1.val : ℚ) *
            (actualLocalLength (z.1.val ⊔ Ideal.span {x}) z.2.val.val : ℚ) *
              (D.component z.2.val).hilbertDegree := by
      apply Fintype.sum_equiv (parentChildIncidenceEquiv I T x)
      intro z
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.mul_sum, mul_assoc, D, actualMultiplicityCycle]

theorem actualMultiplicityCycle_parent_budget
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (x : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (havoid : ∀ P : RetainedMinimalPrime I T, x ∉ P.val)
    (s : ℕ) (hparent : ∀ P : RetainedMinimalPrime I T,
      (actualHP P.val (RetainedMinimalPrime.toComponent hI v hv P).homogeneous).natDegree = s+1)
    (P : RetainedMinimalPrime I T) :
    (∑ Q : {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val},
      (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val.val : ℚ) *
        (RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv Q.val).hilbertDegree) ≤
      (d : ℚ) * (RetainedMinimalPrime.toComponent hI v hv P).hilbertDegree := by
  let C := actualMultiplicityCycle I hI T v hv
  let Qs := {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}
  let Q : Qs → Ideal (MvPolynomial σ k) := fun q => q.val.val
  let E : Qs → ProjectiveComponent k σ := fun q =>
    RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv q.val
  have hQmin : ∀ q : Qs, Q q ∈ (Ideal.span {x} ⊔ P.val).minimalPrimes := by
    intro q
    simpa only [sup_comm] using minimal_cut_of_intermediate_parent I P.val q.val.val x
      q.val.property.1 P.property.1.1.2 q.property
  have hQdegree : ∀ q : Qs, (actualHP (Q q) (E q).homogeneous).natDegree = s := by
    intro q
    have hdim := RetainedPrimeCycle.retainedChild_dimension C x havoid s hparent T P
      ⟨Q q, hQmin q, q.val.property.2⟩
    exact actualHP_natDegree_of_prime_dimension (Q q) (E q).homogeneous
      (E q).coordinate (E q).coordinate_not_mem s hdim
  have hinj : Function.Injective Q := by
    intro q r h
    exact Subtype.ext (Subtype.ext h)
  have hb := prime_cut_component_budget P.val (C.component P).homogeneous x hx
    (havoid P) hd s (hparent P) Q hinj (fun q => (E q).homogeneous) hQmin
    (fun q => (E q).coordinate) (fun q => (E q).coordinate_not_mem) hQdegree
  change (∑ q : Qs,
    (actualLocalLength (P.val ⊔ Ideal.span {x}) (Q q) : ℚ) *
      actualMultiplicity (Q q) (E q).homogeneous
        (actualHP (Q q) (E q).homogeneous).natDegree) ≤
    (d : ℚ) * actualMultiplicity P.val (C.component P).homogeneous
      (actualHP P.val (C.component P).homogeneous).natDegree
  simp only [hQdegree, hparent]
  simpa only [sup_comm] using hb

theorem actualMultiplicityCycle_cut_degree_le
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (x : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (havoid : ∀ P : RetainedMinimalPrime I T, x ∉ P.val)
    (s : ℕ) (hparent : ∀ P : RetainedMinimalPrime I T,
      (actualHP P.val (RetainedMinimalPrime.toComponent hI v hv P).homogeneous).natDegree = s+1)
    (hdim : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      ringKrullDim (Localization.AtPrime Q.val ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1)
    (hregular : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      Function.Injective (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) x))) :
    (actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv).degree ≤
      (d : ℚ) * (actualMultiplicityCycle I hI T v hv).degree := by
  rw [actualMultiplicityCycle_cut_expansion I hI x hx T v hv hdim hregular]
  calc
    _ ≤ ∑ P : RetainedMinimalPrime I T, (actualLocalLength I P.val : ℚ) *
        ((d : ℚ) * (RetainedMinimalPrime.toComponent hI v hv P).hilbertDegree) := by
      apply Finset.sum_le_sum
      intro P _
      exact mul_le_mul_of_nonneg_left
        (actualMultiplicityCycle_parent_budget I hI x d hd hx T v hv havoid s hparent P)
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [RetainedPrimeCycle.degree, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P _
      dsimp only [actualMultiplicityCycle]
      ring

end PiExponentJets.W22

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.RegularCutHistory
section
namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]

abbrev HomogeneousPolynomialIdeal (k σ : Type u) [Field k] :=
  {I : Ideal (MvPolynomial σ k) // I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)}

noncomputable def zeroHomogeneousIdeal : HomogeneousPolynomialIdeal k σ :=
  ⟨⊥, Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)⟩

structure RegularPrefixCut
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (S : HomogeneousPolynomialIdeal k σ) where
  polynomial : MvPolynomial σ k
  polynomialDegree : ℕ
  positiveDegree : 0 < polynomialDegree
  homogeneous : polynomial.IsHomogeneous polynomialDegree
  avoidsParent : ∀ P : RetainedMinimalPrime S.val T, polynomial ∉ P.val
  dimensionIndex : ℕ
  parentDegree : ∀ P : RetainedMinimalPrime S.val T,
    (actualHP P.val (RetainedMinimalPrime.toComponent S.property v hv P).homogeneous).natDegree =
      dimensionIndex+1
  localDimension : ∀ Q : RetainedMinimalPrime (S.val ⊔ Ideal.span {polynomial}) T,
    ringKrullDim (Localization.AtPrime Q.val ⧸
      S.val.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1
  regularAtChild : ∀ Q : RetainedMinimalPrime (S.val ⊔ Ideal.span {polynomial}) T,
    Function.Injective (W28.LocalIntersection.quotientMul
      (S.val.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) polynomial))

namespace RegularPrefixCut

variable {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
  {S : HomogeneousPolynomialIdeal k σ}

noncomputable def next (F : RegularPrefixCut T v hv S) : HomogeneousPolynomialIdeal k σ :=
  ⟨S.val ⊔ Ideal.span {F.polynomial}, cut_ideal_homogeneous S.val S.property F.polynomial F.homogeneous⟩

theorem degree_step (F : RegularPrefixCut T v hv S) :
    (actualMultiplicityCycle F.next.val F.next.property T v hv).degree ≤
      (F.polynomialDegree : ℚ) * (actualMultiplicityCycle S.val S.property T v hv).degree :=
  actualMultiplicityCycle_cut_degree_le S.val S.property F.polynomial F.polynomialDegree
    F.positiveDegree F.homogeneous T v hv F.avoidsParent F.dimensionIndex F.parentDegree
    F.localDimension F.regularAtChild

end RegularPrefixCut

inductive ActualRegularCutHistory
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (S₀ : HomogeneousPolynomialIdeal k σ) : HomogeneousPolynomialIdeal k σ → ℕ → Prop
  | nil : ActualRegularCutHistory T v hv S₀ S₀ 1
  | step {S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
      (previous : ActualRegularCutHistory T v hv S₀ S e)
      (F : RegularPrefixCut T v hv S) :
      ActualRegularCutHistory T v hv S₀ F.next (e * F.polynomialDegree)

theorem ActualRegularCutHistory.degree_bound
    {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
    {S₀ S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
    (h : ActualRegularCutHistory T v hv S₀ S e) :
    (actualMultiplicityCycle S.val S.property T v hv).degree ≤
      (e : ℚ) * (actualMultiplicityCycle S₀.val S₀.property T v hv).degree := by
  induction h with
  | nil => simp
  | @step S e previous F ih =>
    calc
      _ ≤ (F.polynomialDegree : ℚ) *
          (actualMultiplicityCycle S.val S.property T v hv).degree := F.degree_step
      _ ≤ (F.polynomialDegree : ℚ) * ((e : ℚ) *
          (actualMultiplicityCycle S₀.val S₀.property T v hv).degree) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = _ := by rw [Nat.cast_mul]; ring

theorem actualMultiplicityCycle_zero_degree
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    (actualMultiplicityCycle (⊥ : Ideal (MvPolynomial σ k))
      (Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)) T v hv).degree = 1 := by
  let hbot := Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)
  have hminimal : (⊥ : Ideal (MvPolynomial σ k)) ∈ (⊥ : Ideal (MvPolynomial σ k)).minimalPrimes :=
    ⟨⟨inferInstance, le_rfl⟩, fun _ _ _ => bot_le⟩
  let B : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T := ⟨⊥, hminimal, bot_le⟩
  have hevery (P : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T) : P = B := by
    apply Subtype.ext
    exact le_antisymm (P.property.1.2 ⟨inferInstance, le_rfl⟩ bot_le) bot_le
  have hlength : actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) ⊥ = 1 := by
    unfold actualLocalLength
    rw [localized_prime_factor_length_one]
    exact ENat.toNat_natCast 1
  let degrees : Fin ([] : List (MvPolynomial σ k)).length → ℕ := fun i => Fin.elim0 i
  have hhom : ∀ i : Fin ([] : List (MvPolynomial σ k)).length,
      ([] : List (MvPolynomial σ k))[i].IsHomogeneous (degrees i) := fun i => Fin.elim0 i
  have hreg := RingTheory.Sequence.IsRegular.nil (MvPolynomial σ k) (MvPolynomial σ k)
  have hlen : ([] : List (MvPolynomial σ k)).length < Fintype.card σ :=
    Fintype.card_pos_iff.mpr ⟨v⟩
  have hnilhom : (Ideal.ofList ([] : List (MvPolynomial σ k))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by simpa only [Ideal.ofList_nil] using hbot
  have hdegree : actualMultiplicity (⊥ : Ideal (MvPolynomial σ k)) hbot
      (actualHP ⊥ hbot).natDegree = 1 := by
    simpa only [Ideal.ofList_nil, List.length_nil, Finset.range_zero, Finset.prod_empty,
      Nat.cast_one] using actualMultiplicity_regular_sequence [] degrees hhom hreg hlen hnilhom
  unfold RetainedPrimeCycle.degree
  change (∑ P : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T,
    (actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) P.val : ℚ) *
      (RetainedMinimalPrime.toComponent hbot v hv P).hilbertDegree) = 1
  rw [Finset.sum_eq_single B]
  · change (actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) ⊥ : ℚ) *
      actualMultiplicity (⊥ : Ideal (MvPolynomial σ k)) hbot (actualHP ⊥ hbot).natDegree = 1
    rw [hlength, Nat.cast_one, hdegree, one_mul]
  · intro P _ hne
    exact False.elim (hne (hevery P))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ B))

theorem ActualRegularCutHistory.local_length_bound
    {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
    {S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
    (h : ActualRegularCutHistory T v hv (zeroHomogeneousIdeal (k := k) (σ := σ)) S e)
    (Q : RetainedMinimalPrime S.val T) :
    Module.length (Localization.AtPrime Q.val)
      (Localization.AtPrime Q.val ⧸ S.val.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) ≤ (e : ℕ∞) := by
  let C := actualMultiplicityCycle S.val S.property T v hv
  have hc := C.coefficientAt_le_degree (RetainedMinimalPrime.toComponent S.property v hv Q)
  rw [actualMultiplicityCycle_coefficient S.val S.property T v hv Q] at hc
  have hd := h.degree_bound
  dsimp only [zeroHomogeneousIdeal] at hd
  rw [actualMultiplicityCycle_zero_degree T v hv, mul_one] at hd
  have hn : actualLocalLength S.val Q.val ≤ e := by exact_mod_cast hc.trans hd
  rw [actualLocalLength_spec S.val Q.val S.property Q.property.1]
  exact_mod_cast hn

end PiExponentJets.W22

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.NoetherianAmpleSerreVanishing
section
namespace OAI

namespace PiExponent.GeometrySupport.NoetherianAmpleSerreVanishing
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem ample_serre_vanishing
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : CategoryTheory.Abelian.Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor L n).obj M) q, x = 0 := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  cases isEmpty_or_nonempty X with
  | inl hX =>
      let : IsEmpty X := hX
      refine ⟨0, fun n _ q hq => ?_⟩
      let : ((moduleTwistFunctor L n).obj M).IsFinitePresentation :=
        FiniteGlobalPresentation.moduleTwist_isFinitePresentation L n M
      let : ((moduleTwistFunctor L n).obj M).IsQuasicoherent :=
        (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
          ((moduleTwistFunctor L n).obj M)).choose.isQuasicoherent
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
      exact PiExponentSeshadri.AffineSchemeCohomology.affine_ext_zero X
        ((moduleTwistFunctor L n).obj M) r
  | inr hX =>
      obtain ⟨d, hd, σ, hσ, s, hs, hclosed⟩ := L.ample_projective_sections_noetherian p hL
      let : Fintype σ := hσ
      let : Nonempty σ := by
        obtain ⟨x⟩ := hX
        have hx : x ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
          rw [hs]
          trivial
        obtain ⟨i, _⟩ := Opens.mem_iSup.mp hx
        exact ⟨i⟩
      let k : R →+* Γ(X, ⊤) :=
        p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
      let f : X ⟶ ProjectiveO1.projectiveSpace R σ := sectionsMorphism k s hs
      let : IsClosedImmersion f := hclosed
      let e := coordinateLineBundlePullbackIso (L.pow d) k s hs
      apply SerrePowerDescent.eventual_twist_ext_zero_of_power L d hd _ M
      intro A hA
      apply SerrePowerDescent.eventual_twist_ext_zero_of_lineIso e A
      apply ClosedImmersionSerreTransfer.eventual_twist_ext_zero_of_ambient f
        (ProjectiveO1.lineBundle (R := R) (σ := σ)) _ A
      intro N hN
      exact ProjectiveO1.serre_vanishing R σ N

theorem ample_serre_tensor_vanishing
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : cohomology (moduleTensor X M (modulePow X L.sheaf n)) q, x = 0 := by
  obtain ⟨N, hN⟩ := ample_serre_vanishing p L hL M
  refine ⟨N, fun n hn q hq => ?_⟩
  exact SerrePowerDescent.ext_zero_of_iso (moduleTwistPowerIso L M n) q (hN n hn q hq)

theorem ample_power_cohomology_zero
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L) :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : cohomology (modulePow X L.sheaf n) q, x = 0 := by
  let : (structureSheaf X).IsFinitePresentation :=
    LineBundleCoherent.structureSheaf_isFinitePresentation
  obtain ⟨N, hN⟩ := ample_serre_vanishing p L hL (structureSheaf X)
  refine ⟨N, fun n hn q hq => ?_⟩
  exact SerrePowerDescent.ext_zero_of_iso (moduleTwistUnitIso L n) q (hN n hn q hq)

end
end PiExponent.GeometrySupport.NoetherianAmpleSerreVanishing

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.SerreSectionLifting
section
namespace OAI

namespace PiExponent.GeometrySupport.SerreSectionLifting
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem globalSections_surjective_of_h1_zero
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hzero : ∀ x : cohomology S.X₁ 1, x = 0) :
    Function.Surjective (fun s : GlobalSections X S.X₂ => s ≫ S.g) := by
  intro s
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ (structureSheaf X) hS
    (Ext.mk₀ s) (n₁ := 1) rfl (hzero _)
  refine ⟨Ext.homEquiv₀ a, ?_⟩
  apply (Ext.mk₀_bijective (structureSheaf X) S.X₃).injective
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  exact ha

theorem eventual_twist_globalSections_surjective
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L)
    (S : ShortComplex X.Modules) (hS : S.ShortExact) [S.X₁.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (fun s : GlobalSections X ((moduleTwistFunctor L n).obj S.X₂) =>
        s ≫ (moduleTwistFunctor L n).map S.g) := by
  obtain ⟨N, hN⟩ := NoetherianAmpleSerreVanishing.ample_serre_vanishing p L hL S.X₁
  refine ⟨N, fun n hn => ?_⟩
  exact globalSections_surjective_of_h1_zero (S.map (moduleTwistFunctor L n))
    (moduleTwistFunctor_shortExact L n S hS) (hN n hn 1 (by decide))

end
end PiExponent.GeometrySupport.SerreSectionLifting

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.BlowupJetSurjectivity
section
namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport

variable {X B : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

def jetQuotient (I : X.IdealSheafData) : X.Modules :=
  (Scheme.Modules.pushforward I.subschemeι).obj (PiExponentSeshadri.IdealModule.unit I.subscheme)

def twistedIdeal (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ) : X.Modules :=
  (moduleTwistFunctor A n).obj (PiExponentSeshadri.IdealModule.closedModule (I ^ n))

def jetRestriction (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (s : GlobalSections X (modulePow X A.sheaf n)) :
    GlobalSections X ((moduleTwistFunctor A n).obj (jetQuotient (I ^ n))) :=
  s ≫ (moduleTwistUnitIso A n).inv ≫
    (moduleTwistFunctor A n).map (PiExponentSeshadri.IdealModule.structureMap (I ^ n).subschemeι)

theorem jetRestriction_surjective_of_h1_zero
    (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (hzero : ∀ x : cohomology (twistedIdeal I A n) 1, x = 0) :
    Function.Surjective (jetRestriction I A n) := by
  let S := ShortComplex.mk (PiExponentSeshadri.IdealModule.inclusion (I ^ n).subschemeι)
    (PiExponentSeshadri.IdealModule.structureMap (I ^ n).subschemeι) (kernel.condition _)
  have hS : S.ShortExact := PiExponentSeshadri.IdealModule.closedSequence_exact (I ^ n).subschemeι
  have hsurj := SerreSectionLifting.globalSections_surjective_of_h1_zero
    (S.map (moduleTwistFunctor A n)) (moduleTwistFunctor_shortExact A n S hS) hzero
  intro s
  obtain ⟨t, ht⟩ := hsurj s
  refine ⟨t ≫ (moduleTwistUnitIso A n).hom, ?_⟩
  change t ≫ (moduleTwistFunctor A n).map
    (PiExponentSeshadri.IdealModule.structureMap (I ^ n).subschemeι) = s at ht
  change (t ≫ (moduleTwistUnitIso A n).hom) ≫ (moduleTwistUnitIso A n).inv ≫ _ = s
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  exact ht

theorem eventual_jetRestriction_surjective_of_ample_comparison
    [IsNoetherian X]
    (f : B ⟶ X) (p : B ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (F : LineBundle B) (hF : LineBundle.IsAmple B F)
    {J : Type} (U : J → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : (⨆ i, U i) = ⊤)
    (hcomparison : ∃ N, ∀ n, N ≤ n → Nonempty
      (CechH1Transfer.SectionComparison U (fun i => f ⁻¹ᵁ U i)
        (twistedIdeal I A n) (modulePow B F.sheaf n))) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  obtain ⟨N₁, hN₁⟩ := NoetherianAmpleSerreVanishing.ample_power_cohomology_zero p F hF
  obtain ⟨N₂, hN₂⟩ := hcomparison
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  apply jetRestriction_surjective_of_h1_zero I A n
  let : (PiExponentSeshadri.IdealModule.closedModule (I ^ n)).IsFinitePresentation :=
    CompactJetIdeal.closedModule_isFinitePresentation (I ^ n)
  let : (twistedIdeal I A n).IsFinitePresentation :=
    FiniteGlobalPresentation.moduleTwist_isFinitePresentation A n _
  let : (twistedIdeal I A n).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (twistedIdeal I A n)).choose.isQuasicoherent
  obtain ⟨P⟩ := hN₂ n ((le_max_right _ _).trans hn)
  apply P.cohomology_one_zero hU hcover _ (hN₁ n ((le_max_left _ _).trans hn) 1 (by decide))
  exact f.iSup_preimage_eq_top hcover

end
end PiExponent.BlowupJetSurjectivity

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.GlobalBlowupJetSurjectivity
section
namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

def blowupBundle (I : X.IdealSheafData) (A : LineBundle X) :
    LineBundle (PiExponentSeshadri.BlowupGluing.scheme I) :=
  (PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I).tensor
    (A.pullback (PiExponentSeshadri.BlowupGluing.projection I))

theorem eventual_blowup_jetRestriction_surjective_of_section_comparison
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A))
    {J : Type} (U : J → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : (⨆ i, U i) = ⊤)
    (hcomparison : ∃ N, ∀ n, N ≤ n → Nonempty
      (CechH1Transfer.SectionComparison U
        (fun i => PiExponentSeshadri.BlowupGluing.projection I ⁻¹ᵁ U i)
        (twistedIdeal I A n)
        (modulePow (PiExponentSeshadri.BlowupGluing.scheme I) (blowupBundle I A).sheaf n))) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  exact eventual_jetRestriction_surjective_of_ample_comparison
    (PiExponentSeshadri.BlowupGluing.projection I)
    (PiExponentSeshadri.BlowupGluing.projection I ≫ p) I A (blowupBundle I A)
    hample U hU hcover hcomparison

end
end PiExponent.BlowupJetSurjectivity

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ReesSheafCechBase
section
namespace OAI

namespace PiExponent.ReesSheafCechBase
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open PiExponentSeshadri.ReesGrading PiExponentSeshadri.ModuleFlasque
open PiExponent.GeometrySupport
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
attribute [local instance] MvPolynomial.weightedGradedAlgebra
attribute [local irreducible] affineBlowup projection exceptionalLineBundle exceptionalInclusion exceptionalIdeal
  PiExponentSeshadri.Geometry.LineBundle.pow PiExponentSeshadri.Geometry.PresentsPullbackIdeal
  PiExponent.ExceptionalAffineChart.sectionsEquiv PiExponent.ExceptionalAffineChart.representedSectionsEquiv
attribute [local irreducible] PiExponent.ExceptionalRepresentedTypes.Frame
  PiExponent.ExceptionalRepresentedTypes.Sections PiExponent.ExceptionalRepresentedTypes.representedSectionsTyped
  PiExponent.ReesFrozenPower.pieceEquiv PiExponent.ReesFrozenPower.powerEquiv
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
local instance chartOpenImmersion (j : J) : IsOpenImmersion ((chartCover I).f (a j)) :=
  (chartCover I).map_prop (a j)

private abbrev chartMap {s : Finset J} (hs : s.Nonempty) :
    Spec (CommRingCat.of (ReesFrozenChart.coordinateRing I a s)) ⟶ affineBlowup I :=
  ReesFrozenChart.chart I a hs

private local instance frozenChartOpenImmersion {s : Finset J} (hs : s.Nonempty) :
    IsOpenImmersion (chartMap I a hs) :=
  ReesFrozenChart.instIsOpenImmersionChart I a hs

private abbrev schemeFreeOpen (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

abbrev exceptionalPower (n : ℕ) := ((exceptionalLineBundle I).pow n).sheaf

def opens (j : J) : (affineBlowup I).Opens := ((chartCover I).f (a j)).opensRange

omit [Fintype J] in
theorem tuple_mem (q : ℕ) (t : Fin (q + 1) → J) (k : Fin (q + 1)) : t k ∈ tupleSet t :=
  Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

omit [Fintype J] in
theorem tuple_nonempty (q : ℕ) (t : Fin (q + 1) → J) : (tupleSet t).Nonempty :=
  ⟨t 0, tuple_mem q t 0⟩

def freeOpenSectionsEquiv {X : Scheme} (U : X.Opens) (M : X.Modules) :
    (schemeFreeOpen X U ⟶ M) ≃+ Γ(M,U) :=
  { freeOpenEquiv X.ringCatSheaf M U with map_add' := fun _ _ => rfl }

def freeOpenHomCongr {X : Scheme} (M : X.Modules) {U V : X.Opens} (h : U = V) :
    (schemeFreeOpen X V ⟶ M) ≃+ (schemeFreeOpen X U ⟶ M) where
  toFun b := freeOpenMap X.ringCatSheaf (eqToHom h) ≫ b
  invFun b := freeOpenMap X.ringCatSheaf (eqToHom h.symm) ≫ b
  left_inv b := by
    subst h
    simp [freeOpenMap]
    erw [Category.id_comp, Category.id_comp]
  right_inv b := by
    subst h
    simp [freeOpenMap]
    erw [Category.id_comp, Category.id_comp]
  map_add' b c := Preadditive.comp_add (C := X.Modules) _ _ _ _ b c

theorem freeOpenHomCongr_restrict {X : Scheme} (M : X.Modules)
    {U U' V V' : X.Opens} (hU : U' = U) (hV : V' = V) (h : V ≤ U)
    (b : schemeFreeOpen X U ⟶ M) :
    freeOpenHomCongr M hV (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
      freeOpenMap X.ringCatSheaf (homOfLE (hV.le.trans (h.trans hU.ge))) ≫
        freeOpenHomCongr M hU b := by
  subst hU; subst hV
  simp [freeOpenHomCongr, freeOpenMap]
  erw [Category.id_comp]

theorem tupleOpen_eq (q : ℕ) (t : Fin (q + 1) → J) :
    (ReesFrozenChart.chartOpen I a (tuple_nonempty q t)).1 =
      CechHigher.intersection (opens I a) t := by
  change (chartMap I a (tuple_nonempty q t)).opensRange = _
  rw [ReesFrozenChart.chart_opensRange, ReesProductPowerSections.chartMorphism_opensRange]
  apply le_antisymm
  · apply le_iInf
    intro k
    exact Finset.inf_le (tuple_mem q t k)
  · apply Finset.le_inf
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact iInf_le (fun i => opens I a (t i)) k

def genericChartHomEquiv {s : Finset J} (hs : s.Nonempty) {p : J} (hp : p ∈ s)
    (L : PiExponentSeshadri.Geometry.LineBundle (affineBlowup I))
    (ι : L.sheaf ⟶ PiExponentSeshadri.Frames.O (affineBlowup I))
    (hL : PiExponentSeshadri.Geometry.PresentsPullbackIdeal
      (PiExponentSeshadri.IdealPullback.specIdeal I) (projection I) L ι)
    (e : ExceptionalRepresentedTypes.Frame (chartMap I a hs) L)
    (n : ℕ) :
    ExceptionalRepresentedTypes.Sections (chartMap I a hs) L n ≃+
      ReesLocalizedIntersections.Piece I a s n :=
  (ExceptionalRepresentedTypes.representedSectionsTyped I (projection I)
    (chartMap I a hs)
    (ReesFrozenChart.base I a s)
    (ReesFrozenChart.chart_projection I a hs) L ι hL e n).trans
      (ReesFrozenPower.pieceEquiv I a hp n).symm

attribute [local irreducible] genericChartHomEquiv

theorem chartFrameTyped_nonempty {s : Finset J} (hs : s.Nonempty)
    {p : J} (hp : p ∈ s) :
    Nonempty (ExceptionalRepresentedTypes.Frame (chartMap I a hs)
      (exceptionalLineBundle I)) := by
  exact ExceptionalRepresentedTypes.frame_nonempty_of_open
    (chartMap I a hs) (exceptionalLineBundle I)
    (U := (ReesFrozenChart.chartOpen I a hs).1) rfl
    (ReesFrozenChart.chartFrame_nonempty I a hs hp)

def chartFrameTyped {s : Finset J} (hs : s.Nonempty) {p : J} (hp : p ∈ s) :
    ExceptionalRepresentedTypes.Frame (chartMap I a hs) (exceptionalLineBundle I) :=
  (chartFrameTyped_nonempty I a hs hp).some

def chartHomEquiv {s : Finset J} (hs : s.Nonempty) {p : J} (hp : p ∈ s) (n : ℕ) :
    ExceptionalRepresentedTypes.Sections (chartMap I a hs)
      (exceptionalLineBundle I) n ≃+
      ReesLocalizedIntersections.Piece I a s n :=
  genericChartHomEquiv I a hs hp (exceptionalLineBundle I) (exceptionalInclusion I)
    (exceptional_presents I) (chartFrameTyped I a hs hp) n

theorem chartHomEquiv_pieceEquiv {s : Finset J} (hs : s.Nonempty)
    {p : J} (hp : p ∈ s) (n : ℕ)
    (b : ExceptionalRepresentedTypes.Sections (chartMap I a hs)
      (exceptionalLineBundle I) n) :
    ReesFrozenPower.pieceEquiv I a hp n (chartHomEquiv I a hs hp n b) =
      ExceptionalRepresentedTypes.representedSectionsTyped I (projection I)
        (chartMap I a hs)
        (ReesFrozenChart.base I a s)
        (ReesFrozenChart.chart_projection I a hs)
        (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I)
        (chartFrameTyped I a hs hp) n b := by
  unfold chartHomEquiv genericChartHomEquiv
  exact (ReesFrozenPower.pieceEquiv I a hp n).apply_symm_apply _

def tupleHomEquiv (n q : ℕ) (t : Fin (q + 1) → J) :
    (schemeFreeOpen (affineBlowup I) (CechHigher.intersection (opens I a) t) ⟶
      exceptionalPower I n) ≃+ ReesLocalizedIntersections.Piece I a (tupleSet t) n :=
  (ExceptionalRepresentedTypes.transportSections
    (chartMap I a (tuple_nonempty q t)) (exceptionalLineBundle I) n
    (tupleOpen_eq I a q t)).trans
      (chartHomEquiv I a (tuple_nonempty q t) (tuple_mem q t 0) n)

private local instance cochainAddCommGroup (n q : ℕ) :
    AddCommGroup
      (CechHigher.Cochain (affineBlowup I).ringCatSheaf (opens I a) (exceptionalPower I n) q) :=
  inferInstanceAs (AddCommGroup (∀ t : Fin (q + 1) → J,
    schemeFreeOpen (affineBlowup I) (CechHigher.intersection (opens I a) t) ⟶
      exceptionalPower I n))

def cochainEquiv (n q : ℕ) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    CechHigher.Cochain (affineBlowup I).ringCatSheaf (opens I a) (exceptionalPower I n) q ≃+
      GradedCech.Cochain (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem n q := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  letI (t : Fin (q + 1) → J) : AddCommGroup
      (freeOpen (affineBlowup I).ringCatSheaf (CechHigher.intersection (opens I a) t) ⟶
        exceptionalPower I n) :=
    Preadditive.homGroup (C := (affineBlowup I).Modules) _ _
  exact AddEquiv.piCongrRight (fun t => tupleHomEquiv I a n q t)

theorem tuple_isAffine (q : ℕ) (t : Fin (q + 1) → J) :
    IsAffineOpen (CechHigher.intersection (opens I a) t) := by
  rw [← tupleOpen_eq I a q t]
  exact (ReesFrozenChart.chartOpen I a (tuple_nonempty q t)).property

omit [Fintype J] [DecidableEq J] in

theorem iSup_opens (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    (⨆ j, opens I a j) = ⊤ := ReesFiniteCover.iSup_generator_opensRange I a ha

end
end PiExponent.ReesSheafCechBase

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesSectionInclusion
section
namespace OAI

namespace PiExponent.ReesSectionInclusion
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ReesGrading PiExponentSeshadri.ModuleFlasque
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.GeometrySupport PiExponent.ReesSheafCechBase
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
attribute [local irreducible] affineBlowup projection exceptionalLineBundle exceptionalInclusion exceptionalIdeal
  PiExponentSeshadri.Geometry.LineBundle.pow PiExponentSeshadri.Geometry.PresentsPullbackIdeal
  PiExponent.ExceptionalAffineChart.sectionsEquiv PiExponent.ExceptionalAffineChart.representedSectionsEquiv
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)

private abbrev chartMap {s : Finset J} (hs : s.Nonempty) :
    Spec (CommRingCat.of (ReesFrozenChart.coordinateRing I a s)) ⟶ affineBlowup I :=
  ReesFrozenChart.chart I a hs

private local instance chartOpenImmersion {s : Finset J} (hs : s.Nonempty) :
    IsOpenImmersion (chartMap I a hs) :=
  ReesFrozenChart.instIsOpenImmersionChart I a hs

private theorem transported_augmentation (n : ℕ)
    (f : freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n)
    (t : Fin 1 → J) :
    ExceptionalRepresentedTypes.transportSections
      (chartMap I a (tuple_nonempty 0 t)) (exceptionalLineBundle I) n
      (tupleOpen_eq I a 0 t)
      (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
        (exceptionalPower I n) ⊤ (fun _ => le_top) f t) =
    freeOpenMap (affineBlowup I).ringCatSheaf (homOfLE le_top) ≫ f := by
  change (PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor (affineBlowup I).ringCatSheaf).map
      (eqToHom (tupleOpen_eq I a 0 t)) ≫
    (PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor (affineBlowup I).ringCatSheaf).map
      (homOfLE _) ≫ f = _
  erw [← Category.assoc, ← Functor.map_comp]
  rfl

def HasFrozenValues (n : ℕ)
    (u : freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n) (r : R) : Prop :=
  ∀ t : Fin 1 → J,
    (ReesFrozenPower.pieceEquiv I a (tuple_mem 0 t 0) n
      (tupleHomEquiv I a n 0 t
        (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
          (exceptionalPower I n) ⊤ (fun _ => le_top) u t))).val =
      ReesFrozenChart.base I a (tupleSet t) r

theorem section_chart_inclusion (n : ℕ)
    (u : freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n)
    (r : R) (hvalue : HasFrozenValues I a n u r) (t : Fin 1 → J) :
    ExceptionalAffineChart.functionsOnOpenEquiv
      (chartMap I a (tuple_nonempty 0 t))
      ((affineBlowup I).presheaf.map (homOfLE le_top).op
        ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app ⊤
          (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u))) =
      ReesFrozenChart.base I a (tupleSet t) r := by
  have h := hvalue t
  change (ReesFrozenPower.pieceEquiv I a (tuple_mem 0 t 0) n
    (chartHomEquiv I a (tuple_nonempty 0 t) (tuple_mem 0 t 0) n
      (ExceptionalRepresentedTypes.transportSections
        (chartMap I a (tuple_nonempty 0 t)) (exceptionalLineBundle I) n
        (tupleOpen_eq I a 0 t)
        (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
          (exceptionalPower I n) ⊤ (fun _ => le_top)
          (u) t)))).val = _ at h
  rw [chartHomEquiv_pieceEquiv] at h
  erw [ExceptionalRepresentedTypes.representedSectionsTyped_apply,
    ExceptionalAffineChart.representedSectionsEquiv_apply] at h
  erw [transported_augmentation I a n u t] at h
  erw [freeOpenEquiv_naturality] at h
  have hn := CategoryTheory.congr_fun
    ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).mapPresheaf.naturality
      (homOfLE (show (chartMap I a (tuple_nonempty 0 t)).opensRange ≤ ⊤ from le_top)).op)
    (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u)
  change (idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app _
      ((exceptionalPower I n).presheaf.map (homOfLE le_top).op
        (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u)) =
    (affineBlowup I).presheaf.map (homOfLE le_top).op
      ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app ⊤
        (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u)) at hn
  change ExceptionalAffineChart.functionsOnOpenEquiv _
    ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app _
      ((exceptionalPower I n).presheaf.map (homOfLE le_top).op
        (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u))) = _ at h
  rw [hn] at h
  exact h

theorem section_inclusion
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (u : freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n)
    (r : R) (hvalue : HasFrozenValues I a n u r) :
    (idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app ⊤
      (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u) =
    (projection I).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
  apply (O (affineBlowup I)).isSheaf.section_ext
  intro x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ((iSup_opens I a ha).ge (Set.mem_univ x))
  let t : Fin 1 → J := fun _ => j
  have heq : (chartMap I a (tuple_nonempty 0 t)).opensRange = opens I a j := by
    change (ReesFrozenChart.chartOpen I a (tuple_nonempty 0 t)).1 = _
    rw [tupleOpen_eq]
    simp only [CechHigher.intersection, t, iInf_const]
  refine ⟨(chartMap I a (tuple_nonempty 0 t)).opensRange, le_top,
    heq.ge hj, ?_⟩
  apply (ExceptionalAffineChart.functionsOnOpenEquiv
    (chartMap I a (tuple_nonempty 0 t))).injective
  exact (section_chart_inclusion I a n u r hvalue t).trans
    (ExceptionalAffineChart.functionsOnOpenEquiv_pullback (projection I)
      (chartMap I a (tuple_nonempty 0 t))
      (ReesFrozenChart.base I a (tupleSet t))
      (ReesFrozenChart.chart_projection I a (tuple_nonempty 0 t)) r).symm

end
end PiExponent.ReesSectionInclusion

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ExceptionalTypedTransportNaturality
section
namespace OAI

namespace PiExponent.ExceptionalRepresentedTypes
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
variable {A B : Type} [CommRing A] [CommRing B] {Y : Scheme}
variable (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (j' : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j']
  (θ : A →+* B) (hchart : Spec.map (CommRingCat.ofHom θ) ≫ j = j')

theorem transportSections_restrict (L : LineBundle Y) (n : ℕ)
    {U V : Y.Opens} (hU : j.opensRange = U) (hV : j'.opensRange = V)
    (hVU : V ≤ U) (b : freeOpen Y.ringCatSheaf U ⟶ (L.pow n).sheaf) :
    transportSections j' L n hV (freeOpenMap Y.ringCatSheaf (homOfLE hVU) ≫ b) =
      restrictSections j j' θ hchart L n (transportSections j L n hU b) := by
  subst U V
  simp [transportSections, restrictSections, freeOpenMap]
  change (𝟙 _ ≫ (freeOpenMap Y.ringCatSheaf (homOfLE hVU) ≫ b)) =
    freeOpenMap Y.ringCatSheaf (homOfLE hVU) ≫ (𝟙 _ ≫ b)
  exact (Category.id_comp _).trans
    (congrArg (fun c => freeOpenMap Y.ringCatSheaf (homOfLE hVU) ≫ c)
      (Category.id_comp b).symm)

end
end PiExponent.ExceptionalRepresentedTypes

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ReesSheafCechNaturality
section
namespace OAI

namespace PiExponent.ReesSheafCechNaturality
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ReesGrading PiExponentSeshadri.ModuleFlasque
open PiExponent.GeometrySupport
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
open PiExponent.ReesSheafCechBase PiExponent.ReesFrozenChart
open PiExponent.ReesFrozenPower
attribute [local instance] MvPolynomial.weightedGradedAlgebra
attribute [local irreducible] affineBlowup projection exceptionalLineBundle exceptionalInclusion exceptionalIdeal
  PiExponentSeshadri.Geometry.LineBundle.pow PiExponentSeshadri.Geometry.PresentsPullbackIdeal
  PiExponent.ExceptionalAffineChart.sectionsEquiv PiExponent.ExceptionalAffineChart.representedSectionsEquiv
attribute [local irreducible] PiExponent.ExceptionalRepresentedTypes.Frame
  PiExponent.ExceptionalRepresentedTypes.Sections
  PiExponent.ExceptionalRepresentedTypes.representedSectionsTyped
  PiExponent.ExceptionalRepresentedTypes.restrictSections
  PiExponent.ExceptionalRepresentedTypes.transportSections
  PiExponent.ReesFrozenPower.pieceEquiv PiExponent.ReesFrozenPower.powerEquiv
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)

private abbrev chartMap {s : Finset J} (hs : s.Nonempty) :
    Spec (CommRingCat.of (coordinateRing I a s)) ⟶ affineBlowup I :=
  chart I a hs

private local instance frozenChartOpenImmersion {s : Finset J} (hs : s.Nonempty) :
    IsOpenImmersion (chartMap I a hs) :=
  ReesFrozenChart.instIsOpenImmersionChart I a hs

private abbrev schemeFreeOpen (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

theorem chartOpen_le {s t : Finset J} (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) :
    (chartOpen I a ht).1 ≤ (chartOpen I a hs).1 :=
  ExceptionalAffineChart.opensRange_le (chartMap I a hs) (chartMap I a ht)
    (restriction I a hst)
    (ReesFrozenChart.restriction_chart I a hs ht hst)

theorem chartHomEquiv_restrict {s t : Finset J} (hs : s.Nonempty) (ht : t.Nonempty)
    {p r : J} (hp : p ∈ s) (hr : r ∈ t) (hst : s ⊆ t) (n : ℕ)
    (b : ExceptionalRepresentedTypes.Sections (chartMap I a hs) (exceptionalLineBundle I) n) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    chartHomEquiv I a ht hr n
      (ExceptionalRepresentedTypes.restrictSections (chartMap I a hs) (chartMap I a ht)
        (restriction I a hst) (restriction_chart I a hs ht hst)
        (exceptionalLineBundle I) n b) =
      GradedCech.setRestriction (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem hst n (chartHomEquiv I a hs hp n b) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply (pieceEquiv I a hr n).injective
  apply Subtype.ext
  rw [chartHomEquiv_pieceEquiv, pieceEquiv_restriction I a hp hr hst n,
    chartHomEquiv_pieceEquiv]
  exact ExceptionalRepresentedTypes.representedSectionsTyped_restrict
    (chartMap I a hs) (chartMap I a ht) (restriction I a hst)
    (restriction_chart I a hs ht hst) I (projection I)
    (base I a s) (chart_projection I a hs) (exceptionalLineBundle I)
    (exceptionalInclusion I) (exceptional_presents I) (chartFrameTyped I a hs hp)
    (base I a t) (chart_projection I a ht) (chartFrameTyped I a ht hr) n b

theorem tupleHomEquiv_restrict (n q : ℕ) (t : Fin (q + 2) → J) (k : Fin (q + 2))
    (b : schemeFreeOpen (affineBlowup I)
      (CechHigher.intersection (opens I a) (t ∘ k.succAbove)) ⟶ exceptionalPower I n) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    tupleHomEquiv I a n (q+1) t
      (CechOne.restrictHom _ (CechHigher.faceLE (opens I a) t k) b) =
      GradedCech.setRestriction (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) n
        (tupleHomEquiv I a n q (t ∘ k.succAbove) b) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  change chartHomEquiv I a _ _ n
    (ExceptionalRepresentedTypes.transportSections
      (chartMap I a (tuple_nonempty (q+1) t)) (exceptionalLineBundle I) n
      (tupleOpen_eq I a (q+1) t)
      (freeOpenMap _ (homOfLE (CechHigher.faceLE (opens I a) t k)) ≫ b)) = _
  rw [ExceptionalRepresentedTypes.transportSections_restrict
    (chartMap I a (tuple_nonempty q (t ∘ k.succAbove)))
    (chartMap I a (tuple_nonempty (q+1) t))
    (restriction I a (tupleSet_comp_subset t k.succAbove))
    (restriction_chart I a (tuple_nonempty q (t ∘ k.succAbove))
      (tuple_nonempty (q+1) t) (tupleSet_comp_subset t k.succAbove))
    (exceptionalLineBundle I) n
    (tupleOpen_eq I a q (t ∘ k.succAbove)) (tupleOpen_eq I a (q+1) t)
    (CechHigher.faceLE (opens I a) t k) b]
  exact chartHomEquiv_restrict I a (tuple_nonempty q (t ∘ k.succAbove))
    (tuple_nonempty (q+1) t) (tuple_mem q (t ∘ k.succAbove) 0)
    (tuple_mem (q+1) t 0) (tupleSet_comp_subset t k.succAbove) n _

theorem cochainEquiv_differential (n q : ℕ)
    (c : CechHigher.Cochain (affineBlowup I).ringCatSheaf (opens I a) (exceptionalPower I n) q) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    cochainEquiv I a n (q+1) (CechHigher.differential _ (opens I a) (exceptionalPower I n) c) =
      GradedCech.differential (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem n (cochainEquiv I a n q c) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  funext t
  let : AddCommGroup (ReesLocalizedIntersections.Piece I a (tupleSet t) n) :=
    AddSubgroup.toAddCommGroup _
  let : AddCommGroup
      (freeOpen (affineBlowup I).ringCatSheaf (CechHigher.intersection (opens I a) t) ⟶
        exceptionalPower I n) :=
    Preadditive.homGroup (C := (affineBlowup I).Modules) _ _
  change tupleHomEquiv I a n (q+1) t
    (∑ k : Fin (q+2), (-1 : ℤ)^k.val •
      CechOne.restrictHom _ (CechHigher.faceLE (opens I a) t k) (c (t ∘ k.succAbove))) = _
  exact AddEquivSignedSum.map_signed_sum_eq
    (A := (schemeFreeOpen (affineBlowup I)
      (CechHigher.intersection (opens I a) t) ⟶ exceptionalPower I n))
    (B := ReesLocalizedIntersections.Piece I a (tupleSet t) n)
    (tupleHomEquiv I a n (q+1) t) q
    (fun k => CechOne.restrictHom _ (CechHigher.faceLE (opens I a) t k)
      (c (t ∘ k.succAbove)))
    (fun k => GradedCech.setRestriction (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) n
      (tupleHomEquiv I a n q (t ∘ k.succAbove) (c (t ∘ k.succAbove))))
    (fun k => tupleHomEquiv_restrict I a n q t k (c (t ∘ k.succAbove)))

end
end PiExponent.ReesSheafCechNaturality

end OAI
end
