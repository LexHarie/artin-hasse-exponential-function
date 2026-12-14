-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B017
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import OAI.Cluster.B013
import SupportCore
import OAI.Cluster.B016

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ProjectiveLaurentTransitions
section
namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveLaurentTransitions
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
variable {ι R : Type*} [Fintype ι] [CommRing R]

def standardExponent (i : ι) (d : ℤ) : ι → ℤ := fun k => if k = i then d else 0

omit [Fintype ι] in
@[simp] theorem standardExponent_self (i : ι) (d : ℤ) : standardExponent i d i = d := by
  simp [standardExponent]

omit [Fintype ι] in
@[simp] theorem standardExponent_other (i k : ι) (d : ℤ) (hk : k ≠ i) :
    standardExponent i d k = 0 := by simp [standardExponent, hk]

def zeroDegreeExponent (i : ι) : ({j : ι // j ≠ i} → ℤ) →+ (ι → ℤ) where
  toFun b := (fullEncode i 0 b).val
  map_zero' := by
    funext k
    by_cases hk : k = i
    · subst k; simp
    · exact fullEncode_other i 0 0 ⟨k, hk⟩
  map_add' a b := by
    funext k
    by_cases hk : k = i
    · subst k; simp [fullEncode_self, Finset.sum_add_distrib, add_comm]
    · change (fullEncode i 0 (a + b)).val (⟨k, hk⟩ : {j : ι // j ≠ i}) = _
      rw [fullEncode_other i 0 (a + b) ⟨k, hk⟩]
      change a ⟨k, hk⟩ + b ⟨k, hk⟩ = (fullEncode i 0 a).val k + (fullEncode i 0 b).val k
      rw [show (fullEncode i 0 a).val k = a ⟨k, hk⟩ from fullEncode_other i 0 a ⟨k, hk⟩,
        show (fullEncode i 0 b).val k = b ⟨k, hk⟩ from fullEncode_other i 0 b ⟨k, hk⟩]

theorem zeroDegreeExponent_injective (i : ι) : Function.Injective (zeroDegreeExponent i) := by
  intro a b h
  funext j
  have hj := congrFun h j.val
  simpa only [zeroDegreeExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fullEncode_other] using hj

theorem fullEncode_eq_standard_add (i : ι) (d : ℤ)
    (b : {j : ι // j ≠ i} → ℤ) :
    (fullEncode i d b).val = standardExponent i d + zeroDegreeExponent i b := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [zeroDegreeExponent, sub_eq_add_neg]
  · simp only [Pi.add_apply, standardExponent_other i k d hk, zero_add]
    exact (fullEncode_other i d b ⟨k, hk⟩).trans (fullEncode_other i 0 b ⟨k, hk⟩).symm

theorem zeroDegreeExponent_coordinate (i : ι) (j : {j : ι // j ≠ i}) :
    zeroDegreeExponent i (natExponentHom i (Finsupp.single j 1)) =
      standardExponent j.val 1 - standardExponent i 1 := by
  classical
  funext k
  by_cases hk : k = i
  · subst k
    simp [zeroDegreeExponent, fullEncode_self, natExponentHom, standardExponent,
      Ne.symm j.property, Finsupp.single_apply]
  · change (fullEncode i 0 _).val k = _
    rw [show (fullEncode i 0 _).val k =
      natExponentHom i (Finsupp.single j 1) ⟨k, hk⟩ from fullEncode_other i 0 _ ⟨k, hk⟩]
    simp [natExponentHom, standardExponent, hk, Finsupp.single_apply, Subtype.ext_iff, eq_comm]

abbrev FullGroupAlgebra := AddMonoidAlgebra R (ι → ℤ)

def chartToFull (i : ι) : chartGroupAlgebra (R := R) i →+* FullGroupAlgebra (ι := ι) (R := R) :=
  AddMonoidAlgebra.mapDomainRingHom R (zeroDegreeExponent i)

theorem chartToFull_injective (i : ι) : Function.Injective (chartToFull (R := R) i) :=
  AddMonoidAlgebra.mapDomain_injective (zeroDegreeExponent_injective i)

def laurentToFull (d : ℤ) : Laurent ι R d →+ FullGroupAlgebra (ι := ι) (R := R) :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    (Finsupp.mapDomain.addMonoidHom (fun a : Monomial ι d => a.val))

theorem laurentToFull_injective (d : ℤ) : Function.Injective (laurentToFull (ι := ι) (R := R) d) :=
  AddMonoidAlgebra.coeffAddEquiv.symm.injective.comp
    (Finsupp.mapDomain_injective Subtype.val_injective)

@[simp] theorem laurentToFull_single (d : ℤ) (a : Monomial ι d) (r : R) :
    laurentToFull d (Finsupp.single a r) = AddMonoidAlgebra.single a.val r := by
  simp [laurentToFull]

theorem laurentToFull_groupAlgebraToLaurent (i : ι) (d : ℤ)
    (p : chartGroupAlgebra (R := R) i) :
    laurentToFull d (groupAlgebraToLaurent i d p) =
      AddMonoidAlgebra.single (standardExponent i d) 1 * chartToFull i p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | single a r =>
      change laurentToFull d (Finsupp.domCongr (fullExponentEquiv i d) (Finsupp.single a r)) = _
      simp [chartToFull, laurentToFull_single,
        fullExponentEquiv, AddMonoidAlgebra.single_mul_single]
      exact congrArg (fun exponent => AddMonoidAlgebra.single exponent r)
        (fullEncode_eq_standard_add i d a)

def overlapToFull (i : ι) (s : Finset {j : ι // j ≠ i}) :
    Localization.Away (chartProduct (R := R) i s) →+* FullGroupAlgebra (ι := ι) (R := R) :=
  (chartToFull i).comp (overlapToGroupAlgebra i s)

theorem overlapToFull_injective (i : ι) (s : Finset {j : ι // j ≠ i}) :
    Function.Injective (overlapToFull (R := R) i s) :=
  (chartToFull_injective i).comp (overlapToGroupAlgebra_injective i s)

@[simp] theorem laurentToFull_overlapLaurent (i : ι) (d : ℤ)
    (s : Finset {j : ι // j ≠ i}) (z : Localization.Away (chartProduct (R := R) i s)) :
    laurentToFull d (overlapLaurent i d s z) =
      AddMonoidAlgebra.single (standardExponent i d) 1 * overlapToFull i s z :=
  laurentToFull_groupAlgebraToLaurent i d _

@[simp] theorem overlapToFull_X (i : ι) (s : Finset {j : ι // j ≠ i})
    (k : {j : ι // j ≠ i}) :
    overlapToFull (R := R) i s (algebraMap _ _ (MvPolynomial.X (R := R) k)) =
      AddMonoidAlgebra.single (standardExponent k.val 1 - standardExponent i 1) 1 := by
  simp [overlapToFull, chartToFull, zeroDegreeExponent_coordinate]

@[simp] theorem overlapToFull_C (i : ι) (s : Finset {j : ι // j ≠ i}) (r : R) :
    overlapToFull (R := R) i s (algebraMap _ _ (MvPolynomial.C (σ := {j : ι // j ≠ i}) r)) =
      AddMonoidAlgebra.single 0 r := by
  simp only [overlapToFull, RingHom.comp_apply, overlapToGroupAlgebra_base]
  change AddMonoidAlgebra.mapDomain (zeroDegreeExponent i)
    (AddMonoidAlgebra.mapDomain (natExponentHom i) (AddMonoidAlgebra.single 0 r)) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
  simp only [map_zero]

theorem overlapToFull_natural_of_generators (i j : ι)
    (s : Finset {k : ι // k ≠ i}) (t : Finset {k : ι // k ≠ j})
    (f : Localization.Away (chartProduct (R := R) i s) →+*
      Localization.Away (chartProduct (R := R) j t))
    (hC : ∀ r : R, overlapToFull j t
      (f (algebraMap _ _ (MvPolynomial.C (σ := {k : ι // k ≠ i}) r))) =
        AddMonoidAlgebra.single 0 r)
    (hX : ∀ k : {k : ι // k ≠ i}, overlapToFull j t
      (f (algebraMap _ _ (MvPolynomial.X (R := R) k))) =
        AddMonoidAlgebra.single (standardExponent k.val 1 - standardExponent i 1) 1) :
    (overlapToFull j t).comp f = overlapToFull i s := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (chartProduct (R := R) i s))
  apply MvPolynomial.ringHom_ext
  · intro r
    simpa only [RingHom.comp_apply, overlapToFull_C] using hC r
  · intro k
    simpa only [RingHom.comp_apply, overlapToFull_X] using hX k

theorem overlapLaurent_change_pivot (i j : ι) (d : ℤ)
    (s : Finset {k : ι // k ≠ i}) (t : Finset {k : ι // k ≠ j})
    (f : Localization.Away (chartProduct (R := R) i s) →+*
      Localization.Away (chartProduct (R := R) j t))
    (hf : (overlapToFull j t).comp f = overlapToFull i s)
    (u : Localization.Away (chartProduct (R := R) j t))
    (hu : overlapToFull j t u =
      AddMonoidAlgebra.single (standardExponent i d - standardExponent j d) 1)
    (z : Localization.Away (chartProduct (R := R) i s)) :
    overlapLaurent j d t (u * f z) = overlapLaurent i d s z := by
  apply laurentToFull_injective d
  rw [laurentToFull_overlapLaurent, laurentToFull_overlapLaurent, map_mul, hu, ← mul_assoc,
    AddMonoidAlgebra.single_mul_single]
  have he : standardExponent j d + (standardExponent i d - standardExponent j d) =
      standardExponent i d := by abel
  rw [he, one_mul]
  have hz := RingHom.congr_fun hf z
  change overlapToFull j t (f z) = overlapToFull i s z at hz
  rw [hz]

theorem overlapLaurent_change_pivot_pow (i j : ι) (n : ℕ)
    (s : Finset {k : ι // k ≠ i}) (t : Finset {k : ι // k ≠ j})
    (f : Localization.Away (chartProduct (R := R) i s) →+*
      Localization.Away (chartProduct (R := R) j t))
    (hf : (overlapToFull j t).comp f = overlapToFull i s)
    (u : Localization.Away (chartProduct (R := R) j t))
    (hu : overlapToFull j t u =
      AddMonoidAlgebra.single (standardExponent i 1 - standardExponent j 1) 1)
    (z : Localization.Away (chartProduct (R := R) i s)) :
    overlapLaurent j (n : ℤ) t (u ^ n * f z) = overlapLaurent i (n : ℤ) s z := by
  apply overlapLaurent_change_pivot i j (n : ℤ) s t f hf (u ^ n) _ z
  rw [map_pow, hu, AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  funext k
  simp [standardExponent, mul_sub]

def fullMonomialUnit (a : ι → ℤ) : (FullGroupAlgebra (ι := ι) (R := R))ˣ where
  val := AddMonoidAlgebra.single a 1
  inv := AddMonoidAlgebra.single (-a) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single]; simp only [add_neg_cancel, one_mul]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single]; simp only [neg_add_cancel, one_mul]; rfl

def fullMonomialUnits : Multiplicative (ι → ℤ) →* (FullGroupAlgebra (ι := ι) (R := R))ˣ where
  toFun a := fullMonomialUnit a.toAdd
  map_one' := by apply Units.ext; rfl
  map_mul' a b := by
    apply Units.ext
    change AddMonoidAlgebra.single (a.toAdd + b.toAdd) 1 =
      AddMonoidAlgebra.single a.toAdd 1 * AddMonoidAlgebra.single b.toAdd 1
    rw [AddMonoidAlgebra.single_mul_single, one_mul]

omit [Fintype ι] in

theorem fullMonomialUnit_zpow (a : ι → ℤ) (d : ℤ) :
    fullMonomialUnit (R := R) (d • a) = (fullMonomialUnit a) ^ d := by
  have h := map_zpow (fullMonomialUnits (ι := ι) (R := R)) (Multiplicative.ofAdd a) d
  exact h

theorem map_coordinate_unit_zpow (j : ι) (t : Finset {k : ι // k ≠ j})
    (u : (Localization.Away (chartProduct (R := R) j t))ˣ) (a : ι → ℤ)
    (hu : overlapToFull j t (u : Localization.Away (chartProduct (R := R) j t)) =
      AddMonoidAlgebra.single a 1) (d : ℤ) :
    overlapToFull j t (↑(u ^ d) : Localization.Away (chartProduct (R := R) j t)) =
      AddMonoidAlgebra.single (d • a) 1 := by
  have h : Units.map (overlapToFull j t).toMonoidHom u = fullMonomialUnit a :=
    Units.ext hu
  calc
    _ = ↑((Units.map (overlapToFull j t).toMonoidHom u) ^ d) := by
      exact congrArg
        (fun v : (FullGroupAlgebra (ι := ι) (R := R))ˣ =>
          (v : FullGroupAlgebra (ι := ι) (R := R)))
        (map_zpow (Units.map (overlapToFull j t).toMonoidHom) u d)
    _ = ↑((fullMonomialUnit (R := R) a) ^ d) := by rw [h]
    _ = _ := by rw [← fullMonomialUnit_zpow]; rfl

theorem overlapLaurent_change_pivot_zpow (i j : ι) (d : ℤ)
    (s : Finset {k : ι // k ≠ i}) (t : Finset {k : ι // k ≠ j})
    (f : Localization.Away (chartProduct (R := R) i s) →+*
      Localization.Away (chartProduct (R := R) j t))
    (hf : (overlapToFull j t).comp f = overlapToFull i s)
    (u : (Localization.Away (chartProduct (R := R) j t))ˣ)
    (hu : overlapToFull j t (u : Localization.Away (chartProduct (R := R) j t)) =
      AddMonoidAlgebra.single (standardExponent i 1 - standardExponent j 1) 1)
    (z : Localization.Away (chartProduct (R := R) i s)) :
    overlapLaurent j d t ((↑(u ^ d) : Localization.Away (chartProduct (R := R) j t)) * f z) = overlapLaurent i d s z := by
  apply overlapLaurent_change_pivot i j d s t f hf
    (↑(u ^ d) : Localization.Away (chartProduct (R := R) j t)) _ z
  rw [map_coordinate_unit_zpow j t u _ hu d]
  congr 1
  funext k
  simp [standardExponent, mul_sub]

theorem overlapToFull_ratio (i j k : ι) (t : Finset {l : ι // l ≠ j})
    (x y yinv : Localization.Away (chartProduct (R := R) j t))
    (hx : overlapToFull j t x =
      AddMonoidAlgebra.single (standardExponent k 1 - standardExponent j 1) 1)
    (hy : overlapToFull j t y =
      AddMonoidAlgebra.single (standardExponent i 1 - standardExponent j 1) 1)
    (hinv : y * yinv = 1) :
    overlapToFull j t (x * yinv) =
      AddMonoidAlgebra.single (standardExponent k 1 - standardExponent i 1) 1 := by
  have hcancel := congrArg (overlapToFull j t) hinv
  rw [map_mul, hy, map_one] at hcancel
  have hunit : IsUnit (AddMonoidAlgebra.single
      (standardExponent i 1 - standardExponent j 1) (1 : R)) :=
    (fullMonomialUnit (R := R) (standardExponent i 1 - standardExponent j 1)).isUnit
  have hi : overlapToFull j t yinv = AddMonoidAlgebra.single
      (standardExponent j 1 - standardExponent i 1) 1 := by
    apply hunit.mul_left_cancel
    rw [hcancel, AddMonoidAlgebra.single_mul_single]
    have he : standardExponent i 1 - standardExponent j 1 +
        (standardExponent j 1 - standardExponent i 1) = 0 := by abel
    rw [he, one_mul]
    rfl
  rw [map_mul, hx, hi, AddMonoidAlgebra.single_mul_single]
  have he : standardExponent k 1 - standardExponent j 1 +
      (standardExponent j 1 - standardExponent i 1) =
      standardExponent k 1 - standardExponent i 1 := by abel
  rw [he, one_mul]

end
end PiExponent.GeometrySupport.ProjectiveLaurentTransitions

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.CompactJetIdeal
section
namespace OAI

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace PiExponent.CompactJetIdeal

universe u
variable {U X S : Scheme.{u}}

def extend (I : U.IdealSheafData) (j : U ⟶ X) : X.IdealSheafData := I.map j

theorem restrict_extend (I : U.IdealSheafData) (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] : (extend I j).comap j = I := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hsq : IsPullback I.subschemeι (𝟙 I.subscheme) j (I.subschemeι ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have h := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (I.subschemeι ≫ j) I.subschemeι (𝟙 I.subscheme) j hsq W
  simpa only [Scheme.IdealSheafData.ker_subschemeι, extend, Scheme.IdealSheafData.map] using h.symm

theorem section_isClosedImmersion (π : X ⟶ S) [IsSeparated π]
    (p : S ⟶ X) (hp : p ≫ π = 𝟙 S) : IsClosedImmersion p := by
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  exact IsClosedImmersion.of_comp p π

theorem image_support_isClosed {J : Type*} [Finite J]
    (I : U.IdealSheafData) (j : U ⟶ X)
    (π : X ⟶ S) [IsSeparated π]
    (p : J → (S ⟶ U)) (hp : ∀ a, (p a ≫ j) ≫ π = 𝟙 S)
    (hsupport : (I.support : Set U) = ⋃ a, Set.range (p a)) :
    IsClosed (j '' (I.support : Set U)) := by
  have heq : j '' (I.support : Set U) = ⋃ a, Set.range (p a ≫ j) := by
    rw [hsupport, Set.image_iUnion]
    congr 1
    funext a
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [heq]
  apply isClosed_iUnion_of_finite
  intro a
  have := section_isClosedImmersion π (p a ≫ j) (hp a)
  exact (p a ≫ j).isClosedEmbedding.isClosed_range

theorem support_extend {J : Type*} [Finite J]
    (I : U.IdealSheafData) (j : U ⟶ X) [QuasiCompact j]
    (π : X ⟶ S) [IsSeparated π]
    (p : J → (S ⟶ U)) (hp : ∀ a, (p a ≫ j) ≫ π = 𝟙 S)
    (hsupport : (I.support : Set U) = ⋃ a, Set.range (p a)) :
    ((extend I j).support : Set X) = j '' (I.support : Set U) := by
  change ((I.map j).support : Set X) = _
  rw [Scheme.IdealSheafData.support_map]
  exact (image_support_isClosed I j π p hp hsupport).closure_eq

theorem restrict_eq_top_of_disjoint (I : X.IdealSheafData)
    {V : Scheme.{u}} (f : V ⟶ X)
    (havoid : ∀ v, f v ∉ I.support) : I.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff (I.comap f)).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext v
  exact ⟨fun h => (havoid v h).elim, False.elim⟩

abbrev affineBlowup {R : Type u} [CommRing R] (I : Ideal R) : Scheme.{u} :=
  PiExponentSeshadri.ReesGrading.affineBlowup I

end PiExponent.CompactJetIdeal
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.BlowupSchemeExt
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri

namespace SpecMaps
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

def coordinate (f : X ⟶ Spec R) : R ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ f.appTop

lemma coordinate_ext {f g : X ⟶ Spec R} (h : coordinate f = coordinate g) : f = g :=
  (ΓSpec.adjunction.homEquiv X (Opposite.op R)).symm.injective
    (Opposite.unop_injective h)

@[simp] lemma coordinate_comp (f : X ⟶ Y) (g : Y ⟶ Spec R) :
    coordinate (f ≫ g) = coordinate g ≫ f.appTop := by
  simp [coordinate]

@[simp] lemma coordinate_spec (f : R ⟶ S) : coordinate (Spec.map f) = f ≫ (Scheme.ΓSpecIso S).inv := by
  simp [coordinate]

@[simp] lemma coordinate_comp_spec (f : X ⟶ Spec S) (g : R ⟶ S) :
    coordinate (f ≫ Spec.map g) = g ≫ coordinate f := by
  simp [coordinate]

lemma factor (f : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map (coordinate f) = f := by
  unfold coordinate
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

lemma preimage_basicOpen (f : X ⟶ Spec R) (a : R) :
    f ⁻¹ᵁ PrimeSpectrum.basicOpen a = X.basicOpen (coordinate f a) := by
  conv_lhs => rw [← factor f]
  erw [Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen]
  exact Scheme.toSpecΓ_preimage_basicOpen _ _

lemma isUnit_of_basicOpen_eq_top (a : Γ(X, ⊤)) (h : X.basicOpen a = ⊤) : IsUnit a := by
  apply RingedSpace.isUnit_of_isUnit_germ X.toLocallyRingedSpace.toRingedSpace ⊤ a
  intro x hx
  apply (Scheme.mem_basicOpen X a x hx).mp
  rw [h]
  trivial

lemma isUnit_coordinate_of_preimage_top (f : X ⟶ Spec R) (a : R)
    (h : f ⁻¹ᵁ PrimeSpectrum.basicOpen a = ⊤) : IsUnit (coordinate f a) := by
  apply isUnit_of_basicOpen_eq_top
  rwa [preimage_basicOpen] at h

lemma ideal_unit_generator (I : Ideal R) (f : X ⟶ Spec R)
    (hI : I.map (coordinate f).hom = ⊤) (x : X) :
    ∃ a : I, x ∈ f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val := by
  by_contra! hn
  have hle : I ≤ (f x).asIdeal := by
    intro a ha
    exact not_not.mp (hn ⟨a, ha⟩)
  have hmap : I.map (coordinate f).hom ≤ (X.toSpecΓ x).asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have hm := hle ha
    rw [← factor f, Scheme.Hom.comp_apply, Spec.map_apply] at hm
    exact hm
  rw [hI] at hmap
  exact (X.toSpecΓ x).isPrime.ne_top (top_unique hmap)

end SpecMaps

namespace SchematicExt
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
variable {W X Y Z : Scheme.{u}}

lemma ext_of_ker_eq_bot_of_isSeparated {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (ι : W ⟶ X) (hι : ι.ker = ⊥) (hU : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let U' : Over Z := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let ι' : U' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := ‹_›
  let l : U' ⟶ equalizer f' g' := equalizer.lift ι' (by ext1; exact hU)
  have hl : l.left ≫ (equalizer.ι f' g').left = ι := by
    change (l ≫ equalizer.ι f' g').left = ι
    exact congrArg (fun k : U' ⟶ X' => k.left) (equalizer.lift_ι ι' _)
  have hk : (equalizer.ι f' g').left.ker = ⊥ := by
    apply bot_unique
    calc _ ≤ (l.left ≫ (equalizer.ι f' g').left).ker := l.left.le_ker_comp _
         _ = ⊥ := by rw [hl, hι]
  have : IsIso (equalizer.ι f' g').left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  rw [← cancel_epi (equalizer.ι f' g').left]
  exact congr($(equalizer.condition f' g').left)

lemma basicOpen_ker_eq_bot [IsAffine X] (r : Γ(X, ⊤)) (hr : IsRegular r) :
    (X.basicOpen r).ι.ker = ⊥ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  apply bot_unique
  apply ((X.basicOpen r).ι.ideal_ker_le ⟨⊤, isAffineOpen_top X⟩).trans
  apply le_of_eq
  rw [RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  have hinj : Function.Injective (algebraMap Γ(X, ⊤) Γ(X.basicOpen r, ⊤)) :=
    IsLocalization.injective (Γ(X.basicOpen r, ⊤))
      (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hr))
  apply hinj
  change (algebraMap Γ(X, ⊤) Γ(X.basicOpen r, ⊤)) x = 0 at hx
  simpa only [map_zero] using hx

end SchematicExt

end PiExponentSeshadri

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.ShiftedFreeGrading
section
namespace OAI

namespace PiExponent.ShiftedFreeGrading
noncomputable section
open scoped BigOperators
open DirectSum
variable {A J σA : Type*} [AddCommGroup A] [Fintype J]
  [SetLike σA A] [AddSubgroupClass σA A]
  (𝒜 : ℤ → σA) [DirectSum.Decomposition 𝒜] (w : J → ℤ)

def piece (d : ℤ) : AddSubgroup (J → A) where
  carrier := {f | ∀ j, f j ∈ 𝒜 (d - w j)}
  zero_mem' := fun _j => zero_mem _
  add_mem' := fun hf hg j => add_mem (hf j) (hg j)
  neg_mem' := fun hf j => neg_mem (hf j)

def component (f : J → A) (d : ℤ) : piece 𝒜 w d :=
  ⟨fun j => (DirectSum.decompose 𝒜 (f j) (d - w j) : A),
    fun j => (DirectSum.decompose 𝒜 (f j) (d - w j)).property⟩

def support (f : J → A) : Finset ℤ := by
  classical
  exact Finset.univ.biUnion fun j =>
    (DirectSum.decompose 𝒜 (f j)).support.image (fun d => d + w j)

theorem component_eq_zero_of_not_mem (f : J → A) (d : ℤ)
    (hd : d ∉ support 𝒜 w f) : component 𝒜 w f d = 0 := by
  classical
  apply Subtype.ext
  funext j
  change (DirectSum.decompose 𝒜 (f j) (d - w j) : A) = 0
  have hh : d - w j ∉ (DirectSum.decompose 𝒜 (f j)).support := by
    intro h
    apply hd
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨d - w j, h, sub_add_cancel _ _⟩⟩
  rw [DFinsupp.notMem_support_iff.mp hh]
  rfl

def decompositionMap : (J → A) →+ ⨁ d, piece 𝒜 w d where
  toFun f := DFinsupp.mk' (component 𝒜 w f)
    (Trunc.mk ⟨(support 𝒜 w f).val, fun d => by
      classical
      by_cases hd : d ∈ support 𝒜 w f
      · exact Or.inl hd
      · exact Or.inr (component_eq_zero_of_not_mem 𝒜 w f d hd)⟩)
  map_zero' := by
    ext d j
    change (DirectSum.decompose 𝒜 (0 : A) (d - w j) : A) = 0
    rw [DirectSum.decompose_zero]
    rfl
  map_add' f g := by
    ext d j
    change (DirectSum.decompose 𝒜 (f j + g j) (d - w j) : A) =
      (DirectSum.decompose 𝒜 (f j) (d - w j) : A) +
      (DirectSum.decompose 𝒜 (g j) (d - w j) : A)
    rw [DirectSum.decompose_add]
    rfl

@[simp] theorem decompositionMap_apply (f : J → A) (d : ℤ) (j : J) :
    (decompositionMap 𝒜 w f d : J → A) j =
      (DirectSum.decompose 𝒜 (f j) (d - w j) : A) := rfl

theorem decompositionMap_injective : Function.Injective (decompositionMap 𝒜 w) := by
  intro f g h
  funext j
  apply (DirectSum.decompose 𝒜).injective
  ext d
  have hh := congrArg (fun z : ⨁ d, piece 𝒜 w d => (z (d + w j) : J → A) j) h
  change (DirectSum.decompose 𝒜 (f j) (d + w j - w j) : A) =
    (DirectSum.decompose 𝒜 (g j) (d + w j - w j) : A) at hh
  rw [show d + w j - w j = d by omega] at hh
  exact hh

theorem decompositionMap_homogeneous (d : ℤ) (f : piece 𝒜 w d) :
    decompositionMap 𝒜 w f.val = DirectSum.of (fun d => piece 𝒜 w d) d f := by
  classical
  ext e j
  by_cases he : d = e
  · subst e
    rw [DirectSum.of_eq_same]
    exact DirectSum.decompose_of_mem_same 𝒜 (f.property j)
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)]
    change (DirectSum.decompose 𝒜 (f.val j) (e - w j) : A) = 0
    exact DirectSum.decompose_of_mem_ne 𝒜 (f.property j) (by omega)

instance decomposition : DirectSum.Decomposition (piece 𝒜 w) := by
  classical
  have hr : (decompositionMap 𝒜 w).comp (DirectSum.coeAddMonoidHom (piece 𝒜 w)) =
      AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro d f
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.id_apply, decompositionMap_homogeneous]
  apply DirectSum.Decomposition.ofAddHom (piece 𝒜 w) (decompositionMap 𝒜 w) ?_ hr
  apply AddMonoidHom.ext
  intro f
  apply decompositionMap_injective 𝒜 w
  exact DFunLike.congr_fun hr (decompositionMap 𝒜 w f)

@[simp] theorem decompose_apply (f : J → A) (d : ℤ) (j : J) :
    (DirectSum.decompose (piece 𝒜 w) f d : J → A) j =
      (DirectSum.decompose 𝒜 (f j) (d - w j) : A) := rfl

end
end PiExponent.ShiftedFreeGrading

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.GradedSerre
section
namespace OAI

namespace PiExponent.GradedSerre

noncomputable section
open scoped BigOperators

variable {R M ι σ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [DecidableEq ι] [SetLike σ M] [AddSubmonoidClass σ M]
  (𝓜 : ι → σ) [DirectSum.Decomposition 𝓜]

theorem span_homogeneous_eq (K : Submodule R M) (hK : K.IsHomogeneous 𝓜) :
    Submodule.span R {x : M | x ∈ K ∧ ∃ d, x ∈ 𝓜 d} = K := by
  classical
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun x hx => hx.1)
  · intro x hx
    rw [← DirectSum.sum_support_decompose 𝓜 x]
    apply Submodule.sum_mem
    intro d hd
    exact Submodule.subset_span ⟨hK d hx, d, (DirectSum.decompose 𝓜 x d).property⟩

theorem exists_finite_homogeneous_generators (K : Submodule R M)
    (hK : K.IsHomogeneous 𝓜) (hfg : K.FG) :
    ∃ (s : Finset M) (degree : s → ι),
      (∀ j : s, j.val ∈ K ∧ j.val ∈ 𝓜 (degree j)) ∧
      Submodule.span R (s : Set M) = K := by
  classical
  have hspan := span_homogeneous_eq 𝓜 K hK
  have hfg' : (Submodule.span R {x : M | x ∈ K ∧ ∃ d, x ∈ 𝓜 d}).FG := by
    rwa [hspan]
  obtain ⟨s, hs, hspan'⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg'
  have hdegree : ∀ j : s, ∃ d, j.val ∈ K ∧ j.val ∈ 𝓜 d := by
    intro j
    obtain ⟨hj, d, hd⟩ := hs j.property
    exact ⟨d, hj, hd⟩
  choose degree hdegree using hdegree
  exact ⟨s, degree, hdegree, hspan'.symm.trans hspan⟩

theorem exists_homogeneous_free_cover [Module.Finite R M] :
    ∃ (s : Finset M) (degree : s → ι),
      (∀ j : s, j.val ∈ 𝓜 (degree j)) ∧
      Function.Surjective (Fintype.linearCombination R (fun j : s => j.val)) := by
  classical
  have htop : (⊤ : Submodule R M).IsHomogeneous 𝓜 := fun _ _ _ => trivial
  obtain ⟨s, d, hs, hspan⟩ := exists_finite_homogeneous_generators 𝓜 ⊤ htop
    Module.Finite.fg_top
  refine ⟨s, d, fun j => (hs j).2, ?_⟩
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  have hr : Set.range (fun j : s => j.val) = (s : Set M) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact j.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hr]
  exact hspan

theorem kernel_homogeneous
    {N τ : Type*} [AddCommMonoid N] [Module R N]
    [SetLike τ N] [AddSubmonoidClass τ N]
    (𝓝 : ι → τ) [DirectSum.Decomposition 𝓝]
    (f : M →ₗ[R] N)
    (hf : ∀ d x, f (DirectSum.decompose 𝓜 x d : M) =
      (DirectSum.decompose 𝓝 (f x) d : N)) :
    f.ker.IsHomogeneous 𝓜 := by
  intro d x hx
  change f (DirectSum.decompose 𝓜 x d : M) = 0
  rw [hf, LinearMap.mem_ker.mp hx, DirectSum.decompose_zero]
  rfl

theorem exists_finite_homogeneous_relations [IsNoetherianRing R] [Module.Finite R M]
    {N τ : Type*} [AddCommMonoid N] [Module R N]
    [SetLike τ N] [AddSubmonoidClass τ N]
    (𝓝 : ι → τ) [DirectSum.Decomposition 𝓝]
    (f : M →ₗ[R] N)
    (hf : ∀ d x, f (DirectSum.decompose 𝓜 x d : M) =
      (DirectSum.decompose 𝓝 (f x) d : N)) :
    ∃ (s : Finset M) (degree : s → ι),
      (∀ j : s, f j.val = 0 ∧ j.val ∈ 𝓜 (degree j)) ∧
      Submodule.span R (s : Set M) = f.ker := by
  obtain ⟨s, d, hs, hspan⟩ := exists_finite_homogeneous_generators 𝓜 f.ker
    (kernel_homogeneous 𝓜 𝓝 f hf) (IsNoetherian.noetherian f.ker)
  exact ⟨s, d, fun j => ⟨LinearMap.mem_ker.mp (hs j).1, (hs j).2⟩, hspan⟩

section IntegerGrading
variable {A P σA σP : Type*} [Ring A] [AddCommGroup P] [Module A P]
  [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σP P] [AddSubgroupClass σP P]
  (𝒜 : ℤ → σA) (𝓟 : ℤ → σP)
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition 𝓟]
  [SetLike.GradedSMul 𝒜 𝓟]

theorem decompose_smul_homogeneous {m : P} {w : ℤ} (hm : m ∈ 𝓟 w)
    (a : A) (d : ℤ) :
    (DirectSum.decompose 𝓟 (a • m) d : P) =
      (DirectSum.decompose 𝒜 a (d - w) : A) • m := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
      rename_i k
      have ham : (a : A) • m ∈ 𝓟 (k + w) :=
        SetLike.GradedSMul.smul_mem a.property hm
      by_cases h : k + w = d
      · have hk : k = d - w := by omega
        rw [← h, DirectSum.decompose_of_mem_same 𝓟 ham]
        rw [show k + w - w = k by omega, DirectSum.decompose_of_mem_same 𝒜 a.property]
      · rw [DirectSum.decompose_of_mem_ne 𝓟 ham h,
          DirectSum.decompose_of_mem_ne 𝒜 a.property (by omega), zero_smul]
  | add a b ha hb =>
      simp only [add_smul, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
      rw [ha, hb]

theorem free_cover_degree_compatible {J : Type*} [Fintype J]
    (w : J → ℤ) (v : J → P) (hv : ∀ j, v j ∈ 𝓟 (w j))
    (d : ℤ) (a : J → A) :
    Fintype.linearCombination A v
        (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w) a d : J → A) =
      (DirectSum.decompose 𝓟 (Fintype.linearCombination A v a) d : P) := by
  classical
  simp only [Fintype.linearCombination_apply, DirectSum.decompose_sum,
    DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ShiftedFreeGrading.decompose_apply]
  exact (decompose_smul_homogeneous 𝒜 𝓟 (hv j) (a j) d).symm

theorem exists_graded_free_map (K : Submodule A P) (hK : K.IsHomogeneous 𝓟)
    (hfg : K.FG) :
    ∃ (n : ℕ) (w : Fin n → ℤ) (f : (Fin n → A) →ₗ[A] P),
      LinearMap.range f = K ∧
      ∀ d x, f (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w) x d : Fin n → A) =
        (DirectSum.decompose 𝓟 (f x) d : P) := by
  classical
  obtain ⟨s, degree, hs, hspan⟩ := exists_finite_homogeneous_generators 𝓟 K hK hfg
  let e : s ≃ Fin s.card := s.equivFin
  let v : Fin s.card → P := fun j => (e.symm j).val
  let w : Fin s.card → ℤ := fun j => degree (e.symm j)
  refine ⟨s.card, w, Fintype.linearCombination A v, ?_, ?_⟩
  · rw [Fintype.range_linearCombination]
    have hv : Set.range v = (s : Set P) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact (e.symm j).property
      · intro hx
        refine ⟨e ⟨x, hx⟩, ?_⟩
        simp only [v, Equiv.symm_apply_apply]
    rw [hv]
    exact hspan
  · exact free_cover_degree_compatible 𝒜 𝓟 w v (fun j => (hs (e.symm j)).2)

instance shiftedFreeGradedSMul [SetLike.GradedMonoid 𝒜] {J : Type*} [Fintype J]
    (w : J → ℤ) : SetLike.GradedSMul 𝒜 (ShiftedFreeGrading.piece 𝒜 w) where
  smul_mem := by
    intro i d a f ha hf j
    change a * f j ∈ 𝒜 (i + d - w j)
    have h : a * f j ∈ 𝒜 (i + (d - w j)) :=
      SetLike.GradedMul.mul_mem ha (hf j)
    convert h using 1
    congr 1
    omega

theorem exists_graded_free_presentation [SetLike.GradedMonoid 𝒜]
    [IsNoetherianRing A] [Module.Finite A P] :
    ∃ (n₀ n₁ : ℕ) (w₀ : Fin n₀ → ℤ) (w₁ : Fin n₁ → ℤ)
      (f₀ : (Fin n₀ → A) →ₗ[A] P)
      (f₁ : (Fin n₁ → A) →ₗ[A] (Fin n₀ → A)),
      Function.Surjective f₀ ∧ LinearMap.range f₁ = f₀.ker ∧
      (∀ d x, f₀ (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₀) x d : Fin n₀ → A) =
        (DirectSum.decompose 𝓟 (f₀ x) d : P)) ∧
      (∀ d x, f₁ (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₁) x d : Fin n₁ → A) =
        (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₀) (f₁ x) d : Fin n₀ → A)) := by
  classical
  have htop : (⊤ : Submodule A P).IsHomogeneous 𝓟 := fun _ _ _ => trivial
  obtain ⟨n₀, w₀, f₀, hf₀, hg₀⟩ := exists_graded_free_map 𝒜 𝓟 ⊤ htop Module.Finite.fg_top
  have hker := kernel_homogeneous (ShiftedFreeGrading.piece 𝒜 w₀) 𝓟 f₀ hg₀
  obtain ⟨n₁, w₁, f₁, hf₁, hg₁⟩ := exists_graded_free_map 𝒜
    (ShiftedFreeGrading.piece 𝒜 w₀) f₀.ker hker (IsNoetherian.noetherian f₀.ker)
  exact ⟨n₀, n₁, w₀, w₁, f₀, f₁, LinearMap.range_eq_top.mp hf₀, hf₁, hg₀, hg₁⟩

end IntegerGrading

section FreeTwistCech
open ProjectiveMonomialCech ProjectiveMonomialCechHigher
variable {J C B : Type*} [Fintype J] [Fintype C] [AddCommGroup B]

theorem eventually_free_twist_cech_exact (w : J → ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ,
      ∀ c : (j : J) → Cochain C (Laurent C B ((n : ℤ) - w j)) (q + 1),
      (∀ j, Regular (c j)) → (∀ j, differential (c j) = 0) →
      ∃ b : (j : J) → Cochain C (Laurent C B ((n : ℤ) - w j)) q,
        (∀ j, Regular (b j)) ∧ (∀ j, differential (b j) = c j) := by
  classical
  let N : ℕ := ∑ j, (w j).toNat
  have hN (j : J) : w j ≤ (N : ℤ) := by
    calc
      w j ≤ ((w j).toNat : ℤ) := by omega
      _ ≤ (N : ℤ) := by
        exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le ((w i).toNat))
          (Finset.mem_univ j))
  refine ⟨N, ?_⟩
  intro n hn q c hc hz
  have hnonneg (j : J) : 0 ≤ (n : ℤ) - w j := by
    have hj := hN j
    have hn' : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  choose b hb hdb using fun j =>
    nonnegative_twist_cech_exact_all_positive (hnonneg j) (c j) (hc j) (hz j)
  exact ⟨b, hb, hdb⟩

theorem compatible_vertices_are_polynomial [Nonempty C] {d : ℤ} (hd : 0 ≤ d)
    (c : C → Laurent C B d) (hc : ∀ j, RegularOn {j} (c j))
    (heq : ∀ i j, c i = c j) :
    ∃ f : Laurent C B d, RegularOn ∅ f ∧ ∀ j, c j = f := by
  classical
  let p : C := Classical.choice inferInstance
  refine ⟨c p, ?_, fun j => heq j p⟩
  intro a ha k hk
  obtain ⟨j, hj⟩ := exists_nonnegative_coordinate hd a
  have hcoeff : c j a ≠ 0 := by rw [heq j p]; exact ha
  have hkj := hc j a hcoeff k hk
  have hkj' : k = j := hkj
  exact False.elim ((not_lt_of_ge hj) (hkj' ▸ hk))

end FreeTwistCech

end
end PiExponent.GradedSerre

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesPolynomialPresentation
section
namespace OAI

namespace PiExponent.ReesPolynomialPresentation
noncomputable section
open scoped BigOperators
open Polynomial PiExponentSeshadri.ReesGrading
variable {R J : Type*} [CommRing R] (I : Ideal R) (a : J → I)

def presentation : MvPolynomial J R →ₐ[R] reesAlgebra I :=
  MvPolynomial.aeval (fun j => generator I (a j))

@[simp] theorem presentation_X (j : J) : presentation I a (MvPolynomial.X j) = generator I (a j) :=
  MvPolynomial.aeval_X _ _

theorem presentation_monomial_mem (b : J →₀ ℕ) (r : R) :
    presentation I a (MvPolynomial.monomial b r) ∈ piece I b.degree := by
  classical
  rw [presentation, MvPolynomial.aeval_monomial]
  have hp : (∏ j ∈ b.support, generator I (a j) ^ b j) ∈ piece I b.degree := by
    have h := SetLike.prod_mem_graded (piece I) (fun j => b j)
      (fun j => generator I (a j) ^ b j) (F := b.support)
      (fun j _ => by simpa using SetLike.pow_mem_graded (b j) (generator_mem I (a j)))
    change (∏ j ∈ b.support, generator I (a j) ^ b j) ∈ piece I (∑ j ∈ b.support, b j)
    exact h
  have hr : algebraMap R (reesAlgebra I) r ∈ piece I 0 := by
    simp [mem_piece]
  simpa only [zero_add, Finsupp.prod] using SetLike.mul_mem_graded hr hp

theorem presentation_homogeneous_mem {n : ℕ} {p : MvPolynomial J R}
    (hp : p.IsHomogeneous n) : presentation I a p ∈ piece I n := by
  classical
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using (piece I n).zero_mem
  | add p q hp hq ihp ihq => simpa only [map_add] using (piece I n).add_mem ihp ihq
  | monomial b r hb =>
      have hb' : b.degree = n := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hb]
      simpa only [hb'] using presentation_monomial_mem I a b r

theorem evaluation_presentation (p : MvPolynomial J R) :
    evaluation I (presentation I a p) = MvPolynomial.eval (fun j => (a j).val) p := by
  have h : (evaluation I).comp (presentation I a).toRingHom =
      (MvPolynomial.eval₂Hom (RingHom.id R) (fun j => (a j).val)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [presentation, evaluation]
    · intro j
      simp [presentation, evaluation_generator]
  exact DFunLike.congr_fun h p

theorem homogeneous_piece_surjective
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (z : piece I n) :
    ∃ p : MvPolynomial J R, p.IsHomogeneous n ∧ presentation I a p = z.val := by
  have hz : (((z.val : reesAlgebra I) : R[X]).coeff n) ∈
      (Ideal.span (Set.range fun j => (a j).val)) ^ n := by
    rw [ha]
    exact z.val.property n
  obtain ⟨p, hp, heval⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous
    (fun j => (a j).val) _).mp hz
  refine ⟨p, hp, ?_⟩
  have hmem := presentation_homogeneous_mem I a hp
  apply Subtype.ext
  rw [(mem_piece I n _).mp hmem, (mem_piece I n _).mp z.property]
  congr 1
  have h := evaluation_presentation I a p
  rw [evaluation, RingHom.comp_apply, AlgHom.toRingHom_eq_coe] at h
  change Polynomial.eval 1 ((presentation I a p : reesAlgebra I) : R[X]) = _ at h
  rw [(mem_piece I n _).mp hmem] at h
  simpa only [Polynomial.eval_monomial, one_pow, mul_one] using h.trans heval

theorem presentation_surjective
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    Function.Surjective (presentation I a) := by
  classical
  intro z
  have hn (n : ℕ) := homogeneous_piece_surjective I a ha n (component I n z)
  choose p hp hpres using hn
  refine ⟨∑ n ∈ ((z : reesAlgebra I) : R[X]).support, p n, ?_⟩
  rw [map_sum]
  simp_rw [hpres]
  apply Subtype.ext
  change (reesAlgebra I).val (∑ n ∈ ((z : reesAlgebra I) : R[X]).support,
    (component I n z).val) = (z : R[X])
  rw [map_sum]
  exact ((z : R[X]).as_sum_support).symm

@[instance_reducible]
def presentationAlgebra : Algebra (MvPolynomial J R) (reesAlgebra I) :=
  (presentation I a).toRingHom.toAlgebra

theorem finite_presented_module
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    letI := presentationAlgebra I a
    Module.Finite (MvPolynomial J R) (reesAlgebra I) := by
  let := presentationAlgebra I a
  exact Module.Finite.of_surjective
    (Algebra.linearMap (MvPolynomial J R) (reesAlgebra I)) (presentation_surjective I a ha)

theorem exists_finite_presentation [IsNoetherianRing R] :
    ∃ (s : Finset R) (a : s → I),
      (∀ j : s, (a j).val = j.val) ∧
      Ideal.span (Set.range fun j => (a j).val) = I ∧
      Function.Surjective (presentation I a) ∧
      ∀ n (z : piece I n), ∃ p : MvPolynomial s R,
        p.IsHomogeneous n ∧ presentation I a p = z.val := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let a : s → I := fun j => ⟨j.val, by
    rw [← hs]
    exact Submodule.subset_span j.property⟩
  have ha : Ideal.span (Set.range fun j => (a j).val) = I := by
    simpa only [a, Subtype.range_coe_subtype, Finset.setOfPred_mem] using hs
  exact ⟨s, a, fun _ => rfl, ha, presentation_surjective I a ha,
    homogeneous_piece_surjective I a ha⟩

end
end PiExponent.ReesPolynomialPresentation

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.GradedLocalizationExact
section
namespace OAI

namespace PiExponent.GradedLocalizationExact

noncomputable section

variable {R M N P σR σM σN σP : Type*}
  [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [SetLike σR R]
  [SetLike σM M] [AddSubgroupClass σM M]
  [SetLike σN N] [AddSubgroupClass σN N]
  [SetLike σP P] [AddSubgroupClass σP P]

def powerDenominator (a : R) (n : ℕ) : Submonoid.powers a :=
  ⟨a ^ n, ⟨n, rfl⟩⟩

@[simp] theorem powerDenominator_val (a : R) (n : ℕ) :
    (powerDenominator a n : R) = a ^ n := rfl

@[simp] theorem powerDenominator_zero (a : R) : powerDenominator a 0 = 1 := by
  apply Subtype.ext
  simp [powerDenominator]

theorem powerDenominator_add (a : R) (n k : ℕ) :
    powerDenominator a (n + k) = powerDenominator a n * powerDenominator a k := by
  apply Subtype.ext
  exact pow_add a n k

def fraction (a : R) (m : M) (n : ℕ) : LocalizedModule (Submonoid.powers a) M :=
  LocalizedModule.mk m (powerDenominator a n)

@[simp] theorem fraction_zero (a : R) (n : ℕ) : fraction a (0 : M) n = 0 :=
  LocalizedModule.zero_mk _

@[simp] theorem fraction_neg (a : R) (m : M) (n : ℕ) :
    fraction a (-m) n = -fraction a m n := LocalizedModule.mk_neg

theorem fraction_add (a : R) (m m' : M) (n k : ℕ) :
    fraction a m n + fraction a m' k =
      fraction a (a ^ k • m + a ^ n • m') (n + k) := by
  simp only [fraction, powerDenominator_add, LocalizedModule.mk_add_mk,
    Submonoid.smul_def, powerDenominator_val]

theorem fraction_cancel (a : R) (m : M) (n k : ℕ) :
    fraction a (a ^ k • m) (n + k) = fraction a m n := by
  simpa only [fraction, powerDenominator_add, Submonoid.smul_def,
    powerDenominator_val] using
    LocalizedModule.mk_cancel_common_right (powerDenominator a n) (powerDenominator a k) m

theorem fraction_eq_zero (a : R) (m : M) (n : ℕ) :
    fraction a m n = 0 ↔ ∃ k : ℕ, a ^ k • m = 0 := by
  rw [← fraction_zero a 0, fraction, fraction, LocalizedModule.mk_eq]
  simp only [powerDenominator_zero, one_smul, smul_zero]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := s.property
    refine ⟨k, ?_⟩
    simpa only [Submonoid.smul_def, ← hk] using hs
  · rintro ⟨k, hk⟩
    exact ⟨powerDenominator a k, hk⟩

variable (𝒜 : ℤ → σR) (𝓜 : ℤ → σM)
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedSMul 𝒜 𝓜]
  (a : R) (e : ℤ) (ha : a ∈ 𝒜 e)

omit [AddSubgroupClass σM M] in
include ha in
theorem power_smul_mem {d : ℤ} {m : M} (hm : m ∈ 𝓜 d) (n : ℕ) :
    a ^ n • m ∈ 𝓜 (d + (n : ℤ) * e) := by
  have h := SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded n ha) hm
  simpa only [nsmul_eq_mul, vadd_eq_add, add_comm] using h

def degreePiece (d : ℤ) : AddSubgroup (LocalizedModule (Submonoid.powers a) M) where
  carrier := {z | ∃ (n : ℕ) (m : M), m ∈ 𝓜 (d + (n : ℤ) * e) ∧ z = fraction a m n}
  zero_mem' := ⟨0, 0, zero_mem _, (fraction_zero a 0).symm⟩
  add_mem' := by
    rintro z z' ⟨n, m, hm, rfl⟩ ⟨k, m', hm', rfl⟩
    refine ⟨n + k, a ^ k • m + a ^ n • m', ?_, fraction_add a m m' n k⟩
    apply add_mem
    · have h := power_smul_mem 𝒜 𝓜 a e ha hm k
      convert h using 1
      push_cast
      ring_nf
    · have h := power_smul_mem 𝒜 𝓜 a e ha hm' n
      convert h using 1
      push_cast
      ring_nf
  neg_mem' := by
    rintro z ⟨n, m, hm, rfl⟩
    exact ⟨n, -m, neg_mem hm, (fraction_neg a m n).symm⟩

@[simp] theorem mem_degreePiece (d : ℤ) (z : LocalizedModule (Submonoid.powers a) M) :
    z ∈ degreePiece 𝒜 𝓜 a e ha d ↔
      ∃ (n : ℕ) (m : M), m ∈ 𝓜 (d + (n : ℤ) * e) ∧ z = fraction a m n := Iff.rfl

def localizedMap (f : M →ₗ[R] N) :
    LocalizedModule (Submonoid.powers a) M →ₗ[R] LocalizedModule (Submonoid.powers a) N :=
  IsLocalizedModule.map (Submonoid.powers a) (LocalizedModule.mkLinearMap _ M)
    (LocalizedModule.mkLinearMap _ N) f

@[simp] theorem localizedMap_fraction (f : M →ₗ[R] N) (m : M) (n : ℕ) :
    localizedMap a f (fraction a m n) = fraction a (f m) n :=
  IsLocalizedModule.map_LocalizedModules _ f m _

variable (𝓝 : ℤ → σN) [SetLike.GradedSMul 𝒜 𝓝]

def pieceMap (d : ℤ) (f : M →ₗ[R] N)
    (hf : ∀ i m, m ∈ 𝓜 i → f m ∈ 𝓝 i) :
    degreePiece 𝒜 𝓜 a e ha d →+ degreePiece 𝒜 𝓝 a e ha d where
  toFun z := ⟨localizedMap a f z.val, by
    obtain ⟨n, m, hm, hz⟩ := z.property
    refine ⟨n, f m, hf _ _ hm, ?_⟩
    rw [hz, localizedMap_fraction]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' z z' := Subtype.ext (map_add _ _ _)

@[simp] theorem pieceMap_coe (d : ℤ) (f : M →ₗ[R] N)
    (hf : ∀ i m, m ∈ 𝓜 i → f m ∈ 𝓝 i)
    (z : degreePiece 𝒜 𝓜 a e ha d) :
    (pieceMap 𝒜 𝓜 a e ha 𝓝 d f hf z).val = localizedMap a f z.val := rfl

section Decomposition
variable [DirectSum.Decomposition 𝓜] [DirectSum.Decomposition 𝓝]

theorem preserves_of_compatible (f : M →ₗ[R] N)
    (hf : ∀ i x, f (DirectSum.decompose 𝓜 x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N)) :
    ∀ i m, m ∈ 𝓜 i → f m ∈ 𝓝 i := by
  intro i m hm
  have h := hf i m
  rw [DirectSum.decompose_of_mem_same 𝓜 hm] at h
  exact h.symm ▸ (DirectSum.decompose 𝓝 (f m) i).property

theorem homogeneous_preimage (f : M →ₗ[R] N)
    (hf : ∀ i x, f (DirectSum.decompose 𝓜 x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N))
    {d : ℤ} {y : N} (hy : y ∈ 𝓝 d) (hrange : y ∈ LinearMap.range f) :
    ∃ x : M, x ∈ 𝓜 d ∧ f x = y := by
  obtain ⟨x, hx⟩ := hrange
  refine ⟨DirectSum.decompose 𝓜 x d, (DirectSum.decompose 𝓜 x d).property, ?_⟩
  rw [hf, hx, DirectSum.decompose_of_mem_same 𝓝 hy]

theorem pieceMap_surjective (d : ℤ) (f : M →ₗ[R] N)
    (hf : ∀ i x, f (DirectSum.decompose 𝓜 x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N)) (hsurj : Function.Surjective f) :
    Function.Surjective
      (pieceMap 𝒜 𝓜 a e ha 𝓝 d f (preserves_of_compatible 𝓜 𝓝 f hf)) := by
  intro z
  obtain ⟨n, y, hy, hz⟩ := z.property
  obtain ⟨x, hx, hxy⟩ := homogeneous_preimage 𝓜 𝓝 f hf hy (hsurj y)
  refine ⟨⟨fraction a x n, n, x, hx, rfl⟩, ?_⟩
  apply Subtype.ext
  change localizedMap a f (fraction a x n) = z.val
  rw [localizedMap_fraction, hxy, ← hz]

variable (𝓟 : ℤ → σP) [SetLike.GradedSMul 𝒜 𝓟] [DirectSum.Decomposition 𝓟]

theorem pieceMap_exact (d : ℤ) (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : ∀ i x, f (DirectSum.decompose 𝓜 x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N))
    (hg : ∀ i x, g (DirectSum.decompose 𝓝 x i : N) =
      (DirectSum.decompose 𝓟 (g x) i : P))
    (hex : Function.Exact f g) :
    Function.Exact
      (pieceMap 𝒜 𝓜 a e ha 𝓝 d f (preserves_of_compatible 𝓜 𝓝 f hf))
      (pieceMap 𝒜 𝓝 a e ha 𝓟 d g (preserves_of_compatible 𝓝 𝓟 g hg)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨n, y, hy, hzy⟩ := z.property
    have hzero : localizedMap a g z.val = 0 := congrArg Subtype.val hz
    rw [hzy, localizedMap_fraction, fraction_eq_zero] at hzero
    obtain ⟨k, hk⟩ := hzero
    have hclear : g (a ^ k • y) = 0 := by rw [map_smul, hk]
    have hy' : a ^ k • y ∈ 𝓝 (d + ((n + k : ℕ) : ℤ) * e) := by
      have h := power_smul_mem 𝒜 𝓝 a e ha hy k
      convert h using 1
      push_cast
      ring_nf
    obtain ⟨x, hx, hxy⟩ := homogeneous_preimage 𝓜 𝓝 f hf hy' ((hex _).mp hclear)
    refine ⟨⟨fraction a x (n + k), n + k, x, hx, rfl⟩, ?_⟩
    apply Subtype.ext
    change localizedMap a f (fraction a x (n + k)) = z.val
    rw [localizedMap_fraction, hxy, fraction_cancel, ← hzy]
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    obtain ⟨n, y, hy, hxy⟩ := x.property
    change localizedMap a g (localizedMap a f x.val) = 0
    rw [hxy, localizedMap_fraction, localizedMap_fraction,
      hex.apply_apply_eq_zero, fraction_zero]

end Decomposition

section FinitePresentation
variable [AddSubgroupClass σR R] [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition 𝓜]
  [IsNoetherianRing R] [Module.Finite R M]

theorem exists_exact_localized_free_presentation :
    ∃ (n₀ n₁ : ℕ) (w₀ : Fin n₀ → ℤ) (w₁ : Fin n₁ → ℤ)
      (f₀ : (Fin n₀ → R) →ₗ[R] M)
      (f₁ : (Fin n₁ → R) →ₗ[R] (Fin n₀ → R)),
      ∃ (hf₀ : ∀ i x,
        f₀ (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₀) x i : Fin n₀ → R) =
          (DirectSum.decompose 𝓜 (f₀ x) i : M))
        (hf₁ : ∀ i x,
          f₁ (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₁) x i : Fin n₁ → R) =
            (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₀) (f₁ x) i : Fin n₀ → R)),
        Function.Surjective f₀ ∧ LinearMap.range f₁ = f₀.ker ∧
        ∀ d : ℤ,
          Function.Surjective
            (pieceMap 𝒜 (ShiftedFreeGrading.piece 𝒜 w₀) a e ha 𝓜 d f₀
              (preserves_of_compatible (ShiftedFreeGrading.piece 𝒜 w₀) 𝓜 f₀ hf₀)) ∧
          Function.Exact
            (pieceMap 𝒜 (ShiftedFreeGrading.piece 𝒜 w₁) a e ha
              (ShiftedFreeGrading.piece 𝒜 w₀) d f₁
              (preserves_of_compatible (ShiftedFreeGrading.piece 𝒜 w₁)
                (ShiftedFreeGrading.piece 𝒜 w₀) f₁ hf₁))
            (pieceMap 𝒜 (ShiftedFreeGrading.piece 𝒜 w₀) a e ha 𝓜 d f₀
              (preserves_of_compatible (ShiftedFreeGrading.piece 𝒜 w₀) 𝓜 f₀ hf₀)) := by
  obtain ⟨n₀, n₁, w₀, w₁, f₀, f₁, hsurj, hex, hf₀, hf₁⟩ :=
    GradedSerre.exists_graded_free_presentation 𝒜 𝓜
  refine ⟨n₀, n₁, w₀, w₁, f₀, f₁, hf₀, hf₁, hsurj, hex, ?_⟩
  intro d
  refine ⟨pieceMap_surjective 𝒜 (ShiftedFreeGrading.piece 𝒜 w₀) a e ha 𝓜 d f₀ hf₀ hsurj,
    pieceMap_exact 𝒜 (ShiftedFreeGrading.piece 𝒜 w₁) a e ha
      (ShiftedFreeGrading.piece 𝒜 w₀) 𝓜 d f₁ f₀ hf₁ hf₀ ?_⟩
  exact LinearMap.exact_iff.mpr hex.symm

end FinitePresentation

end
end PiExponent.GradedLocalizationExact

end OAI
end
