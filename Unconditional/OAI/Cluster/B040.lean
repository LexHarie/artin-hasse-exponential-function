-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B039
import OAI.Cluster.B038
import OAI.Cluster.B032
import OAI.Cluster.B034
import OAI.Cluster.B014
import OAI.Cluster.B015
import OAI.Cluster.B037
import OAI.Cluster.B033
import OAI.Cluster.B013
import OAI.Cluster.B018

-- Begin OAI.NumberTheory.PiExponent.Cohomology.GradedFreeCech
section
namespace OAI

namespace PiExponent.GradedFreeCech
noncomputable section
open PiExponent.GradedCech PiExponent.GradedLocalizationFree
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {J R B : Type*} [DecidableEq J] [CommRing R] [Fintype B]
  (w : B → ℤ)

def coordinateIntersection (s : Finset J) (d : ℤ) :
    IntersectionPiece (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem s d →+
    (∀ b, IntersectionPiece (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem s (d - w b)) where
  toFun z b := coordinatePieces (grading (J := J) (R := R)) w (product s) _ (product_mem s) d z b
  map_zero' := by funext b; exact congrFun (map_zero _) b
  map_add' z z' := by funext b; exact congrFun (map_add _ _ _) b

@[simp] theorem coordinateIntersection_apply (s : Finset J) (d : ℤ)
    (z : IntersectionPiece (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem s d) (b : B) :
    coordinateIntersection w s d z b =
      coordinatePieces (grading (J := J) (R := R)) w (product s) _ (product_mem s) d z b := rfl

def coordinateCochain (d : ℤ) (q : ℕ) :
    Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      (MvPolynomial.X : J → MvPolynomial J R) variable_mem d q →+
    (∀ b, Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem (d - w b) q) where
  toFun c b t := coordinateIntersection w (tupleSet t) d (c t) b
  map_zero' := by funext b t; exact congrFun (map_zero _) b
  map_add' c e := by funext b t; exact congrFun (map_add _ _ _) b

theorem coordinateCochain_injective (d : ℤ) (q : ℕ) :
    Function.Injective (coordinateCochain (J := J) (R := R) w d q) := by
  intro c e h
  funext t
  apply coordinatePieces_injective (grading (J := J) (R := R)) w (product (tupleSet t)) _ (product_mem _) d
  funext b
  exact congrFun (congrFun h b) t

theorem coordinateCochain_surjective (d : ℤ) (q : ℕ) :
    Function.Surjective (coordinateCochain (J := J) (R := R) w d q) := by
  intro c
  have ht (t : Fin (q + 1) → J) := coordinatePieces_surjective (grading (J := J) (R := R)) w
    (product (R := R) (tupleSet t)) _ (product_mem _) d (fun b => c b t)
  choose e he using ht
  refine ⟨e, ?_⟩
  funext b t
  exact congrFun (he t) b

theorem coordinate_restriction {s t : Finset J} (hst : s ⊆ t) (d : ℤ)
    (z : IntersectionPiece (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem s d) (b : B) :
    coordinatePieces (grading (J := J) (R := R)) w (product t) _ (product_mem _) d
      (setRestriction (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem hst d z) b =
      setRestriction (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst (d - w b)
        (coordinatePieces (grading (J := J) (R := R)) w (product s) _ (product_mem _) d z b) := by
  apply Subtype.ext
  change localizedMap (product t) (LinearMap.proj b)
      (restriction (product s) (product t)
        (coverProduct_dvd (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst) z.val) =
    restriction (product s) (product t)
      (coverProduct_dvd (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst) (localizedMap (product s) (LinearMap.proj b) z.val)
  exact DFunLike.congr_fun (restriction_localizedMap (product s) (product t)
    (coverProduct_dvd (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst) (LinearMap.proj b)) z.val

theorem coordinateCochain_differential (d : ℤ) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      (MvPolynomial.X : J → MvPolynomial J R) variable_mem d q) (b : B) :
    coordinateCochain w d (q + 1)
        (differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem d c) b =
      differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem (d - w b)
        (coordinateCochain w d q c b) := by
  funext t
  change (coordinateIntersection w (tupleSet t) d
    (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      setRestriction (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove)))) b = _
  rw [map_sum]
  simp only [Finset.sum_apply, differential]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  change (-1 : ℤ) ^ k.val • coordinateIntersection w (tupleSet t) d
      (setRestriction (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove))) b = _
  apply congrArg (fun z => (-1 : ℤ) ^ k.val • z)
  exact coordinate_restriction w (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove)) b

variable [Fintype J]

theorem free_cech_exact (d : ℤ) (hd : ∀ b, 0 ≤ d - w b) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      (MvPolynomial.X : J → MvPolynomial J R) variable_mem d (q + 1))
    (hc : differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem d c = 0) :
    ∃ a : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem d q,
      differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem d a = c := by
  have hclosed (b : B) : differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem (d - w b)
      (coordinateCochain w d (q + 1) c b) = 0 := by
    rw [← coordinateCochain_differential, hc, map_zero]
    rfl
  have hpr (b : B) := GradedPolynomialCech.nonnegative_polynomial_cech_exact
    (d - w b) (hd b) q (coordinateCochain w d (q + 1) c b) (hclosed b)
  choose p hp using hpr
  obtain ⟨a, ha⟩ := coordinateCochain_surjective (J := J) (R := R) w d q p
  refine ⟨a, ?_⟩
  apply coordinateCochain_injective w d (q + 1)
  funext b
  rw [coordinateCochain_differential, ha, hp]

theorem eventually_free_cech_exact :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ,
      ∀ c : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        (MvPolynomial.X : J → MvPolynomial J R) variable_mem n (q + 1),
        differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem n c = 0 →
        ∃ a : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem n q,
          differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem n a = c := by
  refine ⟨∑ b, (w b).toNat, ?_⟩
  intro n hn q c hc
  apply free_cech_exact w n ?_ q c hc
  intro b
  have hb : (w b).toNat ≤ ∑ b, (w b).toNat :=
    Finset.single_le_sum (fun b _ => Nat.zero_le ((w b).toNat)) (Finset.mem_univ b)
  have hb' : ((w b).toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast hb.trans hn
  omega

omit [Fintype J] in
theorem coordinateCochain_augmentation (d : ℤ)
    (m : ShiftedFreeGrading.piece (grading (J := J) (R := R)) w d) (b : B) :
    coordinateCochain w d 0
      (augmentation (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem d m) b =
    augmentation (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem (d - w b) ⟨m.val b, m.property b⟩ := by
  funext t
  apply Subtype.ext
  change coordinateMap (product (tupleSet t)) (fraction (product (tupleSet t)) m.val 0) b =
    fraction (product (tupleSet t)) (m.val b) 0
  exact coordinateMap_fraction _ m.val 0 b

theorem free_augmentation_recovery (d : ℤ) (hd : ∀ b, 0 ≤ d - w b)
    (c : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem d 0)
    (hc : differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem d c = 0) :
    ∃ m : ShiftedFreeGrading.piece (grading (J := J) (R := R)) w d,
      augmentation (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem d m = c := by
  have hclosed (b : B) : differential (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem (d - w b) (coordinateCochain w d 0 c b) = 0 := by
    rw [← coordinateCochain_differential, hc, map_zero]
    rfl
  have hrec (b : B) := GradedPolynomialCech.nonnegative_polynomial_augmentation_recovery
    (d - w b) (hd b) (coordinateCochain w d 0 c b) (hclosed b)
  choose m hm using hrec
  refine ⟨⟨fun b => (m b).val, fun b => (m b).property⟩, ?_⟩
  apply coordinateCochain_injective w d 0
  funext b
  rw [coordinateCochain_augmentation]
  exact hm b

end
end PiExponent.GradedFreeCech

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ReesCechInjectivity
section
namespace OAI

namespace PiExponent.ReesCechInjectivity
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {R J : Type*} [CommRing R] [IsNoetherianRing R]

theorem exists_ideal_power_annihilating (I : Ideal R) (a : J → R)
    (ha : Ideal.span (Set.range a) = I) (x : R)
    (hx : ∀ j, ∃ k : ℕ, a j ^ k * x = 0) :
    ∃ k : ℕ, ∀ b ∈ I ^ k, b * x = 0 := by
  let A : Ideal R := (Ideal.span {x}).annihilator
  have hIA : I ≤ A.radical := by
    rw [← ha]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hx j
    apply Ideal.mem_radical_iff.mpr
    refine ⟨k, ?_⟩
    change a j ^ k ∈ (Submodule.span R {x}).annihilator
    simpa only [Submodule.mem_annihilator_span_singleton, smul_eq_mul] using hk
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIA (IsNoetherian.noetherian I)
  refine ⟨k, ?_⟩
  intro b hb
  have h := hk hb
  change b ∈ (Submodule.span R {x}).annihilator at h
  simpa only [Submodule.mem_annihilator_span_singleton, smul_eq_mul] using h

variable [Fintype J] [DecidableEq J] (I : Ideal R) (a : J → I)

theorem eventually_augmentation_injective
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Injective
      (augmentation (grading (J := J) (R := R)) (integerPiece I) MvPolynomial.X variable_mem n) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨N, hN⟩ := ReesPushdown.eventually_no_power_torsion I
  refine ⟨N, ?_⟩
  intro n hn z w hzw
  have hzero : augmentation (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem n (z - w) = 0 := by
    rw [map_sub, hzw, sub_self]
  let m : reesAlgebra I := (z - w).val
  let x : R := ((m : reesAlgebra I) : Polynomial R).coeff n
  have hm : m ∈ piece I n := (z - w).property
  have heval : evaluation I m = x := evaluation_piece I ⟨m, hm⟩
  have hx : x ∈ I ^ n := m.property n
  have hloc (j : J) : ∃ k : ℕ, (a j).val ^ k * x = 0 := by
    have ht := congrArg Subtype.val (congrFun hzero (fun _ : Fin 1 => j))
    change fraction (coverProduct MvPolynomial.X (tupleSet (fun _ : Fin 1 => j))) m 0 = 0 at ht
    have htuple : tupleSet (fun _ : Fin 1 => j) = {j} := by
      ext k
      simp [tupleSet, eq_comm]
    obtain ⟨k, hk⟩ := (fraction_eq_zero
      (coverProduct MvPolynomial.X (tupleSet (fun _ : Fin 1 => j))) m 0).mp ht
    have hprod : coverProduct (MvPolynomial.X : J → MvPolynomial J R)
        (tupleSet (fun _ : Fin 1 => j)) = MvPolynomial.X j := by
      rw [htuple, coverProduct, Finset.prod_singleton]
    rw [hprod] at hk
    refine ⟨k, ?_⟩
    have h := congrArg (evaluation I) hk
    change evaluation I (presentation I a (MvPolynomial.X j ^ k) * m) = evaluation I 0 at h
    simpa only [map_mul, map_pow, presentation_X, evaluation_generator, heval, map_zero] using h
  have hxzero : x = 0 := hN n hn x hx (exists_ideal_power_annihilating I
    (fun j => (a j).val) ha x hloc)
  apply Subtype.ext
  apply sub_eq_zero.mp
  change m = 0
  apply Subtype.ext
  rw [(mem_piece I n m).mp hm]
  change Polynomial.monomial n x = 0
  rw [hxzero, map_zero]

end
end PiExponent.ReesCechInjectivity

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ReesCohomologySetup
section
namespace OAI

namespace PiExponent.ReesCohomologySetup
noncomputable section
open AlgebraicGeometry PiExponentSeshadri.ReesGrading
variable {R : Type} [CommRing R] (I : Ideal R)

instance [IsNoetherianRing R] : IsNoetherian (affineBlowup I) := by
  let : CompactSpace (affineBlowup I) :=
    QuasiCompact.compactSpace_of_compactSpace (projection I)
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian (projection I) }

theorem exceptionalPower_isQuasicoherent (n : ℕ) :
    ((exceptionalLineBundle I).pow n).sheaf.IsQuasicoherent :=
  GeometrySupport.LineBundleCoherent.modulePow_isQuasicoherent (exceptionalLineBundle I) n

end
end PiExponent.ReesCohomologySetup

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.AffineIdealSections
section
namespace OAI

namespace PiExponent.GeometrySupport.AffineIdealSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule PiExponentSeshadri.IdealPullback
variable {R : Type} [CommRing R] (A : Ideal R)

def value (s : Γ(closedModule (specIdeal A), ⊤)) : R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((closedInclusion (specIdeal A)).app ⊤ s)

theorem value_mem (s : Γ(closedModule (specIdeal A), ⊤)) : value A s ∈ A := by
  have hs : (closedInclusion (specIdeal A)).app ⊤ s ∈
      A.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    rw [← specIdeal_top A, ← closed_image (specIdeal A) ⟨⊤, isAffineOpen_top _⟩]
    exact ⟨s,rfl⟩
  obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective).mp hs
  unfold value
  rw [← he, ← CommRingCat.comp_apply, Iso.inv_hom_id]
  exact ha

def toIdeal : Γ(closedModule (specIdeal A), ⊤) →+ A where
  toFun s := ⟨value A s, value_mem A s⟩
  map_zero' := by
    apply Subtype.ext
    change value A 0 = 0
    simp [value]
    exact (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.map_zero
  map_add' s t := by
    apply Subtype.ext
    change value A (s+t) = value A s + value A t
    simp [value]
    exact (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.map_add _ _

theorem toIdeal_injective : Function.Injective (toIdeal A) := by
  intro s t h
  have hh : value A s = value A t := congrArg Subtype.val h
  have hv := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective hh
  let : Mono (closedInclusion (specIdeal A)) :=
    inferInstanceAs (Mono (inclusion (specIdeal A).subschemeι))
  let : Mono (closedInclusion (specIdeal A)).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules (Spec (CommRingCat.of R))).map
      (closedInclusion (specIdeal A))))
  exact PresheafOfModules.injective_of_mono
    (closedInclusion (specIdeal A)).val (op ⊤) hv

theorem toIdeal_surjective : Function.Surjective (toIdeal A) := by
  intro a
  have ha : (Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val ∈
      (specIdeal A).ideal ⟨⊤,isAffineOpen_top _⟩ := by
    rw [specIdeal_top]
    exact Ideal.mem_map_of_mem _ a.property
  rw [← closed_image] at ha
  obtain ⟨s,hs⟩ := ha
  change (closedInclusion (specIdeal A)).app ⊤ s =
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val at hs
  refine ⟨s,?_⟩
  apply Subtype.ext
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((closedInclusion (specIdeal A)).app ⊤ s) = a.val
  rw [hs, ← CommRingCat.comp_apply, Iso.inv_hom_id]
  rfl

def equiv : Γ(closedModule (specIdeal A), ⊤) ≃+ A :=
  AddEquiv.ofBijective (toIdeal A) ⟨toIdeal_injective A, toIdeal_surjective A⟩

@[simp] theorem equiv_inclusion (s : Γ(closedModule (specIdeal A), ⊤)) :
    (equiv A s).val = (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((closedInclusion (specIdeal A)).app ⊤ s) := rfl

@[simp] theorem equiv_symm_inclusion (a : A) :
    (closedInclusion (specIdeal A)).app ⊤ ((equiv A).symm a) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val := by
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective
  rw [← equiv_inclusion, AddEquiv.apply_symm_apply,
    ← CommRingCat.comp_apply, Iso.inv_hom_id]
  rfl

end
end PiExponent.GeometrySupport.AffineIdealSections

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologySections
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X Y : Scheme.{0}}

instance LineBundle.quasicoherent (L : LineBundle X) : L.sheaf.IsQuasicoherent := by
  let : L.sheaf.IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  exact ⟨⟨(SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf).choose⟩⟩

theorem LineBundle.affine_sections_finite [IsAffine X] (L : LineBundle X) :
    Module.Finite Γ(X,⊤) Γ(L.sheaf,⊤) := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  exact PiExponent.CoherentAffineFinite.affine_sections_finite L.sheaf

def LineBundle.restrict (L : LineBundle Y) (f : X ⟶ Y) [IsOpenImmersion f] : LineBundle X where
  sheaf := L.sheaf.restrict f
  locallyRankOne x := by
    obtain ⟨U,hxU,⟨e⟩⟩ := L.locallyRankOne (f x)
    let V := f ⁻¹ᵁ U
    refine ⟨V,hxU,⟨?_⟩⟩
    let e' := (Scheme.Modules.restrictFunctorComp (f ∣_ U) U.ι).app L.sheaf ≪≫
      (Scheme.Modules.restrictFunctor (f ∣_ U)).mapIso e ≪≫
      Scheme.Modules.restrictUnitIso (f ∣_ U)
    have e'' : L.sheaf.restrict (V.ι ≫ f) ≅ structureSheaf V.toScheme := by
      simpa only [V, morphismRestrict_ι, structureSheaf] using e'
    exact ((Scheme.Modules.restrictFunctorComp V.ι f).app L.sheaf).symm ≪≫ e''

end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ModuleFlasque
variable {X : Scheme.{0}}

def OpenSections (M : X.Modules) (U : X.Opens) := Γ(M,U)
instance (M : X.Modules) (U : X.Opens) : AddCommGroup (OpenSections M U) :=
  inferInstanceAs (AddCommGroup Γ(M,U))
instance (M : X.Modules) (U : X.Opens) : Module Γ(X,⊤) (OpenSections M U) :=
  Module.compHom Γ(M,U) (restrictScalar X U)

private abbrev schemeFreeOpen (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

@[instance_reducible] private def freeOpenHomAddCommGroup (U : X.Opens) (M : X.Modules) :
    AddCommGroup (freeOpen X.ringCatSheaf U ⟶ M) :=
  inferInstanceAs (AddCommGroup (schemeFreeOpen U ⟶ M))

attribute [local instance] freeOpenHomAddCommGroup

local instance (M : X.Modules) (U : X.Opens) :
    Module Γ(X,⊤) (freeOpen X.ringCatSheaf U ⟶ M) := sheafHomModule X _ _

def freeOpenLinearEquiv (M : X.Modules) (U : X.Opens) :
    (freeOpen X.ringCatSheaf U ⟶ M) ≃ₗ[Γ(X,⊤)] OpenSections M U where
  toEquiv := freeOpenEquiv X.ringCatSheaf M U
  map_add' := by intro f g; rfl
  map_smul' := by intro r f; rfl

def openRestriction (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    OpenSections M V →ₗ[Γ(X,⊤)] OpenSections M U where
  toFun := M.val.map (homOfLE h).op
  map_add' := map_add _
  map_smul' := by
    intro r m
    let : Module Γ(X,V) (OpenSections M V) := (M.val.obj (op V)).isModule
    let : Module Γ(X,U) (OpenSections M U) := (M.val.obj (op U)).isModule
    change M.presheaf.map (homOfLE h).op (restrictScalar X V r • (m : Γ(M,V))) =
      restrictScalar X U r • M.presheaf.map (homOfLE h).op m
    erw [M.map_smul, restrictScalar_naturality]

lemma freeOpenLinearEquiv_naturality (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (f : freeOpen X.ringCatSheaf V ⟶ M) :
    freeOpenLinearEquiv M U (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ f) =
      openRestriction M h (freeOpenLinearEquiv M V f) :=
  freeOpenEquiv_naturality X.ringCatSheaf M _ f

end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}

theorem quasicoherent_pushforward_iso (e : X ≅ Y) (M : X.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward e.hom).obj M).IsQuasicoherent := by
  let N := (Scheme.Modules.pushforward e.hom).obj M
  let q : (Scheme.Modules.pushforward e.inv).obj N ≅ M :=
    (Scheme.Modules.pushforwardComp e.hom e.inv).app M ≪≫
      (Scheme.Modules.pushforwardCongr e.hom_inv_id).app M ≪≫
      (Scheme.Modules.pushforwardId X).app M
  let j : N ≅ M.restrict e.inv :=
    ((Scheme.Modules.restrictFunctorAdjCounitIso e.inv).app N).symm ≪≫
      (Scheme.Modules.restrictFunctor e.inv).mapIso q
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso j.symm inferInstance

abbrev affineToSpecModule [IsAffine X] (M : X.Modules) :=
  (Scheme.Modules.pushforward X.toSpecΓ).obj M

instance affineToSpecModule_quasicoherent [IsAffine X] (M : X.Modules)
    [M.IsQuasicoherent] : (affineToSpecModule M).IsQuasicoherent :=
  quasicoherent_pushforward_iso X.isoSpec M

theorem affine_sections_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) :
    IsLocalizedModule.Away r
      (((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op).hom) :=
  ((isIso_fromTildeΓ_iff_isLocalizing (affineToSpecModule M)).mp inferInstance) r

def affineSpecSections [IsAffine X] (M : X.Modules)
    (U : (Spec Γ(X,⊤)).Opens) :
    ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj (op U)) ≃ₗ[Γ(X,⊤)]
      OpenSections M (X.toSpecΓ ⁻¹ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    let : Module Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) :=
      (M.val.obj (op (X.toSpecΓ ⁻¹ᵁ U))).isModule
    change @SMul.smul Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) _
      ((X.toSpecΓ.app U).hom
        ((Spec Γ(X,⊤)).presheaf.map U.leTop.op ((Scheme.ΓSpecIso Γ(X,⊤)).inv r))) m =
      @SMul.smul Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) _
        (restrictScalar X (X.toSpecΓ ⁻¹ᵁ U) r) m
    congr 1
    have h := congrArg (fun f : Γ(Spec Γ(X,⊤),⊤) ⟶ Γ(X,X.toSpecΓ ⁻¹ᵁ U) =>
      f ((Scheme.ΓSpecIso Γ(X,⊤)).inv r)) (X.toSpecΓ.naturality U.leTop.op)
    simp only [CommRingCat.comp_apply, Scheme.toSpecΓ_appTop] at h
    change _ = restrictScalar X (X.toSpecΓ ⁻¹ᵁ U)
      ((Scheme.ΓSpecIso Γ(X,⊤)).hom ((Scheme.ΓSpecIso Γ(X,⊤)).inv r)) at h
    rw [(Scheme.ΓSpecIso Γ(X,⊤)).inv_hom_id_apply r] at h
    exact h

def openSectionsCongr (M : X.Modules) {U V : X.Opens} (h : U = V) :
    OpenSections M U ≃ₗ[Γ(X,⊤)] OpenSections M V := by
  subst V
  exact LinearEquiv.refl _ _

lemma openSectionsCongr_restriction (M : X.Modules) {U V : X.Opens} (h : U = V)
    (m : OpenSections M ⊤) :
    openSectionsCongr M h (openRestriction M (show U ≤ ⊤ from le_top) m) = openRestriction M (show V ≤ ⊤ from le_top) m := by
  subst V
  rfl

theorem affine_openRestriction_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) :
    IsLocalizedModule.Away r (openRestriction M (X.basicOpen_le r)) := by
  let F := modulesSpecToSheaf.obj (affineToSpecModule M)
  let f := (F.obj.map (PrimeSpectrum.basicOpen r).leTop.op).hom
  let e0 : (F.obj.obj (op ⊤)) ≃ₗ[Γ(X,⊤)] OpenSections M ⊤ := affineSpecSections M ⊤
  let e1 := (affineSpecSections M (PrimeSpectrum.basicOpen r)).trans
    (openSectionsCongr M (Scheme.toSpecΓ_preimage_basicOpen X r))
  have hf : IsLocalizedModule.Away r f := affine_sections_localize M r
  have hq : IsLocalizedModule.Away r (e1.toLinearMap ∘ₗ f ∘ₗ e0.symm.toLinearMap) := by
    let := hf
    let := IsLocalizedModule.of_linearEquiv (.powers r) f e1
    exact IsLocalizedModule.of_linearEquiv_right (.powers r) (e1.toLinearMap ∘ₗ f) e0.symm
  have he : e1.toLinearMap ∘ₗ f ∘ₗ e0.symm.toLinearMap =
      openRestriction M (X.basicOpen_le r) := by
    ext m
    exact openSectionsCongr_restriction M (Scheme.toSpecΓ_preimage_basicOpen X r) m
  rwa [he] at hq

theorem affine_basicOpen_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) (x : OpenSections M (X.basicOpen r)) :
    ∃ n : ℕ, ∃ y : OpenSections M ⊤,
      openRestriction M (X.basicOpen_le r) y = r^n • x := by
  let f := openRestriction M (X.basicOpen_le r)
  let : IsLocalizedModule.Away r f := affine_openRestriction_localize M r
  obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away r f).surj _ _ x
  exact ⟨n,y,hy.symm⟩

def openTopSections (M : X.Modules) :
    letI : Module Γ(X,⊤) Γ(M,⊤) := (M.val.obj (op ⊤)).isModule
    OpenSections M ⊤ ≃ₗ[Γ(X,⊤)] Γ(M,⊤) := by
  letI : Module Γ(X,⊤) Γ(M,⊤) := (M.val.obj (op ⊤)).isModule
  refine { toFun := fun x => x
           invFun := fun x => x
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := ?_ }
  intro r m
  change @SMul.smul Γ(X,⊤) Γ(M,⊤) _ (restrictScalar X ⊤ r) m =
    @SMul.smul Γ(X,⊤) Γ(M,⊤) _ r m
  congr 1
  change (X.presheaf.map (𝟙 (op ⊤))) r = r
  rw [X.presheaf.map_id]
  rfl

theorem LineBundle.affine_openSections_finite [IsAffine X] (L : LineBundle X) :
    Module.Finite Γ(X,⊤) (OpenSections L.sheaf ⊤) := by
  let : Module Γ(X,⊤) Γ(L.sheaf,⊤) := (L.sheaf.val.obj (op ⊤)).isModule
  let := L.affine_sections_finite
  exact Module.Finite.of_surjective (openTopSections L.sheaf).symm.toLinearMap
    (openTopSections L.sheaf).symm.surjective

theorem affine_sections_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤))
    (x : (modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj
      (op (PrimeSpectrum.basicOpen r))) :
    ∃ n : ℕ, ∃ y : (modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj (op ⊤),
      ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op) y = r^n • x := by
  let f := ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
    (PrimeSpectrum.basicOpen r).leTop.op).hom
  let : IsLocalizedModule.Away r f := affine_sections_localize M r
  obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away r f).surj _ _ x
  exact ⟨n,y,hy.symm⟩

lemma restrictScalar_appIso (f : Y ⟶ X) [IsOpenImmersion f] (U : Y.Opens)
    (r : Γ(X,⊤)) :
    (f.appIso U).inv (restrictScalar Y U (f.appTop r)) =
      restrictScalar X (f ''ᵁ U) r := by
  have h := congrArg (fun g : Γ(X,⊤) ⟶ Γ(X,f ''ᵁ U) => g r)
    (Scheme.Hom.appLE_appIso_inv f (U := ⊤) (V := U) (by simp))
  change (f.appIso U).inv ((f.appLE ⊤ U (by simp)) r) = _ at h
  have he : f.appLE ⊤ U (by simp) = f.appTop ≫ Y.presheaf.map U.leTop.op := by
    erw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  rw [he] at h
  exact h

def restrictedOpenSections (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    (U : Y.Opens) :
    letI := Module.compHom (OpenSections (M.restrict f) U) f.appTop.hom
    OpenSections (M.restrict f) U ≃ₗ[Γ(X,⊤)] OpenSections M (f ''ᵁ U) := by
  letI := Module.compHom (OpenSections (M.restrict f) U) f.appTop.hom
  letI : Module Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) := (M.val.obj (op (f ''ᵁ U))).isModule
  refine { toFun := fun x => x
           invFun := fun x => x
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := ?_ }
  intro r m
  change @SMul.smul Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) _
      ((f.appIso U).inv (restrictScalar Y U (f.appTop r))) m =
    @SMul.smul Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) _ (restrictScalar X (f ''ᵁ U) r) m
  rw [restrictScalar_appIso]

lemma restrictedOpenSections_naturality (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {U V : Y.Opens} (h : U ≤ V) (m : OpenSections (M.restrict f) V) :
    restrictedOpenSections M f U (openRestriction (M.restrict f) h m) =
      openRestriction M (f.image_mono h) (restrictedOpenSections M f V m) := rfl

end

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y Z : Scheme.{0}}

def moduleIsoSections {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    OpenSections M U ≃ₗ[Γ(X,⊤)] OpenSections N U where
  toFun := e.hom.val.app (op U)
  invFun := e.inv.val.app (op U)
  left_inv m := by
    have h := congrArg (fun f : M ⟶ M => f.val.app (op U) m) e.hom_inv_id
    exact h
  right_inv m := by
    have h := congrArg (fun f : N ⟶ N => f.val.app (op U) m) e.inv_hom_id
    exact h
  map_add' := map_add _
  map_smul' r m := (e.hom.val.app (op U)).hom.map_smul (restrictScalar X U r) m

def openImmersionTop (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f] :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    OpenSections M ⊤ →ₗ[Γ(X,⊤)] OpenSections (M.restrict f) ⊤ := by
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  exact (restrictedOpenSections M f ⊤).symm.toLinearMap ∘ₗ
    openRestriction M (show f ''ᵁ ⊤ ≤ ⊤ from le_top)

theorem openImmersionTop_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] (t : Γ(X,⊤))
    (hf : f.opensRange = X.basicOpen t) :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    IsLocalizedModule.Away t (openImmersionTop M f) := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  have he : X.basicOpen t = f ''ᵁ (⊤ : Y.Opens) :=
    hf.symm.trans (Scheme.Hom.image_top_eq_opensRange f).symm
  let e := (openSectionsCongr M he).trans (restrictedOpenSections M f ⊤).symm
  let g := openRestriction M (X.basicOpen_le t)
  let : IsLocalizedModule.Away t g := affine_openRestriction_localize M t
  have h := IsLocalizedModule.of_linearEquiv (.powers t) g e
  have hp : e.toLinearMap ∘ₗ g = openImmersionTop M f := by
    ext m
    change (restrictedOpenSections M f ⊤).symm
      (openSectionsCongr M he (openRestriction M (X.basicOpen_le t) m)) = _
    rw [openSectionsCongr_restriction]
    rfl
  rwa [hp] at h

theorem openImmersionTop_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] (t : Γ(X,⊤))
    (hf : f.opensRange = X.basicOpen t) (x : OpenSections (M.restrict f) ⊤) :
    ∃ n : ℕ, ∃ y : OpenSections M ⊤,
      openImmersionTop M f y = (f.appTop (t^n)) • x := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  let : IsLocalizedModule.Away t (openImmersionTop M f) :=
    openImmersionTop_localize M f t hf
  obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away t (openImmersionTop M f)).surj _ _ x
  exact ⟨n,y,hy.symm⟩
end PiExponentSeshadri.Geometry

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ClosedAmpleRestriction
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens
variable {X Y : Scheme.{0}}

theorem pullback_isoOpen_eq (L : LineBundle X) (s : O X ⟶ L.sheaf) (f : Y ⟶ X) :
    isoOpen (pullbackSection f s) = f ⁻¹ᵁ isoOpen s := by
  ext y
  obtain ⟨U,hy,⟨e⟩⟩ := L.locallyRankOne (f y)
  obtain ⟨eF,he⟩ := exists_restricted_pullback_frame f U e s
  calc
    y ∈ isoOpen (pullbackSection f s) ↔
        (⟨y,hy⟩ : (f ⁻¹ᵁ U).toScheme) ∈ (f ⁻¹ᵁ U).toScheme.basicOpen
          (coefficient eF (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s))) :=
      (congrArg (fun V => (⟨y,hy⟩ : (f ⁻¹ᵁ U).toScheme) ∈ V)
        (preimage_isoOpen (pullbackSection f s) (f ⁻¹ᵁ U).ι eF)).to_iff
    _ ↔ (⟨f y,hy⟩ : U.toScheme) ∈ U.toScheme.basicOpen
          (coefficient e (restrictSection U.ι s)) := by
      rw [he,← Scheme.preimage_basicOpen_top]
      change (f ∣_ U) ⟨y,hy⟩ ∈ U.toScheme.basicOpen
        (coefficient e (restrictSection U.ι s)) ↔ _
      rw [morphismRestrict_base]
      rfl
    _ ↔ f y ∈ isoOpen s :=
      (congrArg (fun V => (⟨f y,hy⟩ : U.toScheme) ∈ V)
        (preimage_isoOpen s U.ι e)).to_iff.symm

def pullbackPowerSection (L : LineBundle X) (f : Y ⟶ X) (n : ℕ)
    (s : GlobalSections X (modulePow X L.sheaf n)) :
    GlobalSections Y (modulePow Y (L.pullback f).sheaf n) :=
  pullbackSection f s ≫ (PiExponentSeshadri.PullbackTensor.powIso f L n).hom

theorem sectionOpen_pullbackPowerSection (L : LineBundle X) (f : Y ⟶ X) (n : ℕ)
    (s : GlobalSections X (modulePow X L.sheaf n)) :
    sectionOpen Y (pullbackPowerSection L f n s) = f ⁻¹ᵁ sectionOpen X s := by
  unfold pullbackPowerSection
  erw [PiExponent.AmpleIso.sectionOpen_postcomp_iso]
  exact pullback_isoOpen_eq (L.pow n) s f

theorem LineBundle.IsAmple.pullback_closedImmersion (L : LineBundle X) (hL : L.IsAmple)
    (f : Y ⟶ X) [IsClosedImmersion f] : (L.pullback f).IsAmple := by
  intro y V hy
  obtain ⟨W,hW,hWV⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let U : X.Opens := ⟨W,hW⟩
  have hfV : f ⁻¹ᵁ U = V := TopologicalSpace.Opens.ext hWV
  have hfy : f y ∈ U := by
    change y ∈ f ⁻¹ᵁ U
    rwa [hfV]
  obtain ⟨n,hn,s,hys,hsU,hsa⟩ := hL (f y) U hfy
  refine ⟨n,hn,pullbackPowerSection L f n s,?_,?_,?_⟩
  · rw [sectionOpen_pullbackPowerSection]
    exact hys
  · rw [sectionOpen_pullbackPowerSection, ← hfV]
    exact (Opens.map f.base).monotone hsU
  · rw [sectionOpen_pullbackPowerSection]
    exact hsa.preimage f

end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.MixedSectionExtension
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure
variable {X : Scheme.{0}}

theorem local_affine_mixed_extension (L M : LineBundle X) (U : X.Opens) [IsAffine U.toScheme]
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme) (d : M.sheaf.restrict U.ι ≅ O U.toScheme)
    (s : O X ⟶ L.sheaf)
    (w : Γ(M.sheaf, U.ι ''ᵁ (U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))))) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O U.toScheme ⟶ (((L.pow n).tensor M).sheaf.restrict U.ι),
      let V := U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))
      (((L.pow n).tensor M).sheaf).presheaf.map (homOfLE (U.ι_image_le V)).op
        (openSectionEquiv _ U t) =
      pure (L.pow n).sheaf M.sheaf (U.ι ''ᵁ V) ((powerSection s n).app (U.ι ''ᵁ V) (1 : Γ(X,U.ι ''ᵁ V))) w := by
  let V := U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))
  let b : Γ(U.toScheme,V) := d.hom.app V w
  let f : Γ(V.toScheme,⊤) := V.topIso.inv b
  obtain ⟨N,hN⟩ := local_affine_power_extension U e s f
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht⟩ := hN n hn
  let q : O U.toScheme ⟶ (((L.pow n).tensor M).sheaf.restrict U.ι) :=
    TensorPure.tensorSection t d.inv ≫ (moduleTensorRestrict U (L.pow n).sheaf M.sheaf).inv
  refine ⟨q,?_⟩
  change (((L.pow n).tensor M).sheaf).presheaf.map (homOfLE (U.ι_image_le V)).op
    (openSectionEquiv _ U q) = _
  erw [openSectionEquiv_restrict_value ((L.pow n).tensor M).sheaf U q V]
  have he := congrArg (openSectionEquiv ((L.pow n).sheaf.restrict U.ι) V) ht
  erw [openSectionEquiv_restrict t V,
    openSectionEquiv_scalar ((L.pow n).sheaf.restrict U.ι) V f
      (restrictSection V.ι (restrictSection U.ι (powerSection s n))),
    openSectionEquiv_restrict (restrictSection U.ι (powerSection s n)) V] at he
  have hf : V.topIso.hom f = b := Iso.inv_hom_id_apply _ _
  rw [hf] at he
  have hp : (restrictSection U.ι (powerSection s n)).app V (1 : Γ(U.toScheme,V)) =
      (powerSection s n).app (U.ι ''ᵁ V) (1 : Γ(X,U.ι ''ᵁ V)) := by
    change (powerSection s n).app (U.ι ''ᵁ V) ((U.ι.appIso V).inv (1 : Γ(U.toScheme,V))) = _
    rw [map_one]
  have he := he.trans (congrArg (fun z : Γ((L.pow n).sheaf.restrict U.ι, V) => (b : Γ(U.toScheme,V)) • z) hp)
  apply (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.toPresheaf U.toScheme).mapIso
      (moduleTensorRestrict U (L.pow n).sheaf M.sheaf)).app (op V)).hom).injective
  change (moduleTensorRestrict U (L.pow n).sheaf M.sheaf).hom.app V
      ((moduleTensorRestrict U (L.pow n).sheaf M.sheaf).inv.app V
        ((TensorPure.tensorSection t d.inv).app V (1 : Γ(U.toScheme,V)))) = _
  have hc : (moduleTensorRestrict U (L.pow n).sheaf M.sheaf).hom.app V
      ((moduleTensorRestrict U (L.pow n).sheaf M.sheaf).inv.app V
        ((TensorPure.tensorSection t d.inv).app V (1 : Γ(U.toScheme,V)))) = (TensorPure.tensorSection t d.inv).app V (1 : Γ(U.toScheme,V)) := by
    change ((moduleTensorRestrict U (L.pow n).sheaf M.sheaf).inv ≫
      (moduleTensorRestrict U (L.pow n).sheaf M.sheaf).hom).app V _ = _
    rw [Iso.inv_hom_id]
    rfl
  erw [hc,TensorPure.section_apply t d.inv V]
  refine (congrArg (fun z => pure ((L.pow n).sheaf.restrict U.ι) (M.sheaf.restrict U.ι) V
    z (d.inv.app V (1 : Γ(U.toScheme,V)))) he).trans ?_
  erw [pure_smul_left,← pure_smul_right]
  have hd : b • d.inv.app V (1 : Γ(U.toScheme,V)) = w := by
    erw [← d.inv.app_smul b (1 : Γ(U.toScheme,V)),smul_eq_mul,mul_one]
    change d.inv.app V (d.hom.app V w) = w
    change (d.hom ≫ d.inv).app V w = w
    rw [Iso.hom_inv_id]
    rfl
  erw [hd]
  exact (restrict_pure U (L.pow n).sheaf M.sheaf V _ w).symm

theorem LineBundle.finite_cover_mixed_extension [IsIntegral X] (L M : LineBundle X)
    {ι : Type*} [Fintype ι] [Nonempty ι] (U : ι → X.Opens)
    (hcover : (⊤ : X.Opens) ≤ iSup U)
    (haff : ∀ i, IsAffine (U i).toScheme) (hU : ∀ i, (U i : Set X).Nonempty)
    (e : ∀ i, L.sheaf.restrict (U i).ι ≅ O (U i).toScheme)
    (d : ∀ i, M.sheaf.restrict (U i).ι ≅ O (U i).toScheme)
    (s : O X ⟶ L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (w : Γ(M.sheaf, sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow n).tensor M).sheaf,
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        pure (L.pow n).sheaf M.sheaf (sectionOpen X s)
          ((powerSection s n).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s))) w := by
  classical
  let D := sectionOpen X s
  let V (i : ι) := (U i).toScheme.basicOpen (coefficient (e i) (restrictSection (U i).ι s))
  let W (i : ι) := (U i).ι ''ᵁ V i
  have hV (i : ι) : V i = (U i).ι ⁻¹ᵁ D := (preimage_isoOpen s (U i).ι (e i)).symm
  have hW_eq (i : ι) : W i = U i ⊓ D := by
    simp only [W,hV,Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
  have hWU (i : ι) : W i ≤ U i := (U i).ι_image_le (V i)
  have hWD (i : ι) : W i ≤ D := (hW_eq i).le.trans inf_le_right
  have hW (i : ι) : (W i : Set X).Nonempty := by
    rw [hW_eq]
    exact nonempty_preirreducible_inter (U i).isOpen D.isOpen (hU i) hD
  let wi (i : ι) : Γ(M.sheaf,W i) := M.sheaf.presheaf.map (homOfLE (hWD i)).op w
  have hh (i : ι) := @local_affine_mixed_extension X L M (U i) (haff i) (e i) (d i) s (wi i)
  choose N hN using hh
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  have hn' (i : ι) : N i ≤ n := (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn
  choose t ht using fun i => hN i n (hn' i)
  let P := ((L.pow n).tensor M)
  let target : Γ(P.sheaf,D) := pure (L.pow n).sheaf M.sheaf D
    ((powerSection s n).app D (1 : Γ(X,D))) w
  have heq (i : ι) : P.sheaf.presheaf.map (homOfLE (hWU i)).op
      (openSectionEquiv P.sheaf (U i) (t i)) =
      P.sheaf.presheaf.map (homOfLE (hWD i)).op target := by
    refine (ht i).trans ?_
    have hr := pure_restrict (L.pow n).sheaf M.sheaf (homOfLE (hWD i))
      ((powerSection s n).app D (1 : Γ(X,D))) w
    have hp := section_value_natural (powerSection s n) (homOfLE (hWD i))
    exact (congrArg (fun z => pure (L.pow n).sheaf M.sheaf (W i) z (wi i)) hp).symm.trans hr.symm
  obtain ⟨g,hg,-⟩ := P.glue_dense_subopens D U W hcover hWU hWD hW
    (fun i => openSectionEquiv P.sheaf (U i) (t i)) target heq
  refine ⟨(moduleSectionEquiv P.sheaf).symm g,?_⟩
  have H := section_value_natural ((moduleSectionEquiv P.sheaf).symm g)
    (homOfLE (show D ≤ ⊤ from le_top))
  have Htop : ((moduleSectionEquiv P.sheaf).symm g).app ⊤ (1 : Γ(X,⊤)) = g :=
    (moduleSectionEquiv P.sheaf).apply_symm_apply g
  rw [Htop] at H
  exact H.symm.trans hg.2

theorem LineBundle.mixed_extension [IsIntegral X] [CompactSpace X] (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (w : Γ(M.sheaf,sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow n).tensor M).sheaf,
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        pure (L.pow n).sheaf M.sheaf (sectionOpen X s)
          ((powerSection s n).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s))) w := by
  classical
  choose U hUx he hd using common_affine_frames L M
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x).1 : X → Set X) (fun x => (U x).1.isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hUx x⟩)
  have hic (x : X) : ∃ i ∈ I, x ∈ (U i).1 := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI (show x ∈ Set.univ from trivial))
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hi
    exact ⟨i,hi,hx⟩
  have : Nonempty I := by
    obtain ⟨x,-⟩ := hD
    obtain ⟨i,hi,-⟩ := hic x
    exact ⟨⟨i,hi⟩⟩
  exact L.finite_cover_mixed_extension M (fun i : I => (U i.val).1)
    (by intro x _; obtain ⟨i,hi,hx⟩ := hic x; exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩)
    (fun i => (U i.val).2) (fun i => ⟨i.val,hUx i.val⟩)
    (fun i => Classical.choice (he i.val)) (fun i => Classical.choice (hd i.val)) s hD w

end PiExponentSeshadri.Geometry

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.SectionImageSupport
section
namespace OAI

namespace PiExponent.SectionImageSupport
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionImageIdeal

variable {X : Scheme.{0}} {M : X.Modules}

lemma isoOpen_preimage_on_frame (φ : M ⟶ structureSheaf X) (U : X.Opens)
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    U.ι ⁻¹ᵁ SectionOpens.isoOpen φ = U.toScheme.basicOpen
      (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map φ ≫
        (Scheme.Modules.restrictUnitIso U.ι).hom)) := by
  rw [← SectionOpens.isoOpen_restrict φ U.ι]
  let ψ := (Scheme.Modules.restrictFunctor U.ι).map φ
  calc
    SectionOpens.isoOpen ψ = SectionOpens.isoOpen
        (ψ ≫ (Scheme.Modules.restrictUnitIso U.ι).hom) :=
      (SectionOpens.isoOpen_postcomp ψ (Scheme.Modules.restrictUnitIso U.ι)).symm
    _ = SectionOpens.isoOpen (e.inv ≫ ψ ≫ (Scheme.Modules.restrictUnitIso U.ι).hom) :=
      (SectionOpens.isoOpen_precomp e.symm _).symm
    _ = _ := by
      simpa only [coefficient, Iso.refl_hom, Category.comp_id] using!
        (isoOpen_eq_basicOpen (Iso.refl (O U.toScheme))
          (e.inv ≫ ψ ≫ (Scheme.Modules.restrictUnitIso U.ι).hom))

lemma preimage_basicOpen_topIso_hom (U : X.Opens) (a : Γ(U.toScheme,⊤)) :
    U.ι ⁻¹ᵁ X.basicOpen (U.topIso.hom a) = U.toScheme.basicOpen a := by
  rw [← U.ι_image_basicOpen_topIso_inv (U.topIso.hom a), U.ι.preimage_image_eq]
  rw [Iso.hom_inv_id_apply]

theorem imageIdealSheaf_support (L : LineBundle X)
    (φ : L.sheaf ⟶ structureSheaf X) :
    letI := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
    letI : SheafOfModules.IsQuasicoherent L.sheaf :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf).choose.isQuasicoherent
    ((imageIdealSheaf φ).support : Set X) = (SectionOpens.isoOpen φ : Set X)ᶜ := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  let : SheafOfModules.IsQuasicoherent L.sheaf :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf).choose.isQuasicoherent
  ext x
  obtain ⟨V, hxV, ⟨eV⟩⟩ := L.locallyRankOne x
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let A : X.affineOpens := ⟨W, hW⟩
  let e : L.sheaf.restrict W.ι ≅ structureSheaf W.toScheme := restrictOpenFrame hWV eV
  change x ∈ (imageIdealSheaf φ).support ↔ x ∉ SectionOpens.isoOpen φ
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := A) hxW,
    imageIdealSheaf_on_frame φ A e, X.zeroLocus_span, X.zeroLocus_singleton]
  apply not_congr
  change (⟨x, hxW⟩ : W.toScheme) ∈ W.ι ⁻¹ᵁ X.basicOpen
      (W.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor W.ι).map φ ≫
        (Scheme.Modules.restrictUnitIso W.ι).hom))) ↔
    (⟨x, hxW⟩ : W.toScheme) ∈ W.ι ⁻¹ᵁ SectionOpens.isoOpen φ
  rw [preimage_basicOpen_topIso_hom, isoOpen_preimage_on_frame φ W e]

end
end PiExponent.SectionImageSupport

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.CocycleTensor
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.LineBundleGluing
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open PiExponentSeshadri.Geometry PiExponentSeshadri.TensorPure
variable {X : Scheme} {ι : Type} {U : ι → X.Opens}

def Cocycle.one : Cocycle U where
  transition _ _ _ _ _ := 1
  restriction _ _ _ _ _ := by simp
  identity _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := one_mul _

def Cocycle.inverse (c : Cocycle U) : Cocycle U where
  transition i j W hi hj := (c.transition i j W hi hj)⁻¹
  restriction := by
    intro i j V W h hi hj
    have h' : restrictUnit h (c.transition i j _ hi hj) =
        c.transition i j _ (h.trans hi) (h.trans hj) := Units.ext (c.restriction i j h hi hj)
    exact congrArg Units.val ((map_inv (restrictUnit h) _).symm.trans (congrArg Inv.inv h'))
  identity i W hi := by rw [c.identity, inv_one]
  cocycle i j k W hi hj hk := by rw [← mul_inv, c.cocycle]

def inverseProduct (c : Cocycle U) (V : X.Opens)
    (s : sections c V) (t : sections c.inverse V) : sections (Cocycle.one (U := U)) V :=
  ⟨fun p => s.val p * t.val p, by
    constructor
    · intro i W W' hW hi h
      change X.presheaf.map (homOfLE h).op (_ * _) = _
      rw [map_mul, s.property.1 i W W' hW hi h, t.property.1 i W W' hW hi h]
    · intro i j W hW hi hj
      change s.val ⟨i,W,hW,hi⟩ * t.val ⟨i,W,hW,hi⟩ = 1 * _
      rw [s.property.2 i j W hW hi hj, t.property.2 i j W hW hi hj, one_mul]
      change (_ * _) * ((↑((c.transition i j W hi hj)⁻¹ : Γ(X,W)ˣ) : Γ(X,W)) * _) = _
      rw [mul_mul_mul_comm, Units.mul_inv, one_mul]⟩

def inverseProductMap (c : Cocycle U) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf)
      (presheaf c) (presheaf c.inverse) ⟶ presheaf (Cocycle.one (U := U)) where
  app V := ModuleCat.MonoidalCategory.tensorLift (inverseProduct c V.unop)
    (by intros; apply Subtype.ext; funext p; exact add_mul _ _ _)
    (by intros; apply Subtype.ext; funext p; exact mul_assoc _ _ _)
    (by intros; apply Subtype.ext; funext p; exact mul_add _ _ _)
    (by intros; apply Subtype.ext; funext p; exact mul_left_comm _ _ _)
  naturality {V W} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s t
    rfl

def trivialCoefficientMap : (structureSheaf X).val ⟶ presheaf (Cocycle.one (U := U)) where
  app V := ModuleCat.ofHom (R := Γ(X, V.unop))
    (X := ModuleCat.of Γ(X, V.unop) Γ(X, V.unop))
    (Y := ModuleCat.of Γ(X, V.unop) (sections (Cocycle.one (U := U)) V.unop)) {
    toFun a := ⟨fun p => X.presheaf.map (homOfLE p.2.property.1).op a, by
      constructor
      · intro i W W' hW hi h
        change (X.presheaf.map _ ≫ X.presheaf.map _) a = _
        rw [← Functor.map_comp]
        rfl
      · intros; exact (one_mul _).symm⟩
    map_add' a b := by apply Subtype.ext; funext p; exact map_add _ _ _
    map_smul' a b := by apply Subtype.ext; funext p; exact map_mul _ _ _ }
  naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    change (X.presheaf.map _ ≫ X.presheaf.map _) a = _
    rw [← Functor.map_comp]
    rfl

lemma cocycleUnit_restrict_isIso (c : Cocycle U) (i : ι) :
    IsIso ((modulePresheafRestrict (U i).ι).map ((adj X).unit.app (presheaf c))) := by
  let R : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules (U i).toScheme.ringCatSheaf.obj := modulePresheafRestrict (U i).ι
  have hη : IsIso ((adj (U i).toScheme).unit.app (R.obj (presheaf c))) :=
    sheafification_unit_isIso_of_iso _ (structureSheaf (U i).toScheme)
      (chartPresheafFrame c i)
  have hh : IsIso (R.map ((adj X).unit.app (presheaf c)) ≫
      ((moduleSheafificationRestrict (U i).ι).hom.app (presheaf c)).val) := by
    erw [sheafify_restrict_unit]
    exact hη
  let V : (U i).toScheme.Modules ⥤ PresheafOfModules (U i).toScheme.ringCatSheaf.obj :=
    SheafOfModules.forget (U i).toScheme.ringCatSheaf
  let hv : IsIso (C := PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
      (((moduleSheafificationRestrict (U i).ι).hom.app (presheaf c)).val) :=
    (V.mapIso ((moduleSheafificationRestrict (U i).ι).app (presheaf c))).isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hv).mp hh

lemma trivialCoefficientMap_frame (i : ι) :
    (modulePresheafRestrict (U i).ι).map (trivialCoefficientMap (U := U)) ≫
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom =
    (Scheme.Modules.restrictUnitIso (U i).ι).hom.val := by
  ext V a
  change X.presheaf.map (homOfLE (show (U i).ι ''ᵁ V.unop ≤ (U i).ι ''ᵁ V.unop from le_rfl)).op a = _
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id]
  change a = ((U i).ι.appIso V.unop).hom a
  simp only [Scheme.Opens.ι_appIso, Iso.refl_hom]
  rfl

lemma trivialCoefficientMap_restrict_isIso (i : ι) :
    IsIso ((modulePresheafRestrict (U i).ι).map (trivialCoefficientMap (U := U))) := by
  let V : (U i).toScheme.Modules ⥤ PresheafOfModules (U i).toScheme.ringCatSheaf.obj :=
    SheafOfModules.forget (U i).toScheme.ringCatSheaf
  have hv : IsIso (C := PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
      ((Scheme.Modules.restrictUnitIso (U i).ι).hom.val) :=
    (V.mapIso (Scheme.Modules.restrictUnitIso (U i).ι)).isIso_hom
  have hh : IsIso ((modulePresheafRestrict (U i).ι).map (trivialCoefficientMap (U := U)) ≫
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom) := by
    rw [trivialCoefficientMap_frame]
    exact hv
  let hc : IsIso (C := PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom :=
    (chartPresheafFrame (Cocycle.one (U := U)) i).isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hc).mp hh

lemma inverseProductMap_frame (c : Cocycle U) (i : ι) :
    (modulePresheafRestrict (U i).ι).map (inverseProductMap c) ≫
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom =
    (modulePresheafTensorRestrict (U i) (presheaf c) (presheaf c.inverse)).hom ≫
      PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := (U i).toScheme.presheaf)
        (chartPresheafFrame c i).hom (chartPresheafFrame c.inverse i).hom ≫
      (by
        let : MonoidalCategory (PresheafOfModules (U i).toScheme.ringCatSheaf.obj) :=
          PresheafOfModulesOfCommRing.monoidalCategory (R := (U i).toScheme.presheaf)
        exact (λ_ (structureSheaf (U i).toScheme).val).hom) := by
  let : MonoidalCategory (PresheafOfModules (U i).toScheme.ringCatSheaf.obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := (U i).toScheme.presheaf)
  let l := (modulePresheafRestrict (U i).ι).map (inverseProductMap c) ≫
    (chartPresheafFrame (Cocycle.one (U := U)) i).hom
  let r := (modulePresheafTensorRestrict (U i) (presheaf c) (presheaf c.inverse)).hom ≫
    PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := (U i).toScheme.presheaf)
      (chartPresheafFrame c i).hom (chartPresheafFrame c.inverse i).hom ≫
    (λ_ (structureSheaf (U i).toScheme).val).hom
  change l = r
  ext V : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s t => rfl
  | add a b ha hb =>
      exact ((l.app V).hom.map_add a b).trans
        ((congrArg₂ (· + ·) ha hb).trans ((r.app V).hom.map_add a b).symm)

lemma inverseProductMap_restrict_isIso (c : Cocycle U) (i : ι) :
    IsIso ((modulePresheafRestrict (U i).ι).map (inverseProductMap c)) := by
  let : MonoidalCategory (PresheafOfModules (U i).toScheme.ringCatSheaf.obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := (U i).toScheme.presheaf)
  let e := modulePresheafTensorRestrict (U i) (presheaf c) (presheaf c.inverse) ≪≫
    tensorIso (chartPresheafFrame c i) (chartPresheafFrame c.inverse i) ≪≫
      λ_ (structureSheaf (U i).toScheme).val
  have hh : IsIso ((modulePresheafRestrict (U i).ι).map (inverseProductMap c) ≫
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom) := by
    rw [inverseProductMap_frame]
    exact e.isIso_hom
  let hc : IsIso (C := PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom :=
    (chartPresheafFrame (Cocycle.one (U := U)) i).isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hc).mp hh

lemma sheafification_isIso_of_chart {P Q : PresheafOfModules X.ringCatSheaf.obj}
    (f : P ⟶ Q) (hcover : ⊤ ≤ ⨆ i, U i)
    (hf : ∀ i, IsIso ((modulePresheafRestrict (U i).ι).map f)) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f) := by
  apply PiExponent.NumericalAmpleness.isIso_of_locally_isIso
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover (show x ∈ (⊤ : X.Opens) from trivial))
  refine ⟨U i, hi, ?_⟩
  apply (NatIso.isIso_map_iff (moduleSheafificationRestrict (U i).ι) f).mpr
  have := hf i
  change IsIso ((PresheafOfModules.sheafification (𝟙 (U i).toScheme.ringCatSheaf.obj)).map
    ((modulePresheafRestrict (U i).ι).map f))
  infer_instance

end PiExponentSeshadri.LineBundleGluing

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.CocycleTensorIso
section
namespace OAI

namespace PiExponentSeshadri.LineBundleGluing
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open PiExponentSeshadri.Geometry PiExponentSeshadri.TensorPure
variable {X : Scheme} {ι : Type} {U : ι → X.Opens}

lemma tensorHom_restrict_isIso (W : X.Opens)
    {P P' Q Q' : PresheafOfModules X.ringCatSheaf.obj} (f : P ⟶ P') (g : Q ⟶ Q')
    [IsIso ((modulePresheafRestrict W.ι).map f)]
    [IsIso ((modulePresheafRestrict W.ι).map g)] :
    IsIso ((modulePresheafRestrict W.ι).map
      (PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := X.presheaf) f g)) := by
  let R := modulePresheafRestrict W.ι
  let : MonoidalCategory (PresheafOfModules W.toScheme.ringCatSheaf.obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := W.toScheme.presheaf)
  have hh : IsIso (R.map (PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := X.presheaf) f g) ≫
      (modulePresheafTensorRestrict W P' Q').hom) := by
    rw [modulePresheafTensorRestrict_natural]
    change IsIso (_ ≫ (R.map f ⊗ₘ R.map g))
    infer_instance
  let hc : IsIso (C := PresheafOfModules W.toScheme.ringCatSheaf.obj)
      (modulePresheafTensorRestrict W P' Q').hom :=
    (modulePresheafTensorRestrict W P' Q').isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules W.toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hc).mp hh

def cocycleTensorComparison (c d : Cocycle U) (hcover : ⊤ ≤ ⨆ i, U i) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf)
        (presheaf c) (presheaf d)) ≅ moduleTensor X (sheaf c) (sheaf d) := by
  let f := PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := X.presheaf)
    ((adj X).unit.app (presheaf c)) ((adj X).unit.app (presheaf d))
  have ht : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f) := by
    apply sheafification_isIso_of_chart f hcover
    intro i
    have := cocycleUnit_restrict_isIso c i
    have := cocycleUnit_restrict_isIso d i
    exact tensorHom_restrict_isIso (U i) _ _
  exact @asIso _ _ _ _ ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f) ht

def trivialSheafIso (hcover : ⊤ ≤ ⨆ i, U i) :
    sheaf (Cocycle.one (U := U)) ≅ structureSheaf X := by
  have ht : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (trivialCoefficientMap (U := U))) :=
    sheafification_isIso_of_chart _ hcover trivialCoefficientMap_restrict_isIso
  exact (@asIso _ _ _ _ ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (trivialCoefficientMap (U := U))) ht).symm ≪≫
      (asIso (adj X).counit).app (structureSheaf X)

def tensorInverseIso (c : Cocycle U) (hcover : ⊤ ≤ ⨆ i, U i) :
    moduleTensor X (sheaf c) (sheaf c.inverse) ≅ structureSheaf X := by
  have ht : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (inverseProductMap c)) :=
    sheafification_isIso_of_chart _ hcover (inverseProductMap_restrict_isIso c)
  exact (cocycleTensorComparison c c.inverse hcover).symm ≪≫
    @asIso _ _ _ _ ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (inverseProductMap c)) ht ≪≫
      trivialSheafIso hcover

end
end PiExponentSeshadri.LineBundleGluing

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.LineBundleInverse
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme}

def LineBundle.inverseCover (L : LineBundle X) (x : X) : X.Opens :=
  (L.locallyRankOne x).choose

lemma LineBundle.mem_inverseCover (L : LineBundle X) (x : X) :
    x ∈ L.inverseCover x := (L.locallyRankOne x).choose_spec.1

def LineBundle.inverseCoverFrame (L : LineBundle X) (x : X) :
    L.sheaf.restrict (L.inverseCover x).ι ≅ structureSheaf (L.inverseCover x).toScheme :=
  (L.locallyRankOne x).choose_spec.2.some

lemma LineBundle.inverseCover_covers (L : LineBundle X) :
    ⊤ ≤ ⨆ x, L.inverseCover x := by
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, L.mem_inverseCover x⟩

def LineBundle.inverseCocycle (L : LineBundle X) :
    LineBundleGluing.Cocycle L.inverseCover :=
  LineBundleFrameCocycle.ofFrames L.sheaf L.inverseCover L.inverseCoverFrame

def LineBundle.inverse (L : LineBundle X) : LineBundle X :=
  LineBundleGluing.lineBundle L.inverseCocycle.inverse L.inverseCover_covers

def lineTensorInverseIso (L : LineBundle X) :
    moduleTensor X L.sheaf L.inverse.sheaf ≅ structureSheaf X :=
  moduleTensorIso
    (LineBundleFrameCocycle.isoSheaf L.sheaf L.inverseCover L.inverseCoverFrame
      L.inverseCover_covers) (Iso.refl _) ≪≫
    LineBundleGluing.tensorInverseIso L.inverseCocycle L.inverseCover_covers

def moduleTensorInverseCancelIso (M : X.Modules) (L : LineBundle X) :
    moduleTensor X (moduleTensor X M L.sheaf) L.inverse.sheaf ≅ M :=
  moduleLineTensorAssoc M L L.inverse ≪≫
    moduleTensorIso (Iso.refl M) (lineTensorInverseIso L) ≪≫ moduleTensorRightUnit M

def LineBundle.dualSection (L : LineBundle X) (s : structureSheaf X ⟶ L.sheaf) :
    L.inverse.sheaf ⟶ structureSheaf X :=
  (moduleTensorUnit L.inverse.sheaf).inv ≫ moduleTensorMap s (𝟙 _) ≫
    (lineTensorInverseIso L).hom

end
end PiExponentSeshadri.Geometry

end OAI
end
