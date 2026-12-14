-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B054
import OAI.Cluster.B066
import OAI.Cluster.B062
import OAI.Cluster.B065
import OAI.Cluster.B034
import OAI.Cluster.B014
import OAI.Cluster.B035
import OAI.Cluster.B020
import OAI.Cluster.B060
import OAI.Cluster.B045
import OAI.Cluster.B061
import OAI.Cluster.B025
import OAI.Cluster.B063
import OAI.Cluster.B040
import OAI.Cluster.B012
import OAI.Cluster.B055
import OAI.Cluster.B056
import OAI.Cluster.B057
import OAI.Cluster.B046
import OAI.Cluster.B058
import OAI.Cluster.B047

-- Begin OAI.NumberTheory.PiExponent.Cohomology.EulerCutoff
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.ProjectiveO1
variable {X : Scheme.{0}}

theorem eulerCharacteristic_eq_of_le_of_cohomology_zero
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (d e : ℕ) (hde : d ≤ e)
    (hzero : ∀ q : ℕ, d < q → ∀ z : cohomology M q, z = 0) :
    eulerCharacteristic p e M = eulerCharacteristic p d M := by
  induction e, hde using Nat.le_induction with
  | base => rfl
  | succ e hde ih =>
    calc
      eulerCharacteristic p (e+1) M = eulerCharacteristic p e M := by
        simpa only [Nat.add_sub_cancel] using
          eulerCharacteristic_eq_pred_of_cohomology_zero p M (e+1)
            (hzero (e+1) (by omega))
      _ = eulerCharacteristic p d M := ih

theorem eulerCharacteristic_projective_eq_dimension
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H : LineBundle X) (hH : H.IsAmple) (M : LineBundle X)
    (d : ℕ) (hdim : topologicalKrullDim X ≤ d) :
    eulerCharacteristic p r M.sheaf = eulerCharacteristic p d M.sheaf := by
  let : IsProper p := by rw [← hi]; infer_instance
  rcases le_total d r with h | h
  · exact eulerCharacteristic_eq_of_le_of_cohomology_zero p M.sheaf d r h
      (lineBundle_cohomology_zero_of_dimension_le d p H hH M hdim)
  · symm
    apply eulerCharacteristic_eq_of_le_of_cohomology_zero p M.sheaf r d h
    intro q hq z
    exact lineBundle_cohomology_eq_zero_of_projective_embedding r i M q (by omega) z

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.AffineJetSupport
section
namespace OAI

noncomputable section
namespace PiExponent.AffineJetSupport
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.BlowupJetSurjectivity
variable {X Y : Scheme}

private theorem map_bijective_of_eq {T : Type*} [Category T] [Quiver.IsThin T]
    (F : Tᵒᵖ ⥤ AddCommGrpCat) {U V : T}
    (h : U = V) (i : U ⟶ V) : Function.Bijective (F.map i.op) := by
  subst V
  have hi : i = 𝟙 U := Subsingleton.elim _ _
  subst i
  rw [op_id]
  erw [F.map_id]
  exact Function.bijective_id

theorem restriction_surjective_of_iso {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (h : Function.Surjective (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)) :
    Function.Surjective (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  intro s
  obtain ⟨t, ht⟩ := h (e.hom.app U s)
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).surjective t
  refine ⟨r, (ConcreteCategory.bijective_of_isIso (e.hom.app U)).injective ?_⟩
  have hn := CategoryTheory.congr_fun
    (e.hom.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) r
  change e.hom.app U (M.presheaf.map _ r) = N.presheaf.map _ (e.hom.app ⊤ r) at hn
  rw [hn, hr, ht]

theorem pushforward_restriction_bijective (f : Y ⟶ X) (M : Y.Modules) (U : X.Opens)
    (hU : f ⁻¹ᵁ U = ⊤) :
    Function.Bijective (((Scheme.Modules.pushforward f).obj M).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op) := by
  rw [Scheme.Modules.pushforward_obj_presheaf_map]
  have he : f ⁻¹ᵁ U = f ⁻¹ᵁ (⊤ : X.Opens) := by simp [hU]
  exact map_bijective_of_eq M.presheaf he _

theorem subscheme_preimage_eq_top (I : X.IdealSheafData) (U : X.Opens)
    (hs : (I.support : Set X) ⊆ U) : I.subschemeι ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro x hx
  apply hs
  rw [← I.range_subschemeι]
  exact ⟨x, rfl⟩

theorem twistedQuotient_restriction_surjective (I : X.IdealSheafData)
    (A : LineBundle X) (n : ℕ) (U : X.Opens)
    (hs : (I.support : Set X) ⊆ U) :
    Function.Surjective (((moduleTwistFunctor A n).obj (jetQuotient I)).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op) := by
  apply restriction_surjective_of_iso
    (ProjectionFormula.twistIso I.subschemeι (PiExponentSeshadri.IdealModule.unit I.subscheme) A n).symm U
  exact (pushforward_restriction_bijective I.subschemeι _ U
    (subscheme_preimage_eq_top I U hs)).surjective

def restrictionSectionsIso (M : X.Modules) (U : X.Opens) :
    Γ(M.restrict U.ι, ⊤) ≅ Γ(M,U) :=
  M.restrictAppIso U.ι ⊤ ≪≫ M.presheaf.mapIso (eqToIso U.ι_image_top.symm).op

def sectionsIso {M N : X.Modules} (e : M ≅ N) (U : X.Opens) : Γ(M,U) ≅ Γ(N,U) :=
  ((Scheme.Modules.toPresheaf X).mapIso e).app (op U)

def localQuotientEquiv (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme) :
    Γ((moduleTwistFunctor A n).obj (jetQuotient I), U.1) ≃
      (Γ(X,U.1) ⧸ I.ideal U) :=
  (restrictionSectionsIso ((moduleTwistFunctor A n).obj (jetQuotient I)) U.1).symm.addCommGroupIsoToAddEquiv.toEquiv |>.trans
    ((sectionsIso ((moduleTwistRestrictFrame A U.1 e n).app (jetQuotient I)) ⊤).addCommGroupIsoToAddEquiv.toEquiv.trans
      ((restrictionSectionsIso (jetQuotient I) U.1).addCommGroupIsoToAddEquiv.toEquiv.trans
        (I.subschemeObjIso U).commRingCatIsoToRingEquiv.toEquiv))

def globalQuotientValue (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (s : GlobalSections X ((moduleTwistFunctor A n).obj (jetQuotient I))) :
    Γ(X,U.1) ⧸ I.ideal U :=
  localQuotientEquiv I A n U e
    (((moduleTwistFunctor A n).obj (jetQuotient I)).presheaf.map
      (homOfLE (le_top : U.1 ≤ ⊤)).op
      (moduleSectionEquiv ((moduleTwistFunctor A n).obj (jetQuotient I)) s))

theorem globalQuotientValue_surjective (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (hs : (I.support : Set X) ⊆ U.1) :
    Function.Surjective (globalQuotientValue I A n U e) :=
  (localQuotientEquiv I A n U e).surjective.comp
    ((twistedQuotient_restriction_surjective I A n U.1 hs).comp
      (moduleSectionEquiv ((moduleTwistFunctor A n).obj (jetQuotient I))).surjective)

end PiExponent.AffineJetSupport
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveGlobalPolynomials
section
namespace OAI

namespace PiExponent.ProjectiveGlobalPolynomials
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
open GeometrySupport ProjectiveTwistCech ProjectiveMonomialCech

variable {X : Scheme.{0}} {σ R : Type} [CommRing R] [Fintype σ]
variable {U : σ → X.Opens} {M : X.Modules} {n : ℕ}

private abbrev schemeFreeOpen (X : Scheme.{0}) (V : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf V

def globalCochain (U : σ → X.Opens) (M : X.Modules)
    (b : structureSheaf X ⟶ M) : CechHigher.Cochain X.ringCatSheaf U M 0 :=
  CechHigher.augmentation X.ringCatSheaf U M ⊤ (fun _ => le_top)
    ((PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom ≫ b)

def globalLaurent (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ProjectiveMonomialCechHigher.Cochain σ (Laurent σ R (n : ℤ)) 0 :=
  P.toLaurent (globalCochain U M b)

lemma globalLaurent_closed (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ProjectiveMonomialCechHigher.differential (globalLaurent P b) = 0 := by
  rw [globalLaurent, ← P.toLaurent_differential]
  rw [globalCochain]
  erw [CechHigher.augmentation_closed]
  funext t
  exact map_zero _

theorem existsUnique_polynomial [Nonempty σ] (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ t, GradedH0.polynomialLaurent n p = globalLaurent P b t := by
  exact GradedH0.zeroth_cocycle_unique_homogeneous_polynomial n (globalLaurent P b)
    (fun t => P.regular 0 t _) (globalLaurent_closed P b)

lemma globalLaurent_injective (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (hcover : (⨆ i, U i) = ⊤) : Function.Injective (globalLaurent P) := by
  intro b c h
  apply (cancel_epi (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom).mp
  apply CechZero.augmentation_injective X.ringCatSheaf U M ⊤ (fun _ => le_top)
    (by rw [hcover])
  funext t
  apply P.injective 0 t
  exact congrFun h t

theorem existsUnique_section (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (hcover : (⨆ i, U i) = ⊤) (p : MvPolynomial.homogeneousSubmodule σ R n) :
    ∃! b : structureSheaf X ⟶ M,
      ∀ t, globalLaurent P b t = GradedH0.polynomialLaurent n p := by
  have hreg (t : Fin 1 → σ) :
      RegularOn (Set.range t) (GradedH0.polynomialLaurent n p) := by
    intro a ha i hi
    exact False.elim (GradedH0.polynomialLaurent_regular n p a ha i hi)
  choose c hc using fun t => P.surjective 0 t (GradedH0.polynomialLaurent n p) (hreg t)
  have hcoeff : P.toLaurent c = fun _ => GradedH0.polynomialLaurent n p := funext hc
  have hconst : ProjectiveMonomialCechHigher.differential
      (fun _ : Fin 1 → σ => GradedH0.polynomialLaurent n p) = 0 := by
    funext t
    change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • GradedH0.polynomialLaurent n p) = 0
    rw [Fin.sum_univ_two]
    simp
  have hclosed : CechHigher.differential X.ringCatSheaf U M c =
      fun t => (0 : schemeFreeOpen X (CechHigher.intersection U t) ⟶ M) := by
    funext t
    apply P.injective 1 t
    have h := congrFun (P.toLaurent_differential c) t
    rw [hcoeff, hconst] at h
    exact h.trans (P.coefficient 1 t).map_zero.symm
  obtain ⟨b, hb⟩ := CechZero.augmentation_exists X.ringCatSheaf U M ⊤ (fun _ => le_top)
    (by rw [hcover]) c hclosed
  let s : structureSheaf X ⟶ M :=
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).inv ≫ b
  have hs : globalLaurent P s = fun _ => GradedH0.polynomialLaurent n p := by
    unfold globalLaurent globalCochain s
    erw [Iso.hom_inv_id_assoc, hb]
    exact hcoeff
  refine ⟨s, fun t => congrFun hs t, ?_⟩
  intro z hz
  apply globalLaurent_injective P hcover
  exact (funext hz).trans hs.symm

def representedRestriction (V : X.Opens) (N : X.Modules) (b : structureSheaf X ⟶ N) :
    freeOpen X.ringCatSheaf V ⟶ N :=
  freeOpenMap X.ringCatSheaf (homOfLE (show V ≤ ⊤ from le_top)) ≫
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom ≫ b

omit [Fintype σ] in
lemma globalCochain_restrict (U : σ → X.Opens) (N : X.Modules)
    (b : structureSheaf X ⟶ N) (t : Fin 1 → σ) :
    globalCochain U N b t = freeOpenMap X.ringCatSheaf
      (homOfLE (iInf_le (fun j => U (t j)) 0)) ≫ representedRestriction (U (t 0)) N b := by
  change freeOpenMap X.ringCatSheaf _ ≫ _ = freeOpenMap X.ringCatSheaf _ ≫
    (freeOpenMap X.ringCatSheaf _ ≫ _)
  simp only [freeOpenMap]
  erw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

open PiExponentSeshadri.Projective PiExponentSeshadri.Frames PiExponentSeshadri.ProjectiveChartSections
open GeometrySupport.ProjectiveCoordinateAcyclicity GeometrySupport.ProjectiveTupleCharts
open GeometrySupport.ProjectiveLaurentVertex GeometrySupport.ProjectiveGlobalPolynomialAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra
variable (L : X.Modules) (s : σ → (structureSheaf X ⟶ L)) (k : R →+* Γ(X,⊤))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade R σ)) (hf : sectionsMorphism k s hc = f.hom)

def coordinateChartPolynomial (n : ℕ) (i : σ)
    (b : structureSheaf X ⟶ modulePow X L n) : MvPolynomial (ChartVariables i) R :=
  framedHomRingEquiv (PiExponentSeshadri.SectionOpens.isoOpen (s i)) (modulePow X L n)
    (coordinatePowerFrame (s i) n) (coordinateSectionRingEquiv L k s hc f hf i)
    (representedRestriction (PiExponentSeshadri.SectionOpens.isoOpen (s i)) _ b)

omit [Fintype σ] in

lemma coordinateChartPolynomial_coefficient (n : ℕ) (i : σ)
    (b : structureSheaf X ⟶ modulePow X L n) :
    coordinateChartPolynomial L s k hc f hf n i b =
      coordinateSectionRingEquiv L k s hc f hf i
        ((PiExponentSeshadri.SectionOpens.isoOpen (s i)).topIso.hom
          (coefficient (coordinatePowerFrame (s i) n)
            (restrictSection (PiExponentSeshadri.SectionOpens.isoOpen (s i)).ι b))) := by
  change coordinateSectionRingEquiv L k s hc f hf i
    (framedHomCoefficientsEquiv _ _ (coordinatePowerFrame (s i) n)
      (freeOpenMap X.ringCatSheaf (homOfLE le_top) ≫
        (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom ≫ b)) = _
  rw [framedHomCoefficientsEquiv_globalSection]

lemma coordinate_globalLaurent_vertex (n : ℕ)
    (b : structureSheaf X ⟶ modulePow X L n) (t : Fin 1 → σ) :
    globalLaurent (coordinateLaurentCechPresentation L s k hc f hf n) b t =
      vertexLaurent (t 0) (n : ℤ) (coordinateChartPolynomial L s k hc f hf n (t 0) b) := by
  change coordinateTupleCoefficient L s k hc f hf n 0 t
    (globalCochain (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) _ b t) = _
  rw [globalCochain_restrict]
  exact coordinateTupleCoefficient_restrictVertex L s k hc f hf n 0 t _

theorem coordinate_existsUnique_polynomial [Nonempty σ] (n : ℕ)
    (b : structureSheaf X ⟶ modulePow X L n) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ i, dehomogenize i p.val = coordinateChartPolynomial L s k hc f hf n i b := by
  obtain ⟨p, hp, hu⟩ := existsUnique_polynomial
    (coordinateLaurentCechPresentation L s k hc f hf n) b
  refine ⟨p, ?_, ?_⟩
  · intro i
    apply vertexLaurent_injective i (n : ℤ)
    rw [vertexLaurent_dehomogenize]
    exact (hp (fun _ => i)).trans (coordinate_globalLaurent_vertex L s k hc f hf n b _)
  · intro q hq
    apply hu q
    intro t
    calc
      GradedH0.polynomialLaurent n q = vertexLaurent (t 0) (n : ℤ)
          (dehomogenize (t 0) q.val) := (vertexLaurent_dehomogenize (t 0) n q).symm
      _ = vertexLaurent (t 0) (n : ℤ)
          (coordinateChartPolynomial L s k hc f hf n (t 0) b) := congrArg _ (hq (t 0))
      _ = _ := (coordinate_globalLaurent_vertex L s k hc f hf n b t).symm

theorem coordinate_existsUnique_section (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule σ R n) :
    ∃! b : structureSheaf X ⟶ modulePow X L n,
      ∀ i, dehomogenize i p.val = coordinateChartPolynomial L s k hc f hf n i b := by
  obtain ⟨b, hb, hu⟩ := existsUnique_section
    (coordinateLaurentCechPresentation L s k hc f hf n) hc p
  refine ⟨b, ?_, ?_⟩
  · intro i
    apply vertexLaurent_injective i (n : ℤ)
    rw [vertexLaurent_dehomogenize]
    exact (hb (fun _ => i)).symm.trans (coordinate_globalLaurent_vertex L s k hc f hf n b _)
  · intro z hz
    apply hu z
    intro t
    calc
      globalLaurent (coordinateLaurentCechPresentation L s k hc f hf n) z t =
          vertexLaurent (t 0) (n : ℤ) (coordinateChartPolynomial L s k hc f hf n (t 0) z) :=
        coordinate_globalLaurent_vertex L s k hc f hf n z t
      _ = vertexLaurent (t 0) (n : ℤ) (dehomogenize (t 0) p.val) := congrArg _ (hz (t 0)).symm
      _ = _ := vertexLaurent_dehomogenize (t 0) n p


end
end PiExponent.ProjectiveGlobalPolynomials

namespace PiExponent.ProjectiveO1
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveGlobalPolynomials
attribute [local irreducible] lineBundle coordinateSection scalars sectionsMorphism
variable {R σ : Type} [CommRing R] [Fintype σ]

def globalSectionChartPolynomial (n : ℕ) (i : σ)
    (b : structureSheaf (projectiveSpace R σ) ⟶
      modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n) :
    MvPolynomial (ChartVariables i) R :=
  coordinateChartPolynomial (X := projectiveSpace R σ) (R := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf (coordinateSection (R := R) (σ := σ))
    (scalars (R := R) (σ := σ)) (coordinateSection_cover (R := R) (σ := σ))
    (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n i b

theorem globalSection_homogeneous_polynomial [Nonempty σ] (n : ℕ)
    (b : structureSheaf (projectiveSpace R σ) ⟶
      modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ i, dehomogenize i p.val = globalSectionChartPolynomial n i b := by
  exact coordinate_existsUnique_polynomial (X := projectiveSpace R σ) (R := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf (coordinateSection (R := R) (σ := σ))
    (scalars (R := R) (σ := σ)) (coordinateSection_cover (R := R) (σ := σ))
    (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n b

theorem homogeneousPolynomial_globalSection (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule σ R n) :
    ∃! b : structureSheaf (projectiveSpace R σ) ⟶
      modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n,
      ∀ i, dehomogenize i p.val = globalSectionChartPolynomial n i b := by
  exact coordinate_existsUnique_section (X := projectiveSpace R σ) (R := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf (coordinateSection (R := R) (σ := σ))
    (scalars (R := R) (σ := σ)) (coordinateSection_cover (R := R) (σ := σ))
    (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n p

end
end PiExponent.ProjectiveO1

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.GlobalPolynomialCoefficientLaw
section
namespace OAI

noncomputable section
namespace PiExponent.GlobalPolynomialCoefficientLaw
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.Projective
attribute [local instance] MvPolynomial.gradedAlgebra

def CoefficientLaw {Y : Scheme} {M : Y.Modules} {A : Type} [CommRing A]
    (V : Y.Opens) (e : M.restrict V.ι ≅ structureSheaf V.toScheme)
    (E : Γ(Y,V) ≃+* A) (P : (structureSheaf Y ⟶ M) → A) : Prop :=
  ∀ s, P s = E (V.topIso.hom (coefficient e (restrictSection V.ι s)))

theorem coordinate_law {Y : Scheme} {R σ : Type} [CommRing R]
    (M : Y.Modules) (s : σ → (structureSheaf Y ⟶ M)) (k : R →+* Γ(Y,⊤))
    (hc : (⨆i,PiExponentSeshadri.SectionOpens.isoOpen (s i))=⊤)
    (f : Y ≅ Proj (PolyGrade R σ)) (hf : sectionsMorphism k s hc=f.hom)
    (n : ℕ) (z : σ) :
    CoefficientLaw (PiExponentSeshadri.SectionOpens.isoOpen (s z))
      (coordinatePowerFrame (s z) n) (coordinateSectionRingEquiv M k s hc f hf z)
      (ProjectiveGlobalPolynomials.coordinateChartPolynomial M s k hc f hf n z) :=
  fun b => ProjectiveGlobalPolynomials.coordinateChartPolynomial_coefficient M s k hc f hf n z b

theorem exists_power_frame_of_law {X Y : Scheme.{0}} {A B : Type}
    [CommRing A] [CommRing B] (L : LineBundle Y) (f : X ⟶ Y)
    (φ : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion φ]
    (V : Y.Opens) (g : Spec (CommRingCat.of A) ⟶ V.toScheme)
    (hg : φ ≫ f = g ≫ V.ι) (n : ℕ)
    (e : (modulePow Y L.sheaf n).restrict V.ι ≅ structureSheaf V.toScheme)
    (E : Γ(Y,V) ≃+* B) (P : (structureSheaf Y ⟶ modulePow Y L.sheaf n) → B)
    (hP : CoefficientLaw V e E P) (ev : B →+* A)
    (hev : ∀ q, (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (g.appTop (V.topIso.inv (E.symm q))) = ev q) :
    ∃ F : (modulePow X (L.pullback f).sheaf n).restrict φ ≅ O (Spec (CommRingCat.of A)),
      ∀ s, (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        (coefficient F (restrictSection φ (pullbackPowerSection L f n s))) = ev (P s) := by
  obtain ⟨F, hF⟩ := CompositePullbackFrame.exists_power_frame L f φ V g hg n e
  refine ⟨F, fun s => ?_⟩
  erw [hF s]
  have hcoef : V.topIso.inv (E.symm (P s)) = coefficient e (restrictSection V.ι s) := by
    rw [hP s, RingEquiv.symm_apply_apply]
    exact V.topIso.hom_inv_id_apply _
  rw [← hcoef]
  exact hev (P s)

end PiExponent.GlobalPolynomialCoefficientLaw
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveIntrinsicCoefficientLaw
section
namespace OAI

namespace PiExponent.ProjectiveIntrinsicCoefficientLaw
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.Projective
attribute [local instance] MvPolynomial.gradedAlgebra

structure CoordinateData (R σ : Type) [CommRing R] where
  scheme : Scheme.{0}
  sheaf : scheme.Modules
  sections : σ → (structureSheaf scheme ⟶ sheaf)
  scalars : R →+* Γ(scheme,⊤)
  cover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (sections i)) = ⊤
  projectiveIso : scheme ≅ Proj (PolyGrade R σ)
  projective_eq : sectionsMorphism scalars sections cover = projectiveIso.hom

namespace CoordinateData
variable {R σ : Type} [CommRing R] (D : CoordinateData R σ)

def chartOpen (z : σ) : D.scheme.Opens := PiExponentSeshadri.SectionOpens.isoOpen (D.sections z)

def Sections (n : ℕ) : Type := structureSheaf D.scheme ⟶ modulePow D.scheme D.sheaf n

def Frame (n : ℕ) (z : σ) : Type :=
  (modulePow D.scheme D.sheaf n).restrict (D.chartOpen z).ι ≅
    structureSheaf (D.chartOpen z).toScheme

def frame (n : ℕ) (z : σ) : D.Frame n z := coordinatePowerFrame (D.sections z) n

def ringEquiv (z : σ) : Γ(D.scheme,D.chartOpen z) ≃+* MvPolynomial (ChartVariables z) R :=
  coordinateSectionRingEquiv D.sheaf D.scalars D.sections D.cover D.projectiveIso D.projective_eq z

def polynomial (n : ℕ) (z : σ) : D.Sections n → MvPolynomial (ChartVariables z) R :=
  ProjectiveGlobalPolynomials.coordinateChartPolynomial D.sheaf D.sections D.scalars
    D.cover D.projectiveIso D.projective_eq n z

def Law (n : ℕ) (z : σ) : Prop :=
  GlobalPolynomialCoefficientLaw.CoefficientLaw (D.chartOpen z) (D.frame n z)
    (D.ringEquiv z) (D.polynomial n z)

theorem law (n : ℕ) (z : σ) : D.Law n z :=
  GlobalPolynomialCoefficientLaw.coordinate_law D.sheaf D.sections D.scalars
    D.cover D.projectiveIso D.projective_eq n z

end CoordinateData

attribute [local irreducible] ProjectiveO1.lineBundle ProjectiveO1.coordinateSection
  ProjectiveO1.scalars ProjectiveO1.coordinateCocycle sectionsMorphism
  CoordinateAtlas.morphism atlasOfFramedSections
  CoordinateData.chartOpen CoordinateData.Sections CoordinateData.Frame
  CoordinateData.frame CoordinateData.ringEquiv CoordinateData.polynomial CoordinateData.Law

variable {R σ : Type} [CommRing R]

def intrinsicData : CoordinateData R σ where
  scheme := ProjectiveO1.projectiveSpace R σ
  sheaf := (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
  sections := ProjectiveO1.coordinateSection
  scalars := ProjectiveO1.scalars
  cover := ProjectiveO1.coordinateSection_cover
  projectiveIso := Iso.refl (ProjectiveO1.projectiveSpace R σ)
  projective_eq := ProjectiveO1.coordinate_sectionsMorphism_identity

def intrinsicBundle : LineBundle (intrinsicData (R := R) (σ := σ)).scheme :=
  ProjectiveO1.lineBundle (R := R) (σ := σ)

@[simp] theorem intrinsicBundle_sheaf :
    (intrinsicBundle (R := R) (σ := σ)).sheaf = (intrinsicData (R := R) (σ := σ)).sheaf := rfl

attribute [local semireducible] CoordinateData.Sections CoordinateData.chartOpen
  CoordinateData.polynomial CoordinateData.ringEquiv

theorem intrinsic_polynomial (n : ℕ) (z : σ) :
    (intrinsicData (R := R) (σ := σ)).polynomial n z =
      ProjectiveO1.globalSectionChartPolynomial (R := R) (σ := σ) n z := rfl

theorem intrinsic_ringEquiv (z : σ) :
    (intrinsicData (R := R) (σ := σ)).ringEquiv z =
      WeightedChartRingEvaluation.ambientRingEquiv (R := R) z := rfl

attribute [local irreducible] intrinsicData intrinsicBundle
  CoordinateData.Sections CoordinateData.chartOpen CoordinateData.polynomial CoordinateData.ringEquiv

theorem intrinsic_law (n : ℕ) (z : σ) : (intrinsicData (R := R) (σ := σ)).Law n z :=
  CoordinateData.law _ n z

end
end PiExponent.ProjectiveIntrinsicCoefficientLaw

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveSectionExtension
section
namespace OAI

namespace PiExponent.ProjectiveSectionExtension
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
open GeometrySupport

variable {X Y : Scheme.{0}}

def quotientPowerRestriction (L : LineBundle Y) (f : X ⟶ Y) (n : ℕ)
    (s : GlobalSections Y (modulePow Y L.sheaf n)) :
    GlobalSections Y ((moduleTwistFunctor L n).obj
      ((Scheme.Modules.pushforward f).obj (structureSheaf X))) :=
  s ≫ (moduleTwistUnitIso L n).inv ≫
    (moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f)

lemma idealModule_isFinitePresentation [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsClosedImmersion f] :
    (PiExponentSeshadri.IdealModule.idealModule f).IsFinitePresentation := by
  let : (PiExponentSeshadri.IdealModule.unit X).IsFinitePresentation :=
    LineBundleCoherent.structureSheaf_isFinitePresentation
  let : (PiExponentSeshadri.IdealModule.unit Y).IsFinitePresentation :=
    LineBundleCoherent.structureSheaf_isFinitePresentation
  let : ((Scheme.Modules.pushforward f).obj
      (PiExponentSeshadri.IdealModule.unit X)).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward f).obj
        (PiExponentSeshadri.IdealModule.unit X))).choose.isQuasicoherent
  exact FiniteGlobalPresentation.kernel_isFinitePresentation
    (PiExponentSeshadri.IdealModule.structureMap f)

theorem quotientPowerRestriction_surjective_of_h1_zero
    (L : LineBundle Y) (f : X ⟶ Y) [IsClosedImmersion f] (n : ℕ)
    (hzero : ∀ x : cohomology
      ((moduleTwistFunctor L n).obj (PiExponentSeshadri.IdealModule.idealModule f)) 1, x = 0) :
    Function.Surjective (quotientPowerRestriction L f n) := by
  let S := ShortComplex.mk (PiExponentSeshadri.IdealModule.inclusion f)
    (PiExponentSeshadri.IdealModule.structureMap f) (kernel.condition _)
  have hS : S.ShortExact := PiExponentSeshadri.IdealModule.closedSequence_exact f
  have hsurj := SerreSectionLifting.globalSections_surjective_of_h1_zero
    (S.map (moduleTwistFunctor L n)) (moduleTwistFunctor_shortExact L n S hS) hzero
  intro s
  obtain ⟨t, ht⟩ := hsurj s
  refine ⟨t ≫ (moduleTwistUnitIso L n).hom, ?_⟩
  change t ≫ (moduleTwistFunctor L n).map
    (PiExponentSeshadri.IdealModule.structureMap f) = s at ht
  change (t ≫ (moduleTwistUnitIso L n).hom) ≫ (moduleTwistUnitIso L n).inv ≫ _ = s
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  exact ht

theorem eventual_projective_quotientPowerRestriction_surjective
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (quotientPowerRestriction (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n) := by
  let := idealModule_isFinitePresentation f
  obtain ⟨N, hN⟩ := ProjectiveO1.serre_vanishing R σ
    (PiExponentSeshadri.IdealModule.idealModule f)
  exact ⟨N, fun n hn => quotientPowerRestriction_surjective_of_h1_zero
    (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n (hN n hn 1 (by decide))⟩

end
end PiExponent.ProjectiveSectionExtension

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveSectionPullback
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectiveSectionExtension
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X Y : Scheme.{0}}

def globalPushEquiv (f : X ⟶ Y) (M : X.Modules) :
    GlobalSections X M ≃ GlobalSections Y ((Scheme.Modules.pushforward f).obj M) :=
  Equiv.ofBijective (fun s => PiExponentSeshadri.IdealModule.structureMap f ≫
    (Scheme.Modules.pushforward f).map s)
    (ClosedImmersionSerreTransfer.globalHom_push_bijective f M)

def quotientPowerIso (L : LineBundle Y) (f : X ⟶ Y) (n : ℕ) :
    (moduleTwistFunctor L n).obj ((Scheme.Modules.pushforward f).obj (structureSheaf X)) ≅
      (Scheme.Modules.pushforward f).obj (modulePow X (L.pullback f).sheaf n) :=
  (ProjectionFormula.twistIso f (structureSheaf X) L n).symm ≪≫
    (Scheme.Modules.pushforward f).mapIso (moduleTwistUnitIso (L.pullback f) n)

def quotientSectionsEquiv (L : LineBundle Y) (f : X ⟶ Y) (n : ℕ) :
    GlobalSections Y ((moduleTwistFunctor L n).obj
      ((Scheme.Modules.pushforward f).obj (structureSheaf X))) ≃
    GlobalSections X (modulePow X (L.pullback f).sheaf n) :=
  (Iso.homCongr (Iso.refl (structureSheaf Y)) (quotientPowerIso L f n)).trans
    (globalPushEquiv f _).symm

theorem quotientSectionsEquiv_restriction (L : LineBundle Y) (f : X ⟶ Y)
    (n : ℕ) (s : GlobalSections Y (modulePow Y L.sheaf n)) :
    quotientSectionsEquiv L f n (quotientPowerRestriction L f n s) =
      pullbackPowerSection L f n s := by
  apply (globalPushEquiv f _).injective
  change globalPushEquiv f _ ((globalPushEquiv f _).symm
    (quotientPowerRestriction L f n s ≫ (quotientPowerIso L f n).hom)) = _
  rw [Equiv.apply_symm_apply]
  change (s ≫ (moduleTwistUnitIso L n).inv ≫
    (moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f)) ≫
      (ProjectionFormula.twistIso f (structureSheaf X) L n).inv ≫
        (Scheme.Modules.pushforward f).map (moduleTwistUnitIso (L.pullback f) n).hom = _
  change _ = PiExponentSeshadri.IdealModule.structureMap f ≫
    (Scheme.Modules.pushforward f).map (pullbackPowerSection L f n s)
  erw [Category.assoc, Category.assoc]
  simpa only [PiExponentSeshadri.Frames.O, structureSheaf,
    PiExponentSeshadri.IdealModule.unit] using! ClosedRestrictionTensor.section_restriction_eq f L n s

theorem eventual_projective_pullbackPowerSection_surjective
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (pullbackPowerSection (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n) := by
  obtain ⟨N, hN⟩ := eventual_projective_quotientPowerRestriction_surjective f
  refine ⟨N, fun n hn t => ?_⟩
  obtain ⟨s, hs⟩ := hN n hn ((quotientSectionsEquiv _ f n).symm t)
  refine ⟨s, ?_⟩
  rw [← quotientSectionsEquiv_restriction, hs, Equiv.apply_symm_apply]

theorem eventual_projective_homogeneous_extension
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n →
      ∀ t : GlobalSections X (modulePow X
        ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f).sheaf n),
      ∃ s : GlobalSections (ProjectiveO1.projectiveSpace R σ)
          (modulePow _ (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf n),
        ∃ p : MvPolynomial.homogeneousSubmodule σ R n,
          pullbackPowerSection (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n s = t ∧
          ∀ i, PiExponentSeshadri.Projective.dehomogenize i p.val =
            ProjectiveO1.globalSectionChartPolynomial n i s := by
  obtain ⟨N, hN⟩ := eventual_projective_pullbackPowerSection_surjective f
  refine ⟨N, fun n hn t => ?_⟩
  obtain ⟨s, hs⟩ := hN n hn t
  obtain ⟨p, hp, _⟩ := ProjectiveO1.globalSection_homogeneous_polynomial n s
  exact ⟨s, p, hs, hp⟩

end PiExponent.ProjectiveSectionExtension
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.WeightedProjectiveAmple
section
namespace OAI

noncomputable section

namespace PiExponent.WeightedCompactification

open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

variable {R ι σ : Type} [CommRing R]

theorem lineBundle_ample [IsDomain R] [Finite σ] [Nonempty σ] (a : σ → ι →₀ ℕ) :
    (lineBundle (R := R) a).IsAmple :=
  LineBundle.IsAmple.pullback_closedImmersion (ProjectiveO1.lineBundle (R := R) (σ := σ))
    ProjectiveO1.lineBundle_ample (projectiveMonomialMap a)

end PiExponent.WeightedCompactification

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.CurveNormalizationPolarization
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
variable {E : Type} [Field E] [Algebra ℂ E]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

def parameterCurvePolarization : LineBundle (parameterCurve f hf) :=
  (ProjectiveO1.lineBundle (R := ℂ) (σ := Bool)).pullback (parameterCurveProjection f hf)

theorem parameterCurvePolarization_ample : (parameterCurvePolarization f hf).IsAmple := by
  let : CompactSpace (ProjectiveO1.projectiveSpace ℂ Bool) :=
    QuasiCompact.compactSpace_of_compactSpace (polynomialProjectiveProjection ℂ Bool)
  exact LineBundle.IsAmple.pullback_finite _ ProjectiveO1.lineBundle_ample
    (parameterCurveProjection f hf)

theorem parameterCurve_finiteLineCohomology :
    CurveDegree.FiniteLineCohomology (parameterCurveStructureMap f hf) := by
  intro L n hn
  have h0 := ProjectivePencil.H0_finite_complex (parameterCurveProjection f hf)
    (parameterCurve_not_isAffine f hf) L
  have h1 := ProjectivePencil.H1_finite_complex (parameterCurveProjection f hf) L
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact h0
  · exact h1

theorem parameterCurve_lineCohomologyTwoZero :
    CurveDegree.LineCohomologyTwoZero (parameterCurve f hf) := by
  intro L
  apply subsingleton_of_forall_eq 0
  intro x
  exact parameterCurve_lineBundle_ext_zero f hf L 2 (by omega) x

theorem parameterCurve_tensor_euler_add (L M : LineBundle (parameterCurve f hf)) :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.tensor M).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1 M.sheaf =
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) :=
  CurveDegree.tensor_euler_add _ (parameterCurve_dimension_le_one f hf)
    (parameterCurvePolarization f hf) (parameterCurvePolarization_ample f hf)
    (parameterCurve_finiteLineCohomology f hf) (parameterCurve_lineCohomologyTwoZero f hf) L M

theorem parameterCurve_power_euler (L : LineBundle (parameterCurve f hf)) (n : ℕ) :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.pow n).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) =
    (n : ℤ) * (eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf))) :=
  CurveDegree.power_euler _ (parameterCurve_dimension_le_one f hf)
    (parameterCurvePolarization f hf) (parameterCurvePolarization_ample f hf)
    (parameterCurve_finiteLineCohomology f hf) (parameterCurve_lineCohomologyTwoZero f hf) L n

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurvePlaceSectionDivisor
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.CurveNormalizationModel PiExponent.CurveModelPlaces
open PiExponent.CurveValuationCenter

namespace PiExponent.CurvePlaceSectionDivisor


variable {E : Type} [Field E] [Algebra ℂ E]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

def divisor (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0) :
    NormalizedPlace ℂ E →₀ ℕ :=
  Finsupp.domCongr (placesEquivNongenericPoints f hf).symm
    (SectionOrderDivisor.divisor (parameterCurveStructureMap f hf)
      (parameterCurve_dimension_le_one f hf) (parameterCurve_stalkDVR f hf) L s hs)

@[simp] theorem divisor_apply (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0)
    (p : NormalizedPlace ℂ E) :
    divisor f hf L s hs p =
      SectionOrderDivisor.orderAt (parameterCurve_stalkDVR f hf) L s
        ⟨placePoint f hf p, placePoint_ne_genericPoint f hf p⟩ := by
  rw [divisor, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

theorem degree_eq_euler_difference (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0)
    (hfiniteO : ∀ n ≤ 1,
      letI := Module.compHom (cohomology (structureSheaf (parameterCurve f hf)) n) (baseScalars (parameterCurveStructureMap f hf))
      FiniteDimensional ℂ (cohomology (structureSheaf (parameterCurve f hf)) n))
    (hfiniteL : ∀ n ≤ 1,
      letI := Module.compHom (cohomology L.sheaf n) (baseScalars (parameterCurveStructureMap f hf))
      FiniteDimensional ℂ (cohomology L.sheaf n)) :
    (divisor f hf L s hs).sum (fun _ n => (n : ℤ)) =
      eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) := by
  let : Subsingleton (cohomology (structureSheaf (parameterCurve f hf)) 2) := by
    apply subsingleton_of_forall_eq 0
    intro x
    exact parameterCurve_lineBundle_ext_zero f hf (L.pow 0) 2 (by omega) x
  rw [divisor, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp)]
  exact SectionOrderDivisor.divisor_degree_eq_euler_difference
    (parameterCurveStructureMap f hf) (parameterCurve_dimension_le_one f hf)
    (parameterCurve_stalkDVR f hf) L s hs hfiniteO hfiniteL

theorem degree_eq_euler_difference_full (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0) :
    (divisor f hf L s hs).sum (fun _ n => (n : ℤ)) =
      eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) :=
  degree_eq_euler_difference f hf L s hs
    (parameterCurve_finiteLineCohomology f hf (L.pow 0))
    (parameterCurve_finiteLineCohomology f hf L)

end PiExponent.CurvePlaceSectionDivisor

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurvePlaceSectionOrder
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CurveNormalizationModel PiExponent.CurveModelPlaces
open PiExponent.CurveValuationCenter PiExponent.CurvePlaceCenter
open PiExponent.LocalSectionOrder

namespace PiExponent.CurvePlaceSectionOrder


variable {E : Type} [Field E] [Algebra ℂ E]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

theorem divisor_eq_local_order (L : LineBundle (parameterCurve f hf))
    (s : GlobalSections (parameterCurve f hf) L.sheaf) (hs : s ≠ 0)
    (p : NormalizedPlace ℂ E)
    (e : (Scheme.Modules.pullback (centerMorphism f hf p)).obj L.sheaf ≅
      O (Spec (CommRingCat.of (PlaceValuationRing.ring p)))) :
    CurvePlaceSectionDivisor.divisor f hf L s hs p =
      (sectionOrder e (pullbackSection (centerMorphism f hf p) s)).toNat := by
  let : IsDiscreteValuationRing ((parameterCurve f hf).presheaf.stalk
      ((centerMorphism f hf p) (IsLocalRing.closedPoint (PlaceValuationRing.ring p)))) := by
    rw [centerMorphism_closedPoint]
    exact parameterCurve_stalkDVR f hf _ (placePoint_ne_genericPoint f hf p)
  have h := LocalPullbackSectionOrder.sectionOrder_eq_germ_order
    (centerMorphism f hf p) L s e
  have hp : (centerMorphism f hf p) (IsLocalRing.closedPoint (PlaceValuationRing.ring p)) ≠
      genericPoint (parameterCurve f hf) := by
    rw [centerMorphism_closedPoint]
    exact placePoint_ne_genericPoint f hf p
  have h' : (sectionOrder e (pullbackSection (centerMorphism f hf p) s)).toNat =
      SectionOrderDivisor.orderAt (parameterCurve_stalkDVR f hf) L s
        ⟨(centerMorphism f hf p) (IsLocalRing.closedPoint (PlaceValuationRing.ring p)), hp⟩ :=
    congrArg ENat.toNat h
  have heq : (⟨(centerMorphism f hf p) (IsLocalRing.closedPoint (PlaceValuationRing.ring p)), hp⟩ :
      SectionOrderDivisor.CurvePoint (parameterCurve f hf)) =
        ⟨placePoint f hf p, placePoint_ne_genericPoint f hf p⟩ := by
    apply Subtype.ext
    exact centerMorphism_closedPoint f hf p
  rw [heq] at h'
  exact (CurvePlaceSectionDivisor.divisor_apply f hf L s hs p).trans h'.symm

end PiExponent.CurvePlaceSectionOrder

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveGlobalCoordinateOrder
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CurveNormalizationModel PiExponent.CurveModelPlaces
open PiExponent.CurveValuationCenter PiExponent.CurvePlaceCenter
open PiExponent.LocalSectionOrder PiExponent.WeightedLocalLattice
open PiExponent.ProjectiveLatticePullback PiExponent.WeightedPolynomialPole

namespace PiExponent.CurveGlobalCoordinateOrder


variable {E σ : Type} [Field E] [Algebra ℂ E] [Fintype σ]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
variable (g : parameterCurve f hf ⟶ ProjectiveO1.projectiveSpace ℂ σ)
variable (y : σ → E) (z : σ) (hz : y z = 1)
variable (hg : parameterCurveGenericPoint f hf ≫ g =
  ProjectiveLocalCoefficients.normalizedMap (algebraMap ℂ E) y z hz)
include hg

omit [Fintype σ] in
theorem coordinateSection_ne_zero (b : σ) (hb : y b ≠ 0) :
    pullbackSection g (ProjectiveO1.coordinateSection b) ≠ 0 := by
  have hex : ∃ e : (Scheme.Modules.pullback (parameterCurveGenericPoint f hf ≫ g)).obj
      (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of E)),
      localCoefficient e (pullbackSection (parameterCurveGenericPoint f hf ≫ g)
        (ProjectiveO1.coordinateSection b)) = y b := by
    rw [hg]
    obtain ⟨e, he⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients
      (algebraMap ℂ E) y z hz
    exact ⟨e, he b⟩
  obtain ⟨e, he⟩ := hex
  obtain ⟨e', he'⟩ := CompositePullbackCoefficient.exists_frame (parameterCurveGenericPoint f hf) g e
  have heq := congrArg (fun c => (Scheme.ΓSpecIso (CommRingCat.of E)).hom c)
    (he' (ProjectiveO1.coordinateSection b))
  change localCoefficient e' (pullbackSection (parameterCurveGenericPoint f hf)
    (pullbackSection g (ProjectiveO1.coordinateSection b))) =
    localCoefficient e (pullbackSection (parameterCurveGenericPoint f hf ≫ g)
      (ProjectiveO1.coordinateSection b)) at heq
  rw [he] at heq
  intro hs
  rw [hs] at heq
  have hz' : pullbackSection (parameterCurveGenericPoint f hf)
      (0 : O (parameterCurve f hf) ⟶
        (Scheme.Modules.pullback g).obj (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf) = 0 := by
    simp [pullbackSection]
  rw [hz', (localCoefficient_eq_zero_iff _ _).mpr rfl] at heq
  exact hb heq.symm

theorem coordinate_divisor_order (p : NormalizedPlace ℂ E) (i : σ) (hi : y i ≠ 0)
    (hspan : generatedLattice (PlaceValuationRing.ring p) y Finset.univ =
      Submodule.span (PlaceValuationRing.ring p) {y i})
    (b : σ) (hb : y b ≠ 0) :
    (CurvePlaceSectionDivisor.divisor f hf
      ((ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).pullback g)
      (pullbackSection g (ProjectiveO1.coordinateSection b))
      (coordinateSection_ne_zero f hf g y z hz hg b hb) p : ℤ) =
      coordinateOrder p.valuation (y b) - coordinateOrder p.valuation (y i) := by
  have hmap := CurveGlobalMonomialLocal.centerMorphism_eq_latticeProjectiveMap
    f hf g y z hz hg p i hi hspan
  have hex : ∃ e : (Scheme.Modules.pullback (centerMorphism f hf p ≫ g)).obj
      (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf ≅
        O (Spec (CommRingCat.of (PlaceValuationRing.ring p))),
      ((sectionOrder e (pullbackSection (centerMorphism f hf p ≫ g)
        (ProjectiveO1.coordinateSection b))).toNat : ℤ) =
        coordinateOrder p.valuation (y b) - coordinateOrder p.valuation (y i) := by
    rw [hmap, PlaceValuationRing.valuation_eq_fractionAddValuation]
    obtain ⟨e, he⟩ := ProjectiveLatticeOrder.exists_frame_coordinate_orders
      (algebraMap ℂ (PlaceValuationRing.ring p)) y i hi hspan
    exact ⟨e, he b hb⟩
  obtain ⟨e, he⟩ := hex
  obtain ⟨e', he'⟩ := CompositePullbackCoefficient.exists_frame (centerMorphism f hf p) g e
  erw [CurvePlaceSectionOrder.divisor_eq_local_order f hf _ _ _ p e']
  have heq := congrArg
    (fun c => (Scheme.ΓSpecIso (CommRingCat.of (PlaceValuationRing.ring p))).hom c)
    (he' (ProjectiveO1.coordinateSection b))
  change localCoefficient e' (pullbackSection (centerMorphism f hf p)
    (pullbackSection g (ProjectiveO1.coordinateSection b))) =
      localCoefficient e (pullbackSection (centerMorphism f hf p ≫ g)
        (ProjectiveO1.coordinateSection b)) at heq
  unfold sectionOrder at he ⊢
  exact (congrArg (fun c : PlaceValuationRing.ring p =>
    ((IsDiscreteValuationRing.addVal (PlaceValuationRing.ring p) c).toNat : ℤ)) heq).trans he

end PiExponent.CurveGlobalCoordinateOrder

end

end OAI
end
