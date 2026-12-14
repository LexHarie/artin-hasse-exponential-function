-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B015
import OAI.Cluster.B016
import OAI.Cluster.B018
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
import OAI.Cluster.B035
import OAI.Cluster.B037
import OAI.Cluster.B034
import OAI.Cluster.B019
import OAI.Cluster.B012
import OAI.Cluster.B032
import OAI.Cluster.B033
import Mathlib.Algebra.Module.LocalizedModule.Away

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ProjectiveTwistAcyclicity
section
namespace OAI

namespace PiExponent.ProjectiveTwistAcyclicity

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Abelian
open PiExponentSeshadri.ModuleFlasque
open PiExponent.GeometrySupport.CechOne
open PiExponent.ProjectiveMonomialCech

universe u
variable {X : Scheme.{u}} {ι K : Type u} [Fintype ι] [AddCommGroup K]

private abbrev schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V

private abbrev schemeUnit : X.Modules := SheafOfModules.unit X.ringCatSheaf

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

structure LaurentChartPresentation (U : ι → X.Opens) (M : X.Modules) (d : ℤ) where
  vertex : ∀ i, (schemeFreeOpen (U i) ⟶ M) →+ Laurent ι K d
  vertex_regular : ∀ i b, RegularOn {i} (vertex i b)
  vertex_surjective : ∀ i p, RegularOn {i} p → ∃ b, vertex i b = p
  pair : ∀ i j, (schemeFreeOpen (U i ⊓ U j) ⟶ M) →+ Laurent ι K d
  pair_injective : ∀ i j, Function.Injective (pair i j)
  pair_regular : ∀ i j c, RegularOn {i, j} (pair i j c)
  pair_left : ∀ i j b, pair i j (restrictHom X.ringCatSheaf inf_le_left b) = vertex i b
  pair_right : ∀ i j b, pair i j (restrictHom X.ringCatSheaf inf_le_right b) = vertex j b
  triple : ∀ i j k, (schemeFreeOpen ((U i ⊓ U j) ⊓ U k) ⟶ M) →+ Laurent ι K d
  triple_first : ∀ i j k c, triple i j k
      (restrictHom X.ringCatSheaf inf_le_left c) = pair i j c
  triple_second : ∀ i j k c, triple i j k
      (restrictHom X.ringCatSheaf
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right) c) = pair j k c
  triple_outer : ∀ i j k c, triple i j k
      (restrictHom X.ringCatSheaf
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right) c) = pair i k c

theorem hasPrimitives_of_laurent_charts {U : ι → X.Opens} {M : X.Modules} {d : ℤ}
    (hd : 0 ≤ d) (P : LaurentChartPresentation (K := K) U M d) :
    HasPrimitives X.ringCatSheaf U M := by
  intro c hc
  let C (i j : ι) : Laurent ι K d := P.pair i j (c i j)
  have hregular : ∀ i j, RegularOn {i, j} (C i j) := fun i j => P.pair_regular i j _
  have hcoc : ∀ i j k, C i j + C j k = C i k := by
    intro i j k
    have h := congrArg (P.triple i j k) (hc i j k)
    erw [map_add] at h
    simpa only [P.triple_first, P.triple_second, P.triple_outer] using h
  obtain ⟨B, hB, hCB⟩ := nonnegative_twist_cech_exact hd C hregular hcoc
  choose b hb using fun i => P.vertex_surjective i (B i) (hB i)
  refine ⟨b, fun i j => ?_⟩
  apply P.pair_injective i j
  erw [map_sub, P.pair_right, P.pair_left, hb j, hb i]
  exact hCB i j

theorem ext_one_eq_zero_of_laurent_charts [IsNoetherian X]
    {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (d : ℤ) (hd : 0 ≤ d)
    (P : LaurentChartPresentation (K := K) U M d)
    (x : Ext.{u+1} (C := X.Modules) (schemeUnit (X := X)) M 1) : x = 0 := by
  let e : schemeFreeOpen (X := X) ⊤ ≅ schemeUnit (X := X) :=
    PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf
  have hz : ∀ z : Ext.{u+1} (C := X.Modules) (schemeFreeOpen ⊤) M 1, z = 0 := by
    apply ext_one_eq_zero_of_primitives X.ringCatSheaf U ⊤ (fun _ => le_top)
      (by rw [hcover]) M
    · intro i z
      exact PiExponentSeshadri.FiniteCoverCohomology.affine_open_ext_zero (U i) (hU i) M 0 z
    · exact hasPrimitives_of_laurent_charts hd P
  have h := congrArg (fun y => (Ext.mk₀ e.inv).comp y (zero_add 1))
    (hz ((Ext.mk₀ e.hom).comp x (zero_add 1)))
  simpa only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h

theorem ext_succ_eq_zero_of_laurent_cech_charts [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (d : ℤ) (hd : 0 ≤ d)
    (P : ProjectiveTwistCech.LaurentCechPresentation (K := K) U M d)
    (q : ℕ) (x : Ext.{u+1} (C := X.Modules) (schemeUnit (X := X)) M (q + 1)) : x = 0 := by
  let e : schemeFreeOpen (X := X) ⊤ ≅ schemeUnit (X := X) :=
    PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf
  have hz : ∀ z : Ext.{u+1} (C := X.Modules) (schemeFreeOpen ⊤) M (q + 1), z = 0 := by
    apply GeometrySupport.CechHigher.affine_ext_succ_eq_zero_of_injective_cech
      X M U ⊤ (fun _ => le_top) (by rw [hcover])
    · intro n t
      exact IsAffineOpen.iInf (fun i => hU (t i))
    · intro I hI n
      exact @GeometrySupport.FreeCechSections.injective_hasPrimitives _ _ U X.ringCatSheaf I hI n
    · exact P.hasPrimitives hd q
  have h := congrArg (fun y => (Ext.mk₀ e.inv).comp y (zero_add (q + 1)))
    (hz ((Ext.mk₀ e.hom).comp x (zero_add (q + 1))))
  simpa only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h

end
end PiExponent.ProjectiveTwistAcyclicity

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveFramedAtlas
section
namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Frames
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {K σ : Type u} [CommRing K] {X : Scheme.{u}}

theorem coordinatesMap_congr (k : K →+* Γ(X,⊤)) {a b : σ → Γ(X,⊤)} (h : a = b)
    (i : σ) (ha : a i = 1) (hb : b i = 1) :
    coordinatesMap X k a i ha = coordinatesMap X k b i hb := by
  subst b
  rfl

theorem atlasOfFramedSections_morphism_eq {M : X.Modules} (k : K →+* Γ(X,⊤))
    (s : σ → (O X ⟶ M)) (U V : X.OpenCover)
    (e : ∀ i, M.restrict (U.f i) ≅ O (U.X i))
    (f : ∀ j, M.restrict (V.f j) ≅ O (V.X j))
    (a : U.I₀ → σ) (b : V.I₀ → σ)
    (ha : ∀ i, coefficient (e i) (restrictSection (U.f i) (s (a i))) = 1)
    (hb : ∀ j, coefficient (f j) (restrictSection (V.f j) (s (b j))) = 1) :
    (atlasOfFramedSections k s U e a ha).morphism =
      (atlasOfFramedSections k s V f b hb).morphism := by
  apply U.hom_ext
  intro i
  apply (V.pullback₁ (U.f i)).hom_ext
  intro j
  change V.I₀ at j
  change pullback.fst (U.f i) (V.f j) ≫ (U.f i ≫ _) =
    pullback.fst (U.f i) (V.f j) ≫ (U.f i ≫ _)
  have hU : U.f i ≫ (atlasOfFramedSections k s U e a ha).morphism =
      coordinatesMap _ ((U.f i).appTop.hom.comp k)
        (fun q => coefficient (e i) (restrictSection (U.f i) (s q))) (a i) (ha i) :=
    CoordinateAtlas.cover_morphism (atlasOfFramedSections k s U e a ha) i
  have hV : V.f j ≫ (atlasOfFramedSections k s V f b hb).morphism =
      coordinatesMap _ ((V.f j).appTop.hom.comp k)
        (fun q => coefficient (f j) (restrictSection (V.f j) (s q))) (b j) (hb j) :=
    CoordinateAtlas.cover_morphism (atlasOfFramedSections k s V f b hb) j
  rw [hU, ← Category.assoc, pullback.condition, Category.assoc, hV]
  change pullback.fst (U.f i) (V.f j) ≫ coordinatesMap _ _ _ _ _ =
    pullback.snd (U.f i) (V.f j) ≫ coordinatesMap _ _ _ _ _
  rw [coordinatesMap_natural, coordinatesMap_natural]
  obtain ⟨c, hc⟩ := overlap_coefficients (U.f i) (V.f j)
    (pullback.fst (U.f i) (V.f j)) (pullback.snd (U.f i) (V.f j))
    (pullback.condition (f := U.f i) (g := V.f j)) (e i) (f j)
  have hscalar :
      (pullback.fst (U.f i) (V.f j)).appTop.hom.comp ((U.f i).appTop.hom.comp k) =
      (pullback.snd (U.f i) (V.f j)).appTop.hom.comp ((V.f j).appTop.hom.comp k) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc]
    congr 1
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      congrArg (fun q : pullback (U.f i) (V.f j) ⟶ X => q.appTop.hom)
        (pullback.condition (f := U.f i) (g := V.f j))
  simpa only [hscalar] using coordinatesMap_scale _
    ((pullback.fst (U.f i) (V.f j)).appTop.hom.comp ((U.f i).appTop.hom.comp k))
    _ _ (a i) (b j)
    (by simp only [ha, map_one]) (by simp only [hb, map_one]) c (fun q => hc (s q))

theorem sectionsMorphism_eq_framedAtlas {M : X.Modules} (k : K →+* Γ(X,⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (U : Scheme.OpenCover.{u,u} X) (e : ∀ i, M.restrict (U.f i) ≅ O (U.X i))
    (a : U.I₀ → σ)
    (ha : ∀ i, coefficient (e i) (restrictSection (U.f i) (s (a i))) = 1) :
    sectionsMorphism k s hcover = (atlasOfFramedSections k s U e a ha).morphism := by
  exact atlasOfFramedSections_morphism_eq k s _ U _ e _ a _ ha

theorem sectionsMorphism_eq_of_framed_local {M : X.Modules} (k : K →+* Γ(X,⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (U : Scheme.OpenCover.{u,u} X) (e : ∀ i, M.restrict (U.f i) ≅ O (U.X i))
    (a : U.I₀ → σ)
    (ha : ∀ i, coefficient (e i) (restrictSection (U.f i) (s (a i))) = 1)
    (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))
    (hg : ∀ i, coordinatesMap (U.X i) ((U.f i).appTop.hom.comp k)
      (fun j => coefficient (e i) (restrictSection (U.f i) (s j))) (a i) (ha i) = U.f i ≫ g) :
    sectionsMorphism k s hcover = g := by
  refine (sectionsMorphism_eq_framedAtlas k s hcover U e a ha).trans ?_
  apply U.hom_ext
  intro i
  exact (CoordinateAtlas.cover_morphism (atlasOfFramedSections k s U e a ha) i).trans (hg i)

end
end PiExponentSeshadri.Projective

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveSectionsPullback
section
namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] {X Y : Scheme.{0}}

lemma sectionsMorphism_frame {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (φ : Y ⟶ X) [IsOpenImmersion φ] (e : M.restrict φ ≅ O Y)
    (i : σ) (hi : coefficient e (restrictSection φ (s i)) = 1) :
    φ ≫ sectionsMorphism k s hs =
      coordinatesMap Y (φ.appTop.hom.comp k)
        (fun j => coefficient e (restrictSection φ (s j))) i hi := by
  let U := SectionOpens.isoOpen (s i)
  have hp : φ ⁻¹ᵁ U = ⊤ := by
    rw [show U = SectionOpens.isoOpen (s i) from rfl, preimage_isoOpen (s i) φ e, hi]
    exact (isUnit_iff_basicOpen_top _).mp isUnit_one
  have hr : Set.range φ ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h : y ∈ φ ⁻¹ᵁ U := by rw [hp]; trivial
    exact h
  let l := IsOpenImmersion.lift U.ι φ hr
  have hl : l ≫ U.ι = φ := IsOpenImmersion.lift_fac U.ι φ hr
  let : IsOpenImmersion l := IsOpenImmersion.of_comp l U.ι
  obtain ⟨c, hc⟩ := overlap_coefficients φ U.ι (𝟙 Y) l (by simpa using hl.symm)
    e (sectionFrame (s i))
  have hci : (c : Γ(Y, ⊤)) = 1 := by
    have h := hc (s i)
    simpa only [U, sectionFrame_normalized, map_one, hi, Scheme.Hom.id_appTop,
      CommRingCat.id_apply, mul_one] using h.symm
  have hc' (j : σ) : l.appTop (coefficient (sectionFrame (s i))
      (restrictSection U.ι (s j))) = coefficient e (restrictSection φ (s j)) := by
    simpa only [hci, Scheme.Hom.id_appTop, CommRingCat.id_apply, one_mul] using hc (s j)
  conv_lhs => rw [← hl, Category.assoc, sectionsMorphism_local, coordinatesMap_natural]
  congr 1
  · rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, hl]
  · exact funext hc'

lemma pullback_isoOpen_le {M : X.Modules} (s : O X ⟶ M) (f : Y ⟶ X) :
    f ⁻¹ᵁ SectionOpens.isoOpen s ≤ SectionOpens.isoOpen (pullbackSection f s) := by
  let U := SectionOpens.isoOpen s
  obtain ⟨e,he⟩ := exists_restricted_pullback_frame_all f U (sectionFrame s)
  have hn : coefficient e (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s)) = 1 := by
    rw [he,sectionFrame_normalized,map_one]
  have hp : (f ⁻¹ᵁ U).ι ⁻¹ᵁ SectionOpens.isoOpen (pullbackSection f s) = ⊤ := by
    rw [preimage_isoOpen (pullbackSection f s) (f ⁻¹ᵁ U).ι e, hn]
    exact (isUnit_iff_basicOpen_top _).mp isUnit_one
  intro x hx
  have h : (⟨x,hx⟩ : (f ⁻¹ᵁ U).toScheme) ∈
      (f ⁻¹ᵁ U).ι ⁻¹ᵁ SectionOpens.isoOpen (pullbackSection f s) := by rw [hp]; trivial
  exact h

lemma pullback_sections_cover {M : X.Modules} (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (f : Y ⟶ X) :
    (⨆ i, SectionOpens.isoOpen (pullbackSection f (s i))) = ⊤ := by
  apply top_le_iff.mp
  rw [← Scheme.Hom.preimage_top f, ← hs, Scheme.Hom.preimage_iSup]
  exact iSup_mono fun i => pullback_isoOpen_le (s i) f

theorem sectionsMorphism_pullback {M : X.Modules} (k : K →+* Γ(X,⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (f : Y ⟶ X) :
    f ≫ sectionsMorphism k s hs =
      sectionsMorphism (f.appTop.hom.comp k) (fun i => pullbackSection f (s i))
        (pullback_sections_cover s hs f) := by
  let t (i : σ) := pullbackSection f (s i)
  let ht := pullback_sections_cover s hs f
  have hc : (⨆ i, f ⁻¹ᵁ SectionOpens.isoOpen (s i)) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup,hs,Scheme.Hom.preimage_top]
  apply (Y.openCoverOfIsOpenCover (fun i => f ⁻¹ᵁ SectionOpens.isoOpen (s i)) hc).hom_ext
  intro i
  let U := SectionOpens.isoOpen (s i)
  obtain ⟨e,he⟩ := exists_restricted_pullback_frame_all f U (sectionFrame (s i))
  have hi : coefficient e (restrictSection (f ⁻¹ᵁ U).ι (t i)) = 1 := by
    rw [he,sectionFrame_normalized,map_one]
  change (f ⁻¹ᵁ U).ι ≫ (f ≫ sectionsMorphism k s hs) =
    (f ⁻¹ᵁ U).ι ≫ sectionsMorphism (f.appTop.hom.comp k) t ht
  erw [← Category.assoc, ← morphismRestrict_ι f U, Category.assoc,
    sectionsMorphism_local k s hs i, coordinatesMap_natural,
    sectionsMorphism_frame _ t ht (f ⁻¹ᵁ U).ι e i hi]
  congr 1
  · rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
      morphismRestrict_ι f U, Scheme.Hom.comp_appTop]
    rfl
  · exact (funext fun j => he (s j)).symm
end
end PiExponentSeshadri.Projective

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.CompactJetIdealCoherent
section
namespace OAI

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace PiExponent.CompactJetIdeal


theorem closedModule_isFinitePresentation {X : Scheme} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) :
    (PiExponentSeshadri.IdealModule.closedModule I).IsFinitePresentation := by
  let : (PiExponentSeshadri.IdealModule.unit X).IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  let : (PiExponentSeshadri.IdealModule.unit I.subscheme).IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  let : ((Scheme.Modules.pushforward I.subschemeι).obj
      (PiExponentSeshadri.IdealModule.unit I.subscheme)).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward I.subschemeι).obj
        (PiExponentSeshadri.IdealModule.unit I.subscheme))).choose.isQuasicoherent
  exact FiniteGlobalPresentation.kernel_isFinitePresentation
    (PiExponentSeshadri.IdealModule.structureMap I.subschemeι)

theorem extend_isFinitePresentation {U X : Scheme} [IsLocallyNoetherian X]
    (I : U.IdealSheafData) (j : U ⟶ X) :
    (PiExponentSeshadri.IdealModule.closedModule (extend I j)).IsFinitePresentation :=
  closedModule_isFinitePresentation (extend I j)

end PiExponent.CompactJetIdeal
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesPrincipalLift
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.BlowupLift
universe u v
variable {R : Type u} [CommRing R] (I : Ideal R)
variable {S : Type v} [CommRing S] (f : R →+* S) (r : S)
variable (hI : I.map f = Ideal.span {r}) (hr : IsLeftRegular r)

def coefficient (a : I) : S :=
  Classical.choose ((Ideal.mem_span_singleton.mp
    (show f a.val ∈ Ideal.span {r} from hI ▸ Ideal.mem_map_of_mem f a.property)))

lemma mul_coefficient (a : I) : r * coefficient I f r hI a = f a.val := by
  exact (Classical.choose_spec ((Ideal.mem_span_singleton.mp
    (show f a.val ∈ Ideal.span {r} from hI ▸ Ideal.mem_map_of_mem f a.property)))).symm

include hr in

lemma coefficients_span : Ideal.span (Set.range (coefficient I f r hI)) = ⊤ := by
  let K : Ideal S := Ideal.span (Set.range (coefficient I f r hI))
  have hmap : I.map f ≤ Submodule.map (LinearMap.mulLeft S r) K := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change f a ∈ Submodule.map (LinearMap.mulLeft S r) K
    exact ⟨coefficient I f r hI ⟨a, ha⟩,
      Ideal.subset_span (Set.mem_range_self _), mul_coefficient I f r hI ⟨a, ha⟩⟩
  have hmem : r ∈ Submodule.map (LinearMap.mulLeft S r) K := by
    apply hmap
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨s, hs, hrs⟩ := hmem
  have hs1 : s = 1 := hr (by simpa using hrs)
  refine Ideal.eq_top_of_isUnit_mem (I := K) ?_ isUnit_one
  exact hs1 ▸ hs

end PiExponentSeshadri.BlowupLift

namespace PiExponentSeshadri.ReesGrading

section
open Polynomial
universe u v
variable {R : Type u} [CommRing R] (I : Ideal R)
variable {S : Type v} [CommRing S] (f : R →+* S) (r : S)
variable (hI : I.map f = Ideal.span {r}) (hr : IsRegular r)

def principalToLocalization : reesAlgebra I →+* Localization.Away r :=
  (Polynomial.eval₂RingHom ((algebraMap S (Localization.Away r)).comp f)
    (IsLocalization.Away.invSelf r)).comp (reesAlgebra I).val.toRingHom

lemma principalToLocalization_base (s : R) :
    principalToLocalization I f r (algebraMap R (reesAlgebra I) s) =
      algebraMap S (Localization.Away r) (f s) := by
  simp [principalToLocalization]

lemma principalToLocalization_generator (a : I) :
    principalToLocalization I f r (generator I a) =
      algebraMap S (Localization.Away r) (BlowupLift.coefficient I f r hI a) := by
  change (Polynomial.eval₂RingHom ((algebraMap S (Localization.Away r)).comp f)
    (IsLocalization.Away.invSelf r)) (monomial 1 a.val) = _
  simp only [coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply, pow_one]
  rw [← BlowupLift.mul_coefficient I f r hI a, map_mul]
  calc _ = (algebraMap S (Localization.Away r) r * IsLocalization.Away.invSelf r) *
      algebraMap S (Localization.Away r) (BlowupLift.coefficient I f r hI a) := by ring
       _ = _ := by rw [IsLocalization.Away.mul_invSelf, one_mul]

include hI in
lemma principalToLocalization_range (p : reesAlgebra I) :
    ∃ s : S, algebraMap S (Localization.Away r) s = principalToLocalization I f r p := by
  have hp : p ∈ Algebra.adjoin R (Set.range (generator I)) := by
    rw [generators_adjoin]
    trivial
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨BlowupLift.coefficient I f r hI a, (principalToLocalization_generator I f r hI a).symm⟩
  | algebraMap s => exact ⟨f s, (principalToLocalization_base I f r s).symm⟩
  | add p q _ _ hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s+t, by rw [map_add, hs, ht, map_add]⟩
  | mul p q _ _ hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s*t, by rw [map_mul, hs, ht, map_mul]⟩

include hr in
lemma principalLocalization_injective : Function.Injective (algebraMap S (Localization.Away r)) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hr))

def principalMap : reesAlgebra I →+* S where
  toFun p := Classical.choose (principalToLocalization_range I f r hI p)
  map_zero' := principalLocalization_injective r hr (by
    rw [Classical.choose_spec (principalToLocalization_range I f r hI 0), map_zero, map_zero])
  map_one' := principalLocalization_injective r hr (by
    rw [Classical.choose_spec (principalToLocalization_range I f r hI 1), map_one, map_one])
  map_add' p q := principalLocalization_injective r hr (by
    rw [Classical.choose_spec (principalToLocalization_range I f r hI (p+q)), map_add,
      map_add, Classical.choose_spec (principalToLocalization_range I f r hI p),
      Classical.choose_spec (principalToLocalization_range I f r hI q)])
  map_mul' p q := principalLocalization_injective r hr (by
    rw [Classical.choose_spec (principalToLocalization_range I f r hI (p*q)), map_mul,
      map_mul, Classical.choose_spec (principalToLocalization_range I f r hI p),
      Classical.choose_spec (principalToLocalization_range I f r hI q)])

lemma principalMap_spec (p : reesAlgebra I) :
    algebraMap S (Localization.Away r) (principalMap I f r hI hr p) =
      principalToLocalization I f r p :=
  Classical.choose_spec (principalToLocalization_range I f r hI p)

lemma principalMap_base (s : R) :
    principalMap I f r hI hr (algebraMap R (reesAlgebra I) s) = f s := by
  apply principalLocalization_injective r hr
  rw [principalMap_spec, principalToLocalization_base]

lemma principalMap_generator (a : I) :
    principalMap I f r hI hr (generator I a) = BlowupLift.coefficient I f r hI a := by
  apply principalLocalization_injective r hr
  rw [principalMap_spec, principalToLocalization_generator]

lemma principalMap_irrelevant :
    (HomogeneousIdeal.irrelevant (piece I)).toIdeal.map (principalMap I f r hI hr) = ⊤ := by
  rw [eq_top_iff, ← BlowupLift.coefficients_span I f r hI hr.left]
  apply Ideal.span_le.mpr
  rintro s ⟨a, rfl⟩
  rw [← principalMap_generator I f r hI hr]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem (piece I) (by decide : 0 < (1 : ℕ))
    (generator_mem I a)

end

open CategoryTheory AlgebraicGeometry
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
variable (X : Scheme.{u}) (f : R →+* Γ(X, ⊤)) (r : Γ(X, ⊤))
variable (hI : I.map f = Ideal.span {r}) (hr : IsRegular r)

def principalScheme : X ⟶ affineBlowup I :=
  Proj.fromOfGlobalSections (piece I) (principalMap I f r hI hr)
    (principalMap_irrelevant I f r hI hr)

@[reassoc]
lemma principalScheme_projection :
    principalScheme I X f r hI hr ≫ projection I =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) := by
  let g : CommRingCat.of (piece I 0) ⟶ Γ(X, ⊤) :=
    CommRingCat.ofHom ((principalMap I f r hI hr).comp (algebraMap _ _))
  have hg : (zeroIso I).hom ≫ g = CommRingCat.ofHom f := by
    ext s
    exact principalMap_base I f r hI hr s
  have h : principalScheme I X f r hI hr ≫ Proj.toSpecZero (piece I) =
      X.toSpecΓ ≫ Spec.map g :=
    Proj.fromOfGlobalSections_toSpecZero (piece I) (principalMap I f r hI hr)
      (principalMap_irrelevant I f r hI hr)
  change principalScheme I X f r hI hr ≫
    (Proj.toSpecZero (piece I) ≫ Spec.map (zeroIso I).hom) = _
  calc
    _ = (principalScheme I X f r hI hr ≫ Proj.toSpecZero (piece I)) ≫
        Spec.map (zeroIso I).hom := (Category.assoc _ _ _).symm
    _ = (X.toSpecΓ ≫ Spec.map g) ≫ Spec.map (zeroIso I).hom :=
      congrArg (fun q : X ⟶ Spec (CommRingCat.of (piece I 0)) =>
        q ≫ Spec.map (zeroIso I).hom) h
    _ = X.toSpecΓ ≫ Spec.map ((zeroIso I).hom ≫ g) := by
      rw [Category.assoc, Spec.map_comp]
    _ = _ := congrArg (fun q : CommRingCat.of R ⟶ Γ(X, ⊤) =>
      X.toSpecΓ ≫ Spec.map q) hg

lemma principalScheme_preimage (a : I) :
    principalScheme I X f r hI hr ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) =
      X.basicOpen (BlowupLift.coefficient I f r hI a) := by
  erw [principalScheme, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _
    (show 0 < (1 : ℕ) from Nat.zero_lt_one) (generator_mem I a), principalMap_generator]

end PiExponentSeshadri.ReesGrading

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesUniversalUniqueness
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.ReesGrading
open Polynomial HomogeneousLocalization
universe u v
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)
variable {B : Type v} [CommRing B] (f : R →+* B)

lemma base_pow_mul_mk (n : ℕ) (p : reesAlgebra I)
    (hp : p ∈ piece I (n • (1 : ℕ))) :
    chartBase I a (a.val ^ n) *
        HomogeneousLocalization.Away.mk (piece I) (generator_mem I a) n p hp =
      chartBase I a (evaluation I p) := by
  apply chartMap_injective I a
  rw [map_mul, chartMap_base, chartMap_base, chartMap_mk]
  exact IsLocalization.mk'_spec' (M := Submonoid.powers a.val)
    (Localization.Away a.val) (evaluation I p) ⟨a.val ^ n, n, rfl⟩

end PiExponentSeshadri.ReesGrading

namespace PiExponentSeshadri.ProjBase
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

lemma basicOpenToSpec_eq (f : A) :
    Scheme.forgetToLocallyRingedSpace.map (Proj.basicOpenToSpec 𝒜 f) =
      ProjectiveSpectrum.Proj.toSpec 𝒜 f := by
  refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
  dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
  simp only [Category.assoc, ← Spec.map_comp]
  rfl

lemma basicOpenToSpec_mem (f : A) (x : Proj.basicOpen 𝒜 f)
    (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (.powers f)) :
    HomogeneousLocalization.mk z ∈ ((Proj.basicOpenToSpec 𝒜 f) x).asIdeal ↔
      z.num.val ∈ x.val.asHomogeneousIdeal := by
  have he := congr($(basicOpenToSpec_eq 𝒜 f).base x)
  change (Proj.basicOpenToSpec 𝒜 f) x = (ProjectiveSpectrum.Proj.toSpec 𝒜 f).base x at he
  rw [he]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 x z

lemma toSpecZero_mem (x : Proj 𝒜) (a : 𝒜 0) :
    a ∈ ((Proj.toSpecZero 𝒜) x).asIdeal ↔ a.val ∈ x.asHomogeneousIdeal := by
  simp only [Proj.toSpecZero, Scheme.Hom.comp_apply, Spec.map_apply]
  change HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers (1 : A)) a ∈
    ((Proj.basicOpenToSpec 𝒜 1) _).asIdeal ↔ _
  rw [show HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers (1 : A)) a =
    HomogeneousLocalization.mk ⟨0, a, 1, one_mem _⟩ from rfl]
  erw [basicOpenToSpec_mem]
  change a.val ∈ ((Proj.basicOpen 𝒜 (1 : A)).ι
    (((Proj 𝒜).isoOfEq (Proj.basicOpen_one 𝒜)).inv ((Proj 𝒜).topIso.inv x))).asHomogeneousIdeal ↔ _
  rw [← Scheme.Hom.comp_apply, Scheme.isoOfEq_inv_ι, ← Scheme.Hom.comp_apply]
  rw [Scheme.toIso_inv_ι]; rfl

lemma toSpecZero_preimage (a : 𝒜 0) :
    Proj.toSpecZero 𝒜 ⁻¹ᵁ PrimeSpectrum.basicOpen a = Proj.basicOpen 𝒜 a.val := by
  ext x
  change a ∉ ((Proj.toSpecZero 𝒜) x).asIdeal ↔ a.val ∉ x.asHomogeneousIdeal
  exact not_congr (toSpecZero_mem 𝒜 x a)

end PiExponentSeshadri.ProjBase

namespace PiExponentSeshadri.ReesGrading
open Polynomial CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

instance projection_separated : IsSeparated (projection I) := by
  have hP : IsSeparated (Proj.toSpecZero (piece I)) := inferInstance
  have hQ : IsSeparated (Spec.map (zeroIso I).hom) := inferInstance
  exact MorphismProperty.comp_mem (@IsSeparated) _ _ hP hQ

lemma projection_mem (x : affineBlowup I) (s : R) :
    s ∈ ((projection I) x).asIdeal ↔
      algebraMap R (reesAlgebra I) s ∈ x.asHomogeneousIdeal := by
  change zeroEquiv I s ∈ ((Proj.toSpecZero (piece I)) x).asIdeal ↔ _
  exact ProjBase.toSpecZero_mem (piece I) x (zeroEquiv I s)

lemma projection_preimage (s : R) :
    projection I ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      Proj.basicOpen (piece I) (algebraMap R (reesAlgebra I) s) := by
  ext x
  exact not_congr (projection_mem I x s)

lemma base_generator_comm (a b : I) :
    algebraMap R (reesAlgebra I) a.val * generator I b =
      algebraMap R (reesAlgebra I) b.val * generator I a := by
  apply Subtype.ext
  change C a.val * monomial 1 b.val = C b.val * monomial 1 a.val
  simp only [C_mul_monomial, mul_comm a.val b.val]

lemma projection_preimage_le_chart (a : I) :
    projection I ⁻¹ᵁ PrimeSpectrum.basicOpen a.val ≤
      Proj.basicOpen (piece I) (generator I a) := by
  rw [projection_preimage]
  intro x hx
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp ((iSup_generator_basicOpen I).ge (Set.mem_univ x))
  have h : x ∈ Proj.basicOpen (piece I)
      (algebraMap R (reesAlgebra I) a.val * generator I b) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hx, hb⟩
  rw [base_generator_comm, Proj.basicOpen_mul] at h
  exact h.2

lemma chartHom_ext {S : Type*} [CommRing S] (a : I)
    (g h : chart I a →+* S) (he : g.comp (chartBase I a) = h.comp (chartBase I a))
    (hr : IsRegular (g (chartBase I a a.val))) : g = h := by
  have hb (s : R) : g (chartBase I a s) = h (chartBase I a s) := RingHom.congr_fun he s
  ext x
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (generator_mem I a) x
  apply (hr.pow n).left
  have h₁ := congrArg g (base_pow_mul_mk I a n p hp)
  have h₂ := congrArg h (base_pow_mul_mk I a n p hp)
  simpa only [map_mul, map_pow, hb] using h₁.trans ((hb ((evaluation I) p)).trans h₂.symm)

open SpecMaps

lemma chart_scheme_ext {Y : Scheme.{u}} (a : I)
    (g h : Y ⟶ Spec (CommRingCat.of (chart I a)))
    (he : g ≫ Spec.map (CommRingCat.ofHom (chartBase I a)) =
      h ≫ Spec.map (CommRingCat.ofHom (chartBase I a)))
    (hr : IsRegular (coordinate g (chartBase I a a.val))) : g = h := by
  apply coordinate_ext
  apply CommRingCat.hom_ext
  apply chartHom_ext I a _ _ _ hr
  have hc := congrArg coordinate he
  simp only [coordinate_comp_spec] at hc
  exact congrArg CommRingCat.Hom.hom hc

lemma ext_of_unit_generator {Y : Scheme.{u}} (a : I)
    (g h : Y ⟶ affineBlowup I) (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f)
    (hu : IsUnit (coordinate f a.val)) : g = h := by
  let hOpen : IsOpenImmersion ((chartCover I).f a) := (chartCover I).map_prop a
  have ht : f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val = ⊤ := by
    rw [preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hu]
  have hrange (k : Y ⟶ affineBlowup I) (hk : k ≫ projection I = f) :
      Set.range k ⊆ Set.range ((chartCover I).f a) := by
    rintro _ ⟨y, rfl⟩
    change k y ∈ ((chartCover I).f a).opensRange
    change k y ∈ (Proj.awayι (piece I) (generator I a) (generator_mem I a)
      (show 0 < (1 : ℕ) from Nat.zero_lt_one)).opensRange
    rw [Proj.opensRange_awayι]
    apply projection_preimage_le_chart I a
    change (projection I) (k y) ∈ PrimeSpectrum.basicOpen a.val
    rw [← Scheme.Hom.comp_apply, hk]
    exact ht.ge (Set.mem_univ y)
  let g' : Y ⟶ Spec (CommRingCat.of (chart I a)) := @IsOpenImmersion.lift _ _ _ ((chartCover I).f a) g hOpen (hrange g hg)
  let h' : Y ⟶ Spec (CommRingCat.of (chart I a)) := @IsOpenImmersion.lift _ _ _ ((chartCover I).f a) h hOpen (hrange h hh)
  have hg' : g' ≫ (chartCover I).f a = g :=
    @IsOpenImmersion.lift_fac _ _ _ ((chartCover I).f a) g hOpen (hrange g hg)
  have hh' : h' ≫ (chartCover I).f a = h :=
    @IsOpenImmersion.lift_fac _ _ _ ((chartCover I).f a) h hOpen (hrange h hh)
  have eg : g' ≫ Spec.map (CommRingCat.ofHom (chartBase I a)) = f := by
    exact (congrArg (fun q : Spec (CommRingCat.of (chart I a)) ⟶ Spec (CommRingCat.of R) =>
      g' ≫ q) (chartCover_projection I a).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun q : Y ⟶ affineBlowup I => q ≫ projection I) hg').trans hg))
  have eh : h' ≫ Spec.map (CommRingCat.ofHom (chartBase I a)) = f := by
    exact (congrArg (fun q : Spec (CommRingCat.of (chart I a)) ⟶ Spec (CommRingCat.of R) =>
      h' ≫ q) (chartCover_projection I a).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun q : Y ⟶ affineBlowup I => q ≫ projection I) hh').trans hh))
  have he : coordinate g' (chartBase I a a.val) = coordinate f a.val := by
    have hc := congrArg coordinate eg
    rw [coordinate_comp_spec] at hc
    exact ConcreteCategory.congr_hom hc a.val
  have hgh := chart_scheme_ext I a g' h' (eg.trans eh.symm) (by rw [he]; exact hu.isRegular)
  rw [← hg', ← hh', hgh]


lemma ext_on_generator_open {Y : Scheme.{u}} (a : I)
    (g h : Y ⟶ affineBlowup I) (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f) :
    (f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val).ι ≫ g =
      (f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val).ι ≫ h := by
  let U : Y.Opens := f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val
  apply ext_of_unit_generator I a _ _ (U.ι ≫ f)
  · rw [Category.assoc, hg]
  · rw [Category.assoc, hh]
  · apply isUnit_coordinate_of_preimage_top
    erw [Scheme.Hom.comp_preimage]
    exact U.ι_preimage_self

lemma ext_of_unit_ideal {Y : Scheme.{u}}
    (g h : Y ⟶ affineBlowup I) (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f)
    (hI : I.map (coordinate f).hom = ⊤) : g = h := by
  refine Scheme.hom_ext_of_forall g h ?_
  intro y
  have ha : ∃ a : I, y ∈ f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val :=
    ideal_unit_generator (R := CommRingCat.of R) I f hI y
  obtain ⟨a, hay⟩ := ha
  refine ⟨f ⁻¹ᵁ PrimeSpectrum.basicOpen a.val, hay, ?_⟩
  exact ext_on_generator_open I a g h f hg hh

lemma principal_basicOpen_unit_ideal {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (r : Γ(Y, ⊤)) (hI : I.map (coordinate f).hom = Ideal.span {r}) :
    I.map (coordinate ((Y.basicOpen r).ι ≫ f)).hom = ⊤ := by
  rw [coordinate_comp]
  change I.map ((Y.basicOpen r).ι.appTop.hom.comp (coordinate f).hom) = ⊤
  rw [← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
  apply isUnit_of_basicOpen_eq_top
  rw [← Scheme.preimage_basicOpen_top]
  exact (Y.basicOpen r).ι_preimage_self

lemma principal_unique {Y : Scheme.{u}} [IsAffine Y]
    (g h : Y ⟶ affineBlowup I) (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f)
    (r : Γ(Y, ⊤)) (hI : I.map (coordinate f).hom = Ideal.span {r}) (hr : IsRegular r) :
    g = h := by
  apply SchematicExt.ext_of_ker_eq_bot_of_isSeparated (projection I) (hg.trans hh.symm)
    (Y.basicOpen r).ι (SchematicExt.basicOpen_ker_eq_bot r hr)
  exact ext_of_unit_ideal I _ _ ((Y.basicOpen r).ι ≫ f)
    (by rw [Category.assoc, hg]) (by rw [Category.assoc, hh])
    (principal_basicOpen_unit_ideal I f r hI)

end PiExponentSeshadri.ReesGrading

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.AffineBlowupUniversal
section
namespace OAI

namespace PiExponentSeshadri.IdealPullback
noncomputable section
open CategoryTheory AlgebraicGeometry
variable {R : Type} [CommRing R] (I : Ideal R)

lemma specIdeal_coordinate {Y : Scheme} [IsAffine Y]
    (f : Y ⟶ Spec (CommRingCat.of R)) :
    ((specIdeal I).comap f).ideal ⟨⊤, isAffineOpen_top Y⟩ =
      I.map (SpecMaps.coordinate f).hom := by
  rw [comap_top, specIdeal_top, Ideal.map_map]
  rfl

end
end PiExponentSeshadri.IdealPullback

namespace PiExponentSeshadri.ReesGrading
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry
open SpecMaps
variable {R : Type} [CommRing R] (I : Ideal R)

lemma invertible_unique {Y : Scheme} (g h : Y ⟶ affineBlowup I)
    (f : Y ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ projection I = f) (hh : h ≫ projection I = f)
    (hf : InvertiblePullbackIdeal (IdealPullback.specIdeal I) f) : g = h := by
  apply Scheme.hom_ext_of_forall g h
  intro y
  obtain ⟨U, hyU, r, hr, hIr⟩ :=
    InvertibleLocal.affine_local_equation (IdealPullback.specIdeal I) f hf y
  refine ⟨U.1, hyU, ?_⟩
  apply principal_unique I (U.1.ι ≫ g) (U.1.ι ≫ h) (U.1.ι ≫ f)
    (by rw [Category.assoc, hg]) (by rw [Category.assoc, hh]) r _ hr
  rwa [← Scheme.IdealSheafData.comap_comp, IdealPullback.specIdeal_coordinate] at hIr

lemma local_lift {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of R))
    (hf : InvertiblePullbackIdeal (IdealPullback.specIdeal I) f) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ ∃ h : U.toScheme ⟶ affineBlowup I,
      h ≫ projection I = U.ι ≫ f := by
  obtain ⟨U, hyU, r, hr, hIr⟩ :=
    InvertibleLocal.affine_local_equation (IdealPullback.specIdeal I) f hf y
  rw [← Scheme.IdealSheafData.comap_comp, IdealPullback.specIdeal_coordinate] at hIr
  refine ⟨U.1, hyU, principalScheme I U.1.toScheme (coordinate (U.1.ι ≫ f)).hom r hIr hr, ?_⟩
  rw [principalScheme_projection]
  exact factor (U.1.ι ≫ f)


theorem affineBlowup_universal {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of R))
    (hf : InvertiblePullbackIdeal (IdealPullback.specIdeal I) f) :
    ∃! h : Y ⟶ affineBlowup I, h ≫ projection I = f := by
  classical
  choose U hyU g hg using local_lift I f hf
  let C : Y.OpenCover := {
    I₀ := Y
    X y := (U y).toScheme
    f y := (U y).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun y => ⟨y, ?_⟩, inferInstance⟩
      simpa using hyU y }
  have hcompat (x y : C.I₀) : pullback.fst (C.f x) (C.f y) ≫ g x =
      pullback.snd (C.f x) (C.f y) ≫ g y := by
    let j := pullback.fst (C.f x) (C.f y) ≫ C.f x
    apply invertible_unique I _ _ (j ≫ f)
    · rw [Category.assoc, hg x]
      rfl
    · rw [Category.assoc, hg y]
      exact (pullback.condition_assoc f).symm
    · exact InvertibleLocal.invertible_restrict (IdealPullback.specIdeal I) f hf j
  refine ⟨C.glueMorphisms g hcompat, ?_, ?_⟩
  · apply C.hom_ext
    intro y
    rw [← Category.assoc, C.ι_glueMorphisms]
    exact hg y
  · intro h hh
    exact invertible_unique I h _ f hh (by
      apply C.hom_ext
      intro y
      rw [← Category.assoc, C.ι_glueMorphisms]
      exact hg y) hf

end
end PiExponentSeshadri.ReesGrading

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesFiniteCover
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace PiExponent.ReesFiniteCover
open PiExponentSeshadri.ReesGrading
variable {R J : Type} [CommRing R] (I : Ideal R) (a : J → I)
variable (ha : Ideal.span (Set.range fun j => (a j).val) = I)
local instance chartOpenImmersion (j : J) : IsOpenImmersion ((chartCover I).f (a j)) :=
  (chartCover I).map_prop (a j)
include ha

theorem adjoin_eq_top : Algebra.adjoin R (Set.range fun j => generator I (a j)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  apply top_unique
  intro z hz
  exact ReesPolynomialPresentation.presentation_surjective I a ha z

theorem adjoin_zero_eq_top :
    Algebra.adjoin (piece I 0) (Set.range fun j => generator I (a j)) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  have hh : z ∈ Algebra.adjoin R (Set.range fun j => generator I (a j)) := by
    rw [adjoin_eq_top I a ha]
    trivial
  induction hh using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    exact (Algebra.adjoin (piece I 0) (Set.range fun j => generator I (a j))).algebraMap_mem
      (zeroEquiv I r)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem iSup_generator_basicOpen :
    (⨆ j, Proj.basicOpen (piece I) (generator I (a j))) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (piece I) (fun j => generator I (a j))
    (fun j => ⟨1, generator_mem I (a j)⟩) (adjoin_zero_eq_top I a ha)

theorem iSup_generator_opensRange :
    (⨆ j, ((chartCover I).f (a j)).opensRange) = ⊤ := by
  have h j : ((chartCover I).f (a j)).opensRange =
      Proj.basicOpen (piece I) (generator I (a j)) :=
    Proj.opensRange_awayι (piece I) _ (generator_mem I (a j)) (by decide)
  simp_rw [h]
  exact iSup_generator_basicOpen I a ha

def cover : (affineBlowup I).AffineOpenCover where
  I₀ := J
  X j := CommRingCat.of (chart I (a j))
  f j := (chartCover I).f (a j)
  map_prop j := (chartCover I).map_prop (a j)
  idx x := (Opens.mem_iSup.mp ((iSup_generator_opensRange I a ha).ge (Set.mem_univ x))).choose
  covers x :=
    (Opens.mem_iSup.mp ((iSup_generator_opensRange I a ha).ge (Set.mem_univ x))).choose_spec

end PiExponent.ReesFiniteCover
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesExceptionalSheaf
section
namespace OAI

namespace PiExponentSeshadri.ReesGrading
noncomputable section
variable {R : Type} [CommRing R] (I : Ideal R)

theorem exceptionalLineBundle_sheaf_eq :
    (exceptionalLineBundle I).sheaf = IdealModule.closedModule (exceptionalIdeal I) := rfl

end
end PiExponentSeshadri.ReesGrading

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.GradedCech
section
namespace OAI

namespace PiExponent.GradedCech
noncomputable section
open scoped BigOperators
open GradedLocalizationExact

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem divisor_isUnit (a c : R) (hac : a ∣ c) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers c) M)) a) := by
  obtain ⟨b, rfl⟩ := hac
  have h := IsLocalizedModule.Away.isUnit_algebraMap
    (LocalizedModule.mkLinearMap (Submonoid.powers (a * b)) M) (a * b)
  rw [map_mul] at h
  exact (((Commute.all a b).map (algebraMap R
    (Module.End R (LocalizedModule (Submonoid.powers (a * b)) M)))).isUnit_mul_iff.mp h).1

theorem divisor_powers_isUnit (a c : R) (hac : a ∣ c) (s : Submonoid.powers a) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers c) M)) s) := by
  obtain ⟨n, hn⟩ := s.property
  rw [← hn, map_pow]
  exact (divisor_isUnit (M := M) a c hac).pow n

def restriction (a c : R) (hac : a ∣ c) :
    LocalizedModule (Submonoid.powers a) M →ₗ[R]
      LocalizedModule (Submonoid.powers c) M :=
  LocalizedModule.lift (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers c) M)
    (divisor_powers_isUnit a c hac)

@[simp] theorem restriction_mk_one (a c : R) (hac : a ∣ c) (m : M) :
    restriction a c hac (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
  exact LocalizedModule.lift_mk_one _ _ _ m

@[simp] theorem restriction_fraction_zero (a c : R) (hac : a ∣ c) (m : M) :
    restriction a c hac (fraction a m 0) = fraction c m 0 := by
  simpa only [fraction, powerDenominator_zero] using restriction_mk_one a c hac m

theorem power_smul_fraction (a : R) (m : M) (n : ℕ) :
    a ^ n • fraction a m n = fraction a m 0 := by
  simp only [fraction, powerDenominator_zero, LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel (powerDenominator a n) m

theorem restriction_fraction (a b : R) (m : M) (n : ℕ) :
    restriction a (a * b) (dvd_mul_right a b) (fraction a m n) =
      fraction (a * b) (b ^ n • m) n := by
  have hu := (divisor_isUnit (M := M) a (a * b) (dvd_mul_right a b)).pow n
  rw [← map_pow] at hu
  apply ((Module.End.isUnit_iff _).mp hu).injective
  change a ^ n • restriction a (a * b) (dvd_mul_right a b) (fraction a m n) =
    a ^ n • fraction (a * b) (b ^ n • m) n
  rw [← map_smul, power_smul_fraction, restriction_fraction_zero]
  change fraction (a * b) m 0 =
    a ^ n • LocalizedModule.mk (b ^ n • m) (powerDenominator (a * b) n)
  rw [LocalizedModule.smul'_mk, smul_smul, ← mul_pow]
  simpa only [fraction, LocalizedModule.smul'_mk] using
    (power_smul_fraction (a * b) m n).symm

theorem restriction_refl (a : R) : restriction (M := M) a a dvd_rfl = LinearMap.id := by
  apply IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)
    (divisor_powers_isUnit a a dvd_rfl)
  apply LinearMap.ext
  intro m
  exact restriction_mk_one a a dvd_rfl m

theorem restriction_comp (a b c : R) (hab : a ∣ b) (hbc : b ∣ c) :
    (restriction b c hbc).comp (restriction (M := M) a b hab) =
      restriction a c (hab.trans hbc) := by
  apply IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)
    (divisor_powers_isUnit a c (hab.trans hbc))
  apply LinearMap.ext
  intro m
  simp only [LinearMap.comp_apply, LocalizedModule.mkLinearMap_apply, restriction_mk_one]

theorem restriction_localizedMap {N : Type*} [AddCommGroup N] [Module R N]
    (a c : R) (hac : a ∣ c) (f : M →ₗ[R] N) :
    (localizedMap c f).comp (restriction (M := M) a c hac) =
      (restriction (M := N) a c hac).comp (localizedMap a f) := by
  apply IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)
    (divisor_powers_isUnit (M := N) a c hac)
  apply LinearMap.ext
  intro m
  simp only [LinearMap.comp_apply, LocalizedModule.mkLinearMap_apply]
  rw [show LocalizedModule.mk m (1 : Submonoid.powers a) = fraction a m 0 by
    simp only [fraction, powerDenominator_zero]]
  rw [restriction_fraction_zero, localizedMap_fraction,
    localizedMap_fraction, restriction_fraction_zero]

variable {σR σM : Type*} [SetLike σR R]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σR) (𝓜 : ℤ → σM)
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedSMul 𝒜 𝓜]

def degreeRestriction (a c : R) (ea ec : ℤ)
    (ha : a ∈ 𝒜 ea) (hc : c ∈ 𝒜 ec)
    (hfactor : ∃ b : R, b ∈ 𝒜 (ec - ea) ∧ c = a * b) (d : ℤ) :
    degreePiece 𝒜 𝓜 a ea ha d →+ degreePiece 𝒜 𝓜 c ec hc d where
  toFun z := ⟨restriction a c (by obtain ⟨b, _, hb⟩ := hfactor; exact ⟨b, hb⟩) z.val, by
    obtain ⟨n, m, hm, hz⟩ := z.property
    obtain ⟨b, hb, rfl⟩ := hfactor
    refine ⟨n, b ^ n • m, ?_, ?_⟩
    · have h := power_smul_mem 𝒜 𝓜 b (ec - ea) hb hm n
      convert h using 1
      ring_nf
    · rw [hz]
      exact restriction_fraction a b m n⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' z z' := Subtype.ext (map_add _ _ _)

@[simp] theorem degreeRestriction_coe (a c : R) (ea ec : ℤ)
    (ha : a ∈ 𝒜 ea) (hc : c ∈ 𝒜 ec)
    (hfactor : ∃ b : R, b ∈ 𝒜 (ec - ea) ∧ c = a * b) (d : ℤ)
    (z : degreePiece 𝒜 𝓜 a ea ha d) :
    (degreeRestriction 𝒜 𝓜 a c ea ec ha hc hfactor d z).val =
      restriction a c (by obtain ⟨b, _, hb⟩ := hfactor; exact ⟨b, hb⟩) z.val := rfl

section Cover
variable {J : Type*} [DecidableEq J] (x : J → R) (hx : ∀ j, x j ∈ 𝒜 1)

def coverProduct (s : Finset J) : R := ∏ j ∈ s, x j

include hx in
theorem coverProduct_mem (s : Finset J) : coverProduct x s ∈ 𝒜 (s.card : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simpa [coverProduct] using (SetLike.one_mem_graded 𝒜)
  | @insert j s hj hs =>
      have h := SetLike.GradedMul.mul_mem (hx j) hs
      simpa [coverProduct, Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
        Nat.cast_add, add_comm] using h

include hx in

theorem coverProduct_factor {s t : Finset J} (hst : s ⊆ t) :
    ∃ b : R, b ∈ 𝒜 ((t.card : ℤ) - (s.card : ℤ)) ∧
      coverProduct x t = coverProduct x s * b := by
  refine ⟨coverProduct x (t \ s), ?_, ?_⟩
  · have h := coverProduct_mem 𝒜 x hx (t \ s)
    rwa [Finset.card_sdiff_of_subset hst, Nat.cast_sub (Finset.card_le_card hst)] at h
  · exact (Finset.prod_sdiff hst).symm.trans (mul_comm _ _)

include hx in
theorem coverProduct_dvd {s t : Finset J} (hst : s ⊆ t) :
    coverProduct x s ∣ coverProduct x t := by
  obtain ⟨b, _, hb⟩ := coverProduct_factor 𝒜 x hx hst
  exact ⟨b, hb⟩

abbrev IntersectionPiece (s : Finset J) (d : ℤ) :=
  degreePiece 𝒜 𝓜 (coverProduct x s) (s.card : ℤ) (coverProduct_mem 𝒜 x hx s) d

def setRestriction {s t : Finset J} (hst : s ⊆ t) (d : ℤ) :
    IntersectionPiece 𝒜 𝓜 x hx s d →+ IntersectionPiece 𝒜 𝓜 x hx t d :=
  degreeRestriction 𝒜 𝓜 _ _ _ _ (coverProduct_mem 𝒜 x hx s)
    (coverProduct_mem 𝒜 x hx t) (coverProduct_factor 𝒜 x hx hst) d

@[simp] theorem setRestriction_coe {s t : Finset J} (hst : s ⊆ t) (d : ℤ)
    (z : IntersectionPiece 𝒜 𝓜 x hx s d) :
    (setRestriction 𝒜 𝓜 x hx hst d z).val =
      restriction (coverProduct x s) (coverProduct x t) (coverProduct_dvd 𝒜 x hx hst) z.val := rfl

@[simp] theorem setRestriction_refl (s : Finset J) (d : ℤ)
    (z : IntersectionPiece 𝒜 𝓜 x hx s d) : setRestriction 𝒜 𝓜 x hx (s := s) le_rfl d z = z := by
  apply Subtype.ext
  rw [setRestriction_coe, restriction_refl]
  rfl

theorem setRestriction_comp {s t u : Finset J} (hst : s ⊆ t) (htu : t ⊆ u)
    (d : ℤ) (z : IntersectionPiece 𝒜 𝓜 x hx s d) :
    setRestriction 𝒜 𝓜 x hx htu d (setRestriction 𝒜 𝓜 x hx hst d z) =
      setRestriction 𝒜 𝓜 x hx (hst.trans htu) d z := by
  apply Subtype.ext
  simp only [setRestriction_coe]
  exact DFunLike.congr_fun (restriction_comp (coverProduct x s) (coverProduct x t)
    (coverProduct x u) (coverProduct_dvd 𝒜 x hx hst) (coverProduct_dvd 𝒜 x hx htu)) z.val

def tupleSet {n : ℕ} (t : Fin n → J) : Finset J := Finset.univ.image t

theorem tupleSet_comp_subset {m n : ℕ} (t : Fin n → J) (f : Fin m → Fin n) :
    tupleSet (t ∘ f) ⊆ tupleSet t := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image.mpr ⟨f i, Finset.mem_univ _, rfl⟩

abbrev Cochain (d : ℤ) (q : ℕ) :=
  ∀ t : Fin (q + 1) → J, IntersectionPiece 𝒜 𝓜 x hx (tupleSet t) d

def differential (d : ℤ) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    Cochain 𝒜 𝓜 x hx d (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    setRestriction 𝒜 𝓜 x hx (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove))

@[simp] theorem differential_zero (d : ℤ) {q : ℕ} :
    differential 𝒜 𝓜 x hx d (0 : Cochain 𝒜 𝓜 x hx d q) = 0 := by
  funext t
  simp only [differential, Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]

theorem differential_sub (d : ℤ) {q : ℕ} (c b : Cochain 𝒜 𝓜 x hx d q) :
    differential 𝒜 𝓜 x hx d (c - b) = differential 𝒜 𝓜 x hx d c - differential 𝒜 𝓜 x hx d b := by
  funext t
  simp only [differential, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]

theorem tupleSet_subset {L : Type*} (s : Finset J) (f : L → J)
    (hf : ∀ l, f l ∈ s) {n : ℕ} (t : Fin n → L) : tupleSet (f ∘ t) ⊆ s := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact hf (t i)

def evaluate (d : ℤ) {L : Type*} (s : Finset J) (f : L → J)
    (hf : ∀ l, f l ∈ s) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    ProjectiveMonomialCechHigher.Cochain L (IntersectionPiece 𝒜 𝓜 x hx s d) q :=
  fun t => setRestriction 𝒜 𝓜 x hx (tupleSet_subset s f hf t) d (c (f ∘ t))

theorem evaluate_differential (d : ℤ) {L : Type*} (s : Finset J) (f : L → J)
    (hf : ∀ l, f l ∈ s) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    evaluate 𝒜 𝓜 x hx d s f hf (differential 𝒜 𝓜 x hx d c) =
      ProjectiveMonomialCechHigher.differential (evaluate 𝒜 𝓜 x hx d s f hf c) := by
  funext t
  simp only [evaluate, differential, ProjectiveMonomialCechHigher.differential,
    map_sum, map_zsmul, setRestriction_comp]
  rfl

theorem differential_squared (d : ℤ) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    differential 𝒜 𝓜 x hx d (differential 𝒜 𝓜 x hx d c) = 0 := by
  funext t
  have ht : ∀ i, t i ∈ tupleSet t := fun i =>
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have h := congrFun (ProjectiveMonomialCechHigher.differential_squared
    (evaluate 𝒜 𝓜 x hx d (tupleSet t) t ht c)) id
  rw [← evaluate_differential, ← evaluate_differential] at h
  change setRestriction 𝒜 𝓜 x hx le_rfl d
    (differential 𝒜 𝓜 x hx d (differential 𝒜 𝓜 x hx d c) t) = 0 at h
  simpa only [setRestriction_refl, Pi.zero_apply] using h

def differentialHom (d : ℤ) (q : ℕ) :
    Cochain 𝒜 𝓜 x hx d q →+ Cochain 𝒜 𝓜 x hx d (q + 1) where
  toFun := differential 𝒜 𝓜 x hx d
  map_zero' := differential_zero 𝒜 𝓜 x hx d
  map_add' c b := by
    funext t
    simp only [differential, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

def augmentation (d : ℤ) : 𝓜 d →+ Cochain 𝒜 𝓜 x hx d 0 where
  toFun m t := ⟨fraction (coverProduct x (tupleSet t)) (m : M) 0,
    0, m, by simpa only [Nat.cast_zero, zero_mul, add_zero] using m.property, rfl⟩
  map_zero' := by
    funext t
    exact Subtype.ext (fraction_zero _ _)
  map_add' m n := by
    funext t
    apply Subtype.ext
    simpa only [fraction, powerDenominator_zero, Pi.add_apply, AddMemClass.coe_add,
      LocalizedModule.mkLinearMap_apply] using
      (LocalizedModule.mkLinearMap (Submonoid.powers (coverProduct x (tupleSet t))) M).map_add
        (m : M) (n : M)

@[simp] theorem augmentation_coe (d : ℤ) (m : 𝓜 d) (t : Fin 1 → J) :
    (augmentation 𝒜 𝓜 x hx d m t).val = fraction (coverProduct x (tupleSet t)) (m : M) 0 := rfl

theorem differential_augmentation (d : ℤ) (m : 𝓜 d) :
    differential 𝒜 𝓜 x hx d (augmentation 𝒜 𝓜 x hx d m) = 0 := by
  funext t
  apply Subtype.ext
  simp [differential, Fin.sum_univ_succ, setRestriction_coe,
    augmentation_coe, restriction_fraction_zero]
  change restriction _ _ _ (fraction _ (m : M) 0) + -fraction _ (m : M) 0 = 0
  rw [restriction_fraction_zero, add_neg_cancel]

section Maps
variable {N σN : Type*} [AddCommGroup N] [Module R N]
  [SetLike σN N] [AddSubgroupClass σN N]
  (𝓝 : ℤ → σN) [SetLike.GradedSMul 𝒜 𝓝]
  (f : M →ₗ[R] N) (hf : ∀ i m, m ∈ 𝓜 i → f m ∈ 𝓝 i)

theorem pieceMap_setRestriction {s t : Finset J} (hst : s ⊆ t) (d : ℤ)
    (z : IntersectionPiece 𝒜 𝓜 x hx s d) :
    pieceMap 𝒜 𝓜 (coverProduct x t) _ (coverProduct_mem 𝒜 x hx t) 𝓝 d f hf
        (setRestriction 𝒜 𝓜 x hx hst d z) =
      setRestriction 𝒜 𝓝 x hx hst d
        (pieceMap 𝒜 𝓜 (coverProduct x s) _ (coverProduct_mem 𝒜 x hx s) 𝓝 d f hf z) := by
  apply Subtype.ext
  simp only [pieceMap_coe, setRestriction_coe]
  exact DFunLike.congr_fun (restriction_localizedMap (coverProduct x s) (coverProduct x t)
    (coverProduct_dvd 𝒜 x hx hst) f) z.val

def cochainMap (d : ℤ) (q : ℕ) : Cochain 𝒜 𝓜 x hx d q →+ Cochain 𝒜 𝓝 x hx d q where
  toFun c t := pieceMap 𝒜 𝓜 (coverProduct x (tupleSet t)) _
    (coverProduct_mem 𝒜 x hx (tupleSet t)) 𝓝 d f hf (c t)
  map_zero' := by funext t; exact map_zero _
  map_add' c b := by funext t; exact map_add _ _ _

theorem cochainMap_differential (d : ℤ) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    cochainMap 𝒜 𝓜 x hx 𝓝 f hf d (q + 1) (differential 𝒜 𝓜 x hx d c) =
      differential 𝒜 𝓝 x hx d (cochainMap 𝒜 𝓜 x hx 𝓝 f hf d q c) := by
  funext t
  simp only [cochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, differential,
    map_sum, map_zsmul, pieceMap_setRestriction]

theorem cochainMap_injective (d : ℤ) (q : ℕ) (hinj : Function.Injective f) :
    Function.Injective (cochainMap 𝒜 𝓜 x hx 𝓝 f hf d q) := by
  intro c b h
  funext t
  apply Subtype.ext
  have ht := congrArg Subtype.val (congrFun h t)
  exact (IsLocalizedModule.map_injective (Submonoid.powers (coverProduct x (tupleSet t)))
    (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N) f hinj) ht

def globalPieceMap (d : ℤ) : 𝓜 d →+ 𝓝 d where
  toFun m := ⟨f m, hf d m m.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem augmentation_natural (d : ℤ) (m : 𝓜 d) :
    cochainMap 𝒜 𝓜 x hx 𝓝 f hf d 0 (augmentation 𝒜 𝓜 x hx d m) =
      augmentation 𝒜 𝓝 x hx d (globalPieceMap 𝓜 𝓝 f hf d m) := by
  funext t
  apply Subtype.ext
  change localizedMap (coverProduct x (tupleSet t)) f
      (fraction (coverProduct x (tupleSet t)) (m : M) 0) =
    fraction (coverProduct x (tupleSet t)) (f m) 0
  exact localizedMap_fraction _ f m 0

end Maps

section Exactness
variable {N P σN σP : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
  [SetLike σN N] [AddSubgroupClass σN N]
  [SetLike σP P] [AddSubgroupClass σP P]
  (𝓝 : ℤ → σN) (𝓟 : ℤ → σP)
  [SetLike.GradedSMul 𝒜 𝓝] [SetLike.GradedSMul 𝒜 𝓟]
  [DirectSum.Decomposition 𝓜] [DirectSum.Decomposition 𝓝] [DirectSum.Decomposition 𝓟]

theorem cochainMap_surjective (d : ℤ) (q : ℕ) (f : M →ₗ[R] N)
    (hf : ∀ i z, f (DirectSum.decompose 𝓜 z i : M) =
      (DirectSum.decompose 𝓝 (f z) i : N)) (hsurj : Function.Surjective f) :
    Function.Surjective (cochainMap 𝒜 𝓜 x hx 𝓝 f
      (preserves_of_compatible 𝓜 𝓝 f hf) d q) := by
  intro c
  have ht (t : Fin (q + 1) → J) := pieceMap_surjective 𝒜 𝓜
    (coverProduct x (tupleSet t)) _ (coverProduct_mem 𝒜 x hx (tupleSet t))
    𝓝 d f hf hsurj (c t)
  choose b hb using ht
  exact ⟨b, funext hb⟩

theorem cochainMap_exact (d : ℤ) (q : ℕ) (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : ∀ i z, f (DirectSum.decompose 𝓜 z i : M) =
      (DirectSum.decompose 𝓝 (f z) i : N))
    (hg : ∀ i z, g (DirectSum.decompose 𝓝 z i : N) =
      (DirectSum.decompose 𝓟 (g z) i : P)) (hex : Function.Exact f g) :
    Function.Exact
      (cochainMap 𝒜 𝓜 x hx 𝓝 f (preserves_of_compatible 𝓜 𝓝 f hf) d q)
      (cochainMap 𝒜 𝓝 x hx 𝓟 g (preserves_of_compatible 𝓝 𝓟 g hg) d q) := by
  intro c
  have hlocal (t : Fin (q + 1) → J) := pieceMap_exact 𝒜 𝓜
    (coverProduct x (tupleSet t)) _ (coverProduct_mem 𝒜 x hx (tupleSet t))
    𝓝 𝓟 d f g hf hg hex
  constructor
  · intro hc
    have ht (t : Fin (q + 1) → J) := (hlocal t (c t)).mp (congrFun hc t)
    choose b hb using ht
    exact ⟨b, funext hb⟩
  · rintro ⟨b, rfl⟩
    funext t
    exact (hlocal t).apply_apply_eq_zero (b t)

end Exactness

end Cover

end
end PiExponent.GradedCech

end OAI
end
