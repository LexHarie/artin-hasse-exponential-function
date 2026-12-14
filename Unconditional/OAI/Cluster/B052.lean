-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B051
import OAI.Cluster.B050
import OAI.Cluster.B033
import OAI.Cluster.B011
import OAI.Cluster.B039
import OAI.Cluster.B038

-- Begin OAI.NumberTheory.PiExponent.Ampleness.BlowupProperIntegral
section
namespace OAI


noncomputable section

namespace PiExponentSeshadri
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

instance AffineBlowup.projection_proper {X : Scheme.{0}} [IsAffine X]
    [IsLocallyNoetherian X] (I : X.IdealSheafData) : IsProper (AffineBlowup.projection I) := by
  let : IsNoetherianRing Γ(X,⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top X⟩
  unfold AffineBlowup.projection
  infer_instance

instance BlowupGluing.projection_proper {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : IsProper (BlowupGluing.projection I) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (BlowupGluing.baseCover I)
  intro U
  let he := (BlowupGluing.local_pullback I U).flip.isoPullback
  have hh : he.hom ≫ pullback.snd (BlowupGluing.projection I) U.toOpens.ι =
      BlowupGluing.localProjection I U := by
    exact (BlowupGluing.local_pullback I U).flip.isoPullback_hom_snd
  have h : IsProper (BlowupGluing.localProjection I U) := by infer_instance
  rw [← hh] at h
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsProper) he.hom _).mp h

end PiExponentSeshadri



namespace PiExponentSeshadri.ProjectiveGeometry
open AlgebraicGeometry
universe u v
variable {A : Type u} {σ : Type v} [CommRing A]
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

instance homogeneous_isReduced (S : Submonoid A) [_root_.IsReduced A] :
    _root_.IsReduced (HomogeneousLocalization 𝒜 S) :=
  isReduced_of_injective (algebraMap (HomogeneousLocalization 𝒜 S) (Localization S))
    (HomogeneousLocalization.val_injective S)

instance proj_isReduced [_root_.IsReduced A] : IsReduced (Proj 𝒜) := by
  have (x : Proj 𝒜) : _root_.IsReduced ((Proj 𝒜).presheaf.stalk x) :=
    isReduced_of_injective (Proj.stalkIso' 𝒜 x) (Proj.stalkIso' 𝒜 x).injective
  exact isReduced_of_isReduced_stalk _

def genericPoint [IsDomain A] [Nonempty (Proj 𝒜)] : ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le h := by
    obtain ⟨x⟩ := ‹Nonempty (Proj 𝒜)›
    exact x.not_irrelevant_le (h.trans bot_le)

lemma genericPoint_dense [IsDomain A] [Nonempty (Proj 𝒜)] :
    closure ({genericPoint 𝒜} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ _).mp
    (show (genericPoint 𝒜).asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)

instance proj_irreducible [IsDomain A] [Nonempty (Proj 𝒜)] :
    IrreducibleSpace (Proj 𝒜) := by
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (ProjectiveSpectrum 𝒜))
  rw [← genericPoint_dense 𝒜]
  exact (isIrreducible_singleton).closure

instance proj_isIntegral [IsDomain A] [Nonempty (Proj 𝒜)] : IsIntegral (Proj 𝒜) :=
  (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩

end PiExponentSeshadri.ProjectiveGeometry

namespace PiExponentSeshadri.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
variable {X B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}

abbrev centreComplement (I : X.IdealSheafData) : X.Opens := I.support.compl

lemma ideal_comap_complement (I : X.IdealSheafData) :
    I.comap (centreComplement I).ι = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  change (x.val ∈ I.support ↔ False)
  exact iff_false_intro x.property

lemma complement_nonempty (hI : I.support ≠ ⊤) : Nonempty (centreComplement I).toScheme := by
  by_contra h
  apply hI
  ext x
  change x ∈ I.support ↔ True
  rw [iff_true]
  by_contra hx
  exact h ⟨⟨x, hx⟩⟩

def IsBlowup.complementLift (hπ : IsBlowup I π) : (centreComplement I).toScheme ⟶ B := by
  let := hπ.isIso_over_complement
  exact inv (pullback.fst (centreComplement I).ι π) ≫
    pullback.snd (centreComplement I).ι π

@[reassoc (attr := simp)]
lemma IsBlowup.complementLift_comp (hπ : IsBlowup I π) :
    hπ.complementLift ≫ π = (centreComplement I).ι := by
  let := hπ.isIso_over_complement
  dsimp only [IsBlowup.complementLift]
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, IsIso.inv_hom_id,
    Category.id_comp]

instance (hπ : IsBlowup I π) : IsOpenImmersion hπ.complementLift := by
  let := hπ.isIso_over_complement
  dsimp only [IsBlowup.complementLift]
  infer_instance

lemma IsBlowup.complementLift_range (hπ : IsBlowup I π) :
    Set.range hπ.complementLift = π ⁻¹' (centreComplement I : Set X) := by
  let := hπ.isIso_over_complement
  change Set.range ((pullback.snd (centreComplement I).ι π) ∘
    (inv (pullback.fst (centreComplement I).ι π))) = _
  rw [Set.range_comp]
  rw [(inv (pullback.fst (centreComplement I).ι π)).surjective.range_eq,
    Set.image_univ, Scheme.Pullback.range_snd]
  simp

lemma IsBlowup.nonempty_of_support_ne_top (hπ : IsBlowup I π) (hI : I.support ≠ ⊤) :
    Nonempty B :=
  (complement_nonempty hI).map hπ.complementLift

end PiExponentSeshadri.Geometry

namespace PiExponentSeshadri.ReesGrading
open AlgebraicGeometry Polynomial
variable {R : Type} [CommRing R] (I : Ideal R)

instance polynomial_isReduced [_root_.IsReduced R] : _root_.IsReduced R[X] where
  eq_zero p hp := by
    ext n
    exact (Polynomial.isNilpotent_iff.mp hp n).eq_zero

instance affineBlowup_isReduced [_root_.IsReduced R] : IsReduced (affineBlowup I) := by
  let : _root_.IsReduced (reesAlgebra I) :=
    isReduced_of_injective (reesAlgebra I).val Subtype.val_injective
  exact ProjectiveGeometry.proj_isReduced (piece I)

instance affineBlowup_isIntegral [IsDomain R] [Nonempty (affineBlowup I)] :
    IsIntegral (affineBlowup I) := by
  let : IsDomain (reesAlgebra I) :=
    Function.Injective.isDomain (reesAlgebra I).val Subtype.val_injective
  let : Nonempty (Proj (piece I)) := ‹Nonempty (affineBlowup I)›
  exact ProjectiveGeometry.proj_isIntegral (piece I)

end PiExponentSeshadri.ReesGrading

namespace PiExponentSeshadri.AffineBlowup
open AlgebraicGeometry
variable {X : Scheme.{0}} [IsAffine X] (I : X.IdealSheafData)

instance scheme_isReduced [IsReduced X] : IsReduced (scheme I) := by
  dsimp only [scheme]
  infer_instance

instance scheme_isIntegral [IsIntegral X] [Nonempty (scheme I)] : IsIntegral (scheme I) := by
  dsimp only [scheme]
  infer_instance

end PiExponentSeshadri.AffineBlowup

namespace PiExponentSeshadri.BlowupGluing
open AlgebraicGeometry
variable {X : Scheme.{0}} (I : X.IdealSheafData)

instance scheme_isReduced [IsReduced X] : IsReduced (scheme I) := by
  let : ∀ U : (cover I).I₀, IsReduced ((cover I).X U) := fun U => by
    change IsReduced (localScheme I U)
    infer_instance
  exact IsReduced.of_openCover _ (cover I)

end PiExponentSeshadri.BlowupGluing

namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry TopologicalSpace
variable {X Y : Scheme.{0}} [IrreducibleSpace X] (I : X.IdealSheafData)

lemma support_comap_ne_top_of_open (hI : I.support ≠ ⊤) (j : Y ⟶ X)
    [IsOpenImmersion j] [Nonempty Y] : (I.comap j).support ≠ ⊤ := by
  have hc : (centreComplement I : Set X).Nonempty := by
    obtain ⟨x⟩ := complement_nonempty hI
    exact ⟨x.val, x.property⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := nonempty_preirreducible_inter
    j.isOpenEmbedding.isOpen_range (centreComplement I).isOpen (Set.range_nonempty j) hc
  intro he
  have hyn : y ∈ (I.comap j).support := by rw [he]; trivial
  rw [Scheme.IdealSheafData.support_comap] at hyn
  exact hy hyn

end PiExponentSeshadri.Geometry

namespace PiExponentSeshadri.BlowupGluing
open AlgebraicGeometry CategoryTheory TopologicalSpace PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} [IsIntegral X] (I : X.IdealSheafData)

lemma localScheme_isIntegral (hI : I.support ≠ ⊤) (U : X.AffineZariskiSite)
    [Nonempty U.toOpens.toScheme] : IsIntegral (localScheme I U) := by
  let : IsIntegral U.toOpens.toScheme := isIntegral_of_isOpenImmersion U.toOpens.ι
  let : Nonempty (localScheme I U) := (local_isBlowup I U).nonempty_of_support_ne_top
    (support_comap_ne_top_of_open I hI U.toOpens.ι)
  infer_instance

omit [IsIntegral X] in
lemma cover_range (U : X.AffineZariskiSite) :
    Set.range ((cover I).f U) = projection I ⁻¹' (U.toOpens : Set X) := by
  have h := ((gluing I).preimage_toBase_eq_range_ι U).symm
  change Set.range ((cover I).f U) = projection I ⁻¹' Set.range U.toOpens.ι at h
  simpa only [Scheme.Opens.range_ι] using h

lemma complement_dense (hI : I.support ≠ ⊤) :
    Dense (projection I ⁻¹' (centreComplement I : Set X)) := by
  rw [dense_iff_inter_open]
  intro V hV ⟨y, hyV⟩
  obtain ⟨U, z, rfl⟩ := (cover I).exists_eq y
  let : Nonempty U.toOpens.toScheme := ⟨localProjection I U z⟩
  let : IsIntegral ((cover I).X U) := localScheme_isIntegral I hI U
  have hc : (centreComplement I : Set X).Nonempty := by
    obtain ⟨x⟩ := complement_nonempty hI
    exact ⟨x.val, x.property⟩
  have hU : (U.toOpens : Set X).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty U.toOpens.toScheme›
    exact ⟨x.val, x.property⟩
  obtain ⟨x, hxU, hxc⟩ := nonempty_preirreducible_inter
    U.toOpens.isOpen (centreComplement I).isOpen hU hc
  let b : scheme I := (isBlowup I).complementLift ⟨x, hxc⟩
  have hpb : projection I b = x :=
    congrArg (fun f : (centreComplement I).toScheme ⟶ X => f ⟨x, hxc⟩)
      (isBlowup I).complementLift_comp
  have hbr : b ∈ Set.range ((cover I).f U) := by
    erw [cover_range I U]
    change projection I b ∈ U.toOpens
    rwa [hpb]
  obtain ⟨w, hw⟩ := hbr
  have hwc : (cover I).f U w ∈ projection I ⁻¹' (centreComplement I : Set X) := by
    change projection I ((cover I).f U w) ∈ centreComplement I
    rwa [hw, hpb]
  obtain ⟨q, hqV, hqc⟩ := nonempty_preirreducible_inter
    (hV.preimage ((cover I).f U).continuous)
    (((centreComplement I).isOpen.preimage (projection I).continuous).preimage
      ((cover I).f U).continuous) ⟨z, hyV⟩ ⟨w, hwc⟩
  exact ⟨(cover I).f U q, hqV, hqc⟩

lemma scheme_isIntegral (hI : I.support ≠ ⊤) : IsIntegral (scheme I) := by
  let : Nonempty (centreComplement I).toScheme := complement_nonempty hI
  let : IsIntegral (centreComplement I).toScheme :=
    isIntegral_of_isOpenImmersion (centreComplement I).ι
  have hi : IsIrreducible (Set.range (isBlowup I).complementLift) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (X := (centreComplement I).toScheme)).image
        (isBlowup I).complementLift (isBlowup I).complementLift.continuous.continuousOn
  have hd : Dense (Set.range (isBlowup I).complementLift) := by
    rw [Geometry.IsBlowup.complementLift_range]
    exact complement_dense I hI
  let : IrreducibleSpace (scheme I) := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set (scheme I))
    rw [← hd.closure_eq]
    exact hi.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end PiExponentSeshadri.BlowupGluing

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ExceptionalAffineChart
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.ExceptionalAffineChart
open PiExponentSeshadri.IdealPullback
variable {R A : Type} [CommRing R] [CommRing A] {Y : Scheme}
variable (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R))
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (φ : R →+* A) (hf : j ≫ f = Spec.map (CommRingCat.ofHom φ))

def chartOpen : Y.affineOpens :=
  ⟨j.opensRange, isAffineOpen_opensRange _⟩

def affineGammaEquiv {Y : Scheme} {A : CommRingCat} (g : Y ≅ Spec A) :
    Γ(Y,⊤) ≃+* A :=
  (Scheme.Γ.mapIso g.symm.op ≪≫ Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv

def chartFunctionsEquiv : Γ((chartOpen j).1.toScheme, ⊤) ≃+* A :=
  affineGammaEquiv (j.isoOpensRange.symm)

def chartPowerIdeal (n : ℕ) : Ideal Γ((chartOpen j).1.toScheme, ⊤) :=
  powerChartIdeal (f) (specIdeal I) n (chartOpen j)
    ⟨⊤, isAffineOpen_top _⟩ (by simp)

theorem chartPowerIdeal_eq (n : ℕ) :
    chartPowerIdeal I f j n =
      ((((specIdeal I).comap f)^n).comap (chartOpen j).1.ι).ideal
        ⟨⊤, isAffineOpen_top _⟩ := by
  change powerChartIdeal f (specIdeal I) n (chartOpen j)
    ⟨⊤, isAffineOpen_top _⟩ _ = _
  simp only [powerChartIdeal]
  have hlocal := PiExponentSeshadri.IdealPullback.comap_ideal ((specIdeal I)^n)
    f (chartOpen j) ⟨⊤, isAffineOpen_top _⟩ (by simp)
  have hpow := congrArg (fun K : Y.IdealSheafData => K.ideal (chartOpen j))
    (PiExponentSeshadri.IdealPullback.comap_pow (specIdeal I) f n)
  exact (congrArg (Ideal.map (chartOpen j).1.topIso.inv.hom)
    (hlocal.symm.trans hpow)).trans
      (PiExponentSeshadri.IdealPullback.comap_ι_top
        (((specIdeal I).comap f)^n) (chartOpen j)).symm

include hf in

theorem map_chartPowerIdeal (n : ℕ) :
    (chartPowerIdeal I f j n).map (chartFunctionsEquiv j).toRingHom =
      (I^n).map (φ) := by
  let : IsAffine j.opensRange.toScheme := isAffineOpen_opensRange j
  have hlocal : ((((specIdeal I).comap f)^n).comap j).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
      ((I^n).map (φ)).map
        (Scheme.ΓSpecIso (CommRingCat.of (A))).inv.hom := by
    rw [← PiExponentSeshadri.IdealPullback.comap_pow,
      ← PiExponentSeshadri.IdealPullback.specIdeal_pow,
      ← Scheme.IdealSheafData.comap_comp, hf,
      specIdeal_comap, specIdeal_top]
  have hmap : (chartPowerIdeal I f j n).map
      (j.isoOpensRange.hom.appTop.hom) =
      ((((specIdeal I).comap f)^n).comap j).ideal
        ⟨⊤, isAffineOpen_top _⟩ := by
    erw [chartPowerIdeal_eq, ← PiExponentSeshadri.IdealPullback.comap_top,
      ← Scheme.IdealSheafData.comap_comp]
    change (((specIdeal I).comap f ^ n).comap (j.isoOpensRange.hom ≫ j.opensRange.ι)).ideal _ = _
    rw [j.isoOpensRange_hom_ι]
  change (chartPowerIdeal I f j n).map
    ((Scheme.ΓSpecIso (CommRingCat.of (A))).hom.hom.comp
      (j.isoOpensRange.hom.appTop.hom)) = _
  erw [← Ideal.map_map, hmap, hlocal, Ideal.map_map]
  have hi : (Scheme.ΓSpecIso (CommRingCat.of (A))).hom.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (A))).inv.hom = RingHom.id _ := by
    apply RingHom.ext
    intro r
    exact (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id_apply r
  rw [hi, Ideal.map_id]

def idealMapAddEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (J : Ideal A) : J ≃+ J.map e.toRingHom :=
  AddEquiv.ofBijective
    (show J →+ J.map e.toRingHom from
      { toFun := fun x => ⟨e x, Ideal.mem_map_of_mem _ x.property⟩
        map_zero' := by ext; exact e.map_zero
        map_add' := by intro x y; ext; exact e.map_add x y })
    ⟨by intro x y h; exact Subtype.ext (e.injective (congrArg Subtype.val h)), by
      intro y
      obtain ⟨x, hx, he⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

def sectionsEquiv (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
    (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
    (e : L.sheaf.restrict (chartOpen j).1.ι ≅ O (chartOpen j).1.toScheme) (n : ℕ) :
    ((L.pow n).sheaf.restrict (chartOpen j).1.ι).val.obj (.op ⊤) ≃+ ↥((I^n).map φ) :=
  (idealPowerSectionsEquiv f (specIdeal I) L ι hL n (chartOpen j)
    ⟨⊤, isAffineOpen_top _⟩ (by simp) e).toAddEquiv |>.trans
      ((idealMapAddEquiv (chartFunctionsEquiv j) (chartPowerIdeal I f j n)).trans
        ((LinearEquiv.ofEq _ _ (map_chartPowerIdeal I f j φ hf n)).toAddEquiv))

theorem sectionsEquiv_apply (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
    (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
    (e : L.sheaf.restrict (chartOpen j).1.ι ≅ O (chartOpen j).1.toScheme) (n : ℕ)
    (s : ((L.pow n).sheaf.restrict (chartOpen j).1.ι).val.obj (.op ⊤)) :
    (sectionsEquiv I f j φ hf L ι hL e n s).val =
      chartFunctionsEquiv j
        ((PiExponentSeshadri.InvertibleLocal.restrictedInclusion (L.pow n)
          (idealPowerInclusion L ι n) (chartOpen j).1.ι).val.app (.op ⊤) s) := rfl

def idealChartFrame (L : Y.IdealSheafData)
    (r : Γ(Spec (CommRingCat.of A), ⊤))
    (hprincipal : (L.comap j).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r})
    (hregular : IsLeftRegular r) :
    (PiExponentSeshadri.IdealModule.closedModule L).restrict (chartOpen j).1.ι ≅
      O (chartOpen j).1.toScheme :=
  PiExponentSeshadri.IdealModule.frameOnRange _ j
    (PiExponentSeshadri.IdealModule.frame_restriction L j r hprincipal hregular).some

end PiExponent.ExceptionalAffineChart
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ExceptionalAffineChartRestriction
section
namespace OAI

namespace PiExponent.ExceptionalAffineChart
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.RestrictionCohomology
open PiExponentSeshadri.IdealPullback


private abbrev schemeFreeOpen (Y : Scheme) (U : Y.Opens) : Y.Modules :=
  freeOpen Y.ringCatSheaf U

section Functions
variable {A B : Type} [CommRing A] [CommRing B] {Y : Scheme}
variable (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (j' : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j']
  (θ : A →+* B) (h : Spec.map (CommRingCat.ofHom θ) ≫ j = j')

include h in
lemma opensRange_le : j'.opensRange ≤ j.opensRange := by
  change Set.range j' ⊆ Set.range j
  rintro y ⟨b,rfl⟩
  refine ⟨Spec.map (CommRingCat.ofHom θ) b, ?_⟩
  exact congr($(h) b)

lemma chart_square :
    j'.isoOpensRange.hom ≫ Y.homOfLE (opensRange_le j j' θ h) =
      Spec.map (CommRingCat.ofHom θ) ≫ j.isoOpensRange.hom := by
  apply (cancel_mono j.opensRange.ι).mp
  simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.isoOpensRange_hom_ι, h]

def functionsOnOpenEquiv : Γ(Y,j.opensRange) ≃+* A :=
  j.opensRange.topIso.symm.commRingCatIsoToRingEquiv.trans (chartFunctionsEquiv j)

lemma chartFunctions_naturality (s : Γ(j.opensRange.toScheme,⊤)) :
    chartFunctionsEquiv j' ((Y.homOfLE (opensRange_le j j' θ h)).appTop s) =
      θ (chartFunctionsEquiv j s) := by
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom
      (j'.isoOpensRange.hom.appTop ((Y.homOfLE (opensRange_le j j' θ h)).appTop s)) =
    θ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom (j.isoOpensRange.hom.appTop s))
  have hc := congrArg (fun g => g.appTop) (chart_square j j' θ h)
  simp only [Scheme.Hom.comp_appTop] at hc
  have he : (Y.homOfLE (opensRange_le j j' θ h)).appTop ≫
        j'.isoOpensRange.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom =
      j.isoOpensRange.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
        CommRingCat.ofHom θ := by
    rw [← Category.assoc, hc, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact CategoryTheory.congr_fun he s

lemma topIso_restriction {U V : Y.Opens} (hUV : U ≤ V) (s : Γ(Y,V)) :
    U.topIso.inv (Y.presheaf.map (homOfLE hUV).op s) =
      (Y.homOfLE hUV).appTop (V.topIso.inv s) := by
  change (Y.presheaf.map (homOfLE hUV).op ≫ U.topIso.inv) s =
    (V.topIso.inv ≫ (Y.homOfLE hUV).appTop) s
  congr 1
  simp only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
  congr 1
  exact (Y.presheaf.map_comp _ _).symm.trans
    ((congrArg (fun g => Y.presheaf.map g) (Subsingleton.elim _ _)).trans
      (Y.presheaf.map_comp _ _))

lemma functionsOnOpenEquiv_naturality (s : Γ(Y,j.opensRange)) :
    functionsOnOpenEquiv j' (Y.presheaf.map (homOfLE (opensRange_le j j' θ h)).op s) =
      θ (functionsOnOpenEquiv j s) := by
  change chartFunctionsEquiv j' (j'.opensRange.topIso.inv
    (Y.presheaf.map (homOfLE (opensRange_le j j' θ h)).op s)) =
      θ (chartFunctionsEquiv j (j.opensRange.topIso.inv s))
  rw [topIso_restriction]
  exact chartFunctions_naturality j j' θ h _

end Functions

variable {R A : Type} [CommRing R] [CommRing A] {Y : Scheme}

theorem restrictedInclusion_value (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
    (U : Y.Opens) (s : Γ(L.sheaf, U)) :
    (PiExponentSeshadri.InvertibleLocal.restrictedInclusion L ι U.ι).app ⊤
      ((restrictionSectionsIso U L.sheaf).inv s) = U.topIso.inv (ι.app U s) := by
  change (U.ι.appIso ⊤).hom
    (ι.app (U.ι ''ᵁ ⊤) (L.sheaf.presheaf.map (eqToHom U.ι_image_top).op s)) = _
  rw [Scheme.Opens.ι_appIso]
  change ι.app (U.ι ''ᵁ ⊤) (L.sheaf.presheaf.map (eqToHom U.ι_image_top).op s) =
    Y.presheaf.map (eqToHom U.ι_image_top).op (ι.app U s)
  exact CategoryTheory.congr_fun (ι.mapPresheaf.naturality (eqToHom U.ι_image_top).op) s

variable (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R))
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (φ : R →+* A) (hf : j ≫ f = Spec.map (CommRingCat.ofHom φ))
  (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
  (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
  (e : L.sheaf.restrict (chartOpen j).1.ι ≅ O (chartOpen j).1.toScheme)

def sectionsOnOpenEquiv (n : ℕ) :
    Γ((L.pow n).sheaf, j.opensRange) ≃+ ↥((I^n).map φ) :=
  (restrictionSectionsIso (chartOpen j).1 (L.pow n).sheaf).addCommGroupIsoToAddEquiv.symm.trans
    (sectionsEquiv I f j φ hf L ι hL e n)

theorem sectionsOnOpenEquiv_apply (n : ℕ) (s : Γ((L.pow n).sheaf, j.opensRange)) :
    (sectionsOnOpenEquiv I f j φ hf L ι hL e n s).val =
      chartFunctionsEquiv j ((chartOpen j).1.topIso.inv
        ((idealPowerInclusion L ι n).app j.opensRange s)) := by
  change (sectionsEquiv I f j φ hf L ι hL e n
    ((restrictionSectionsIso (chartOpen j).1 (L.pow n).sheaf).inv s)).val = _
  erw [sectionsEquiv_apply]
  exact congrArg (chartFunctionsEquiv j)
    (restrictedInclusion_value (L.pow n) (idealPowerInclusion L ι n) (chartOpen j).1 s)

def representedSectionsEquiv (n : ℕ) :
    (schemeFreeOpen Y j.opensRange ⟶ (L.pow n).sheaf) ≃+ ↥((I^n).map φ) :=
  ({ freeOpenEquiv Y.ringCatSheaf (L.pow n).sheaf j.opensRange with
      map_add' := fun _ _ => rfl } :
      (schemeFreeOpen Y j.opensRange ⟶ (L.pow n).sheaf) ≃+
        Γ((L.pow n).sheaf, j.opensRange)).trans
    (sectionsOnOpenEquiv I f j φ hf L ι hL e n)

variable {B : Type} [CommRing B]
  (j' : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j']
  (θ : A →+* B) (h : Spec.map (CommRingCat.ofHom θ) ≫ j = j')
  (φ' : R →+* B) (hf' : j' ≫ f = Spec.map (CommRingCat.ofHom φ'))
  (e' : L.sheaf.restrict (chartOpen j').1.ι ≅ O (chartOpen j').1.toScheme)

theorem sectionsOnOpenEquiv_restrict (n : ℕ) (s : Γ((L.pow n).sheaf, j.opensRange)) :
    (sectionsOnOpenEquiv I f j' φ' hf' L ι hL e' n
      ((L.pow n).sheaf.presheaf.map (homOfLE (opensRange_le j j' θ h)).op s)).val =
      θ (sectionsOnOpenEquiv I f j φ hf L ι hL e n s).val := by
  rw [sectionsOnOpenEquiv_apply, sectionsOnOpenEquiv_apply]
  have hn := CategoryTheory.congr_fun
    ((idealPowerInclusion L ι n).mapPresheaf.naturality
      (homOfLE (opensRange_le j j' θ h)).op) s
  change (idealPowerInclusion L ι n).app j'.opensRange
      ((L.pow n).sheaf.presheaf.map (homOfLE (opensRange_le j j' θ h)).op s) =
    Y.presheaf.map (homOfLE (opensRange_le j j' θ h)).op
      ((idealPowerInclusion L ι n).app j.opensRange s) at hn
  rw [hn]
  exact functionsOnOpenEquiv_naturality j j' θ h _

theorem representedSectionsEquiv_restrict (n : ℕ)
    (s : schemeFreeOpen Y j.opensRange ⟶ (L.pow n).sheaf) :
    (representedSectionsEquiv I f j' φ' hf' L ι hL e' n
      (freeOpenMap Y.ringCatSheaf (homOfLE (opensRange_le j j' θ h)) ≫ s)).val =
      θ (representedSectionsEquiv I f j φ hf L ι hL e n s).val := by
  change (sectionsOnOpenEquiv I f j' φ' hf' L ι hL e' n
    (freeOpenEquiv Y.ringCatSheaf (L.pow n).sheaf j'.opensRange
      (freeOpenMap Y.ringCatSheaf (homOfLE (opensRange_le j j' θ h)) ≫ s))).val = _
  erw [freeOpenEquiv_naturality]
  exact sectionsOnOpenEquiv_restrict I f j φ hf L ι hL e j' θ h φ' hf' e' n _

end
end PiExponent.ExceptionalAffineChart

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesLocalizedIntersections
section
namespace OAI

namespace PiExponent.ReesLocalizedIntersections
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)

def coefficientProduct (s : Finset J) : R := ∏ j ∈ s, (a j).val

omit [Fintype J] [DecidableEq J] in
theorem evaluation_presentation_product (s : Finset J) :
    evaluation I (presentation I a (coverProduct MvPolynomial.X s)) = coefficientProduct I a s := by
  simp only [coverProduct, coefficientProduct, map_prod, presentation_X, evaluation_generator]

abbrev LocalizationModule (s : Finset J) :=
  letI := presentationAlgebra I a
  LocalizedModule (Submonoid.powers (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s))
    (reesAlgebra I)

def localizationEvaluation (s : Finset J) :
    LocalizationModule I a s →+ Localization.Away (coefficientProduct I a s) := by
  letI := presentationAlgebra I a
  exact LocalizedAlgebraEvaluation.evaluation (Submonoid.powers (coverProduct MvPolynomial.X s))
    (Submonoid.powers (coefficientProduct I a s)) (evaluation I) (by
      rintro ⟨_, k, rfl⟩
      refine ⟨k, ?_⟩
      change coefficientProduct I a s ^ k =
        evaluation I (presentation I a (coverProduct MvPolynomial.X s ^ k))
      rw [map_pow, map_pow, evaluation_presentation_product])

omit [Fintype J] [DecidableEq J] in
theorem localizationEvaluation_fraction (s : Finset J) (m : reesAlgebra I) (k : ℕ) :
    letI := presentationAlgebra I a
    localizationEvaluation I a s (fraction
      (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s) m k) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a s)) (evaluation I m)
        (powerDenominator (coefficientProduct I a s) k) := by
  let := presentationAlgebra I a
  unfold localizationEvaluation fraction
  rw [LocalizedAlgebraEvaluation.evaluation_mk]
  congr 1
  apply Subtype.ext
  change evaluation I (presentation I a (coverProduct MvPolynomial.X s ^ k)) =
    coefficientProduct I a s ^ k
  rw [map_pow, map_pow, evaluation_presentation_product]

omit [Fintype J] [DecidableEq J] in
theorem localizationEvaluation_smul (s : Finset J) (p : MvPolynomial J R)
    (z : LocalizationModule I a s) :
    letI := presentationAlgebra I a
    localizationEvaluation I a s (p • z) =
      algebraMap R (Localization.Away (coefficientProduct I a s))
        (evaluation I (presentation I a p)) * localizationEvaluation I a s z := by
  let := presentationAlgebra I a
  exact LocalizedAlgebraEvaluation.evaluation_smul _ _ _ _ p z

def coefficientRestriction {s t : Finset J} (hst : s ⊆ t) :
    Localization.Away (coefficientProduct I a s) →+*
      Localization.Away (coefficientProduct I a t) :=
  IsLocalization.Away.lift (coefficientProduct I a s)
    (IsLocalization.Away.isUnit_of_dvd (coefficientProduct I a t) (by
      exact Finset.prod_dvd_prod_of_subset s t _ hst))

omit [Fintype J] [DecidableEq J] in
@[simp] theorem coefficientRestriction_algebraMap {s t : Finset J} (hst : s ⊆ t) (r : R) :
    coefficientRestriction I a hst (algebraMap R (Localization.Away (coefficientProduct I a s)) r) =
      algebraMap R (Localization.Away (coefficientProduct I a t)) r :=
  IsLocalization.Away.lift_eq _ _ _

omit [Fintype J] in
theorem localizationEvaluation_restriction {s t : Finset J} (hst : s ⊆ t)
    (z : LocalizationModule I a s) :
    letI := presentationAlgebra I a
    localizationEvaluation I a t
      (restriction (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s)
        (coverProduct MvPolynomial.X t)
        (coverProduct_dvd (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst) z) =
      coefficientRestriction I a hst (localizationEvaluation I a s z) := by
  let := presentationAlgebra I a
  induction z using LocalizedModule.induction_on with
  | h m den =>
    obtain ⟨k, hk⟩ := den.property
    have hd : den = powerDenominator (coverProduct MvPolynomial.X s) k := Subtype.ext hk.symm
    subst den
    change localizationEvaluation I a t (restriction _ _ _ (fraction _ m k)) =
      coefficientRestriction I a hst (localizationEvaluation I a s (fraction _ m k))
    have hu : IsUnit (algebraMap R (Localization.Away (coefficientProduct I a t))
        (coefficientProduct I a s)) :=
      IsLocalization.Away.isUnit_of_dvd (coefficientProduct I a t) (by
        exact Finset.prod_dvd_prod_of_subset s t _ hst)
    apply (hu.pow k).mul_right_injective
    calc
      _ = localizationEvaluation I a t
          (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s ^ k •
            restriction _ _ _ (fraction _ m k)) := by
        rw [localizationEvaluation_smul, map_pow, map_pow,
          evaluation_presentation_product, map_pow]
      _ = localizationEvaluation I a t (fraction (coverProduct MvPolynomial.X t) m 0) := by
        rw [← map_smul, power_smul_fraction, restriction_fraction_zero]
      _ = algebraMap R (Localization.Away (coefficientProduct I a t)) (evaluation I m) := by
        rw [localizationEvaluation_fraction, powerDenominator_zero, IsLocalization.mk'_one]
      _ = _ := by
        have hspec := congrArg (coefficientRestriction I a hst)
          (IsLocalization.mk'_spec' (Localization.Away (coefficientProduct I a s))
            (evaluation I m) (powerDenominator (coefficientProduct I a s) k))
        rw [localizationEvaluation_fraction]
        simpa only [map_mul, coefficientRestriction_algebraMap, powerDenominator_val, map_pow]
          using hspec.symm

abbrev Piece (s : Finset J) (n : ℕ) :=
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  IntersectionPiece (grading (J := J) (R := R)) (integerPiece I)
    MvPolynomial.X variable_mem s n

def pieceEvaluation (s : Finset J) (n : ℕ) :
    Piece I a s n →+ Localization.Away (coefficientProduct I a s) := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact (localizationEvaluation I a s).comp (Piece I a s n).subtype

theorem pieceEvaluation_restriction {s t : Finset J} (hst : s ⊆ t) (n : ℕ)
    (z : Piece I a s n) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    pieceEvaluation I a t n (setRestriction (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem hst n z) =
      coefficientRestriction I a hst (pieceEvaluation I a s n z) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  exact localizationEvaluation_restriction I a hst z.val

theorem pieceEvaluation_injective (s : Finset J) (n : ℕ) :
    Function.Injective (pieceEvaluation I a s n) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨k, m, hm, hrep⟩ := z.property
  have hm' : m ∈ piece I (n + k * s.card) := by
    change m ∈ integerPiece I (↑(n + k * s.card))
    simpa only [Nat.cast_add, Nat.cast_mul] using hm
  have hp : presentation I a (coverProduct MvPolynomial.X s) ∈ piece I s.card :=
    presentation_integer_mem I a
      (coverProduct_mem (grading (J := J) (R := R)) MvPolynomial.X variable_mem s)
  have heval : evaluation I m = (m : Polynomial R).coeff (n + k * s.card) :=
    evaluation_piece I ⟨m, hm'⟩
  have hep : evaluation I (presentation I a (coverProduct MvPolynomial.X s)) =
      (presentation I a (coverProduct MvPolynomial.X s) : Polynomial R).coeff s.card :=
    evaluation_piece I ⟨_, hp⟩
  change localizationEvaluation I a s z.val = 0 at hz
  rw [hrep, localizationEvaluation_fraction] at hz
  obtain ⟨⟨b, hb⟩, hbm⟩ := (IsLocalization.mk'_eq_zero_iff
    (M := Submonoid.powers (coefficientProduct I a s))
    (S := Localization.Away (coefficientProduct I a s)) _ _).mp hz
  obtain ⟨l, rfl⟩ := hb
  apply Subtype.ext
  change z.val = 0
  rw [hrep, fraction_eq_zero]
  refine ⟨l, ?_⟩
  change presentation I a (coverProduct MvPolynomial.X s ^ l) * m = 0
  rw [map_pow]
  apply Subtype.ext
  change (presentation I a (coverProduct MvPolynomial.X s) : Polynomial R) ^ l *
    (m : Polynomial R) = 0
  rw [(mem_piece I s.card _).mp hp, (mem_piece I (n + k * s.card) m).mp hm',
    Polynomial.monomial_pow, Polynomial.monomial_mul_monomial]
  rw [← hep, evaluation_presentation_product]
  rw [heval] at hbm
  simp only [hbm, map_zero]

end
end PiExponent.ReesLocalizedIntersections

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesProductChart
section
namespace OAI

namespace PiExponent.ReesProductChart
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
open PiExponent.ReesLocalizedIntersections
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)

def productGenerator (s : Finset J) : reesAlgebra I :=
  presentation I a (coverProduct MvPolynomial.X s)

theorem productGenerator_mem (s : Finset J) : productGenerator I a s ∈ piece I s.card :=
  presentation_integer_mem I a
    (coverProduct_mem (grading (J := J) (R := R)) MvPolynomial.X variable_mem s)

omit [Fintype J] [DecidableEq J] in
theorem evaluation_productGenerator (s : Finset J) :
    evaluation I (productGenerator I a s) = coefficientProduct I a s :=
  evaluation_presentation_product I a s

omit [Fintype J] [DecidableEq J] in
theorem productGenerator_eq_prod (s : Finset J) :
    productGenerator I a s = ∏ j ∈ s, generator I (a j) := by
  simp only [productGenerator, coverProduct, map_prod, presentation_X]

abbrev Chart (s : Finset J) := HomogeneousLocalization.Away (piece I) (productGenerator I a s)

def chartMap (s : Finset J) : Chart I a s →+* Localization.Away (coefficientProduct I a s) :=
  (IsLocalization.map (M := Submonoid.powers (productGenerator I a s))
    (S := Localization.Away (productGenerator I a s))
    (T := Submonoid.powers (coefficientProduct I a s))
    (Localization.Away (coefficientProduct I a s)) (evaluation I)
    (by rintro _ ⟨k, rfl⟩; exact ⟨k, by simp only [map_pow, evaluation_productGenerator]⟩)).comp
      (algebraMap (Chart I a s) (Localization.Away (productGenerator I a s)))

theorem chartMap_mk (s : Finset J) (k : ℕ) (m : reesAlgebra I)
    (hm : m ∈ piece I (k • s.card)) :
    chartMap I a s (HomogeneousLocalization.Away.mk (piece I)
      (productGenerator_mem I a s) k m hm) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a s)) (evaluation I m)
        (powerDenominator (coefficientProduct I a s) k) := by
  simp only [chartMap, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  simp only [map_pow, evaluation_productGenerator, powerDenominator_val]

theorem chartMap_injective (s : Finset J) : Function.Injective (chartMap I a s) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply bot_unique
  intro z hz
  change z = 0
  obtain ⟨k, m, hm, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (productGenerator_mem I a s) z
  have hzero := RingHom.mem_ker.mp hz
  rw [chartMap_mk] at hzero
  obtain ⟨⟨b, hb⟩, hbm⟩ := (IsLocalization.mk'_eq_zero_iff
    (M := Submonoid.powers (coefficientProduct I a s))
    (S := Localization.Away (coefficientProduct I a s)) _ _).mp hzero
  obtain ⟨l, rfl⟩ := hb
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨productGenerator I a s ^ l, ⟨l, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  have he : evaluation I m = (m : Polynomial R).coeff (k • s.card) := evaluation_piece I ⟨m, hm⟩
  have hep : evaluation I (productGenerator I a s) =
      (productGenerator I a s : Polynomial R).coeff s.card :=
    evaluation_piece I ⟨_, productGenerator_mem I a s⟩
  change (productGenerator I a s : Polynomial R) ^ l * (m : Polynomial R) = 0
  rw [(mem_piece I (k • s.card) m).mp hm,
    (mem_piece I s.card _).mp (productGenerator_mem I a s),
    Polynomial.monomial_pow, Polynomial.monomial_mul_monomial,
    ← hep, evaluation_productGenerator]
  rw [he] at hbm
  simp only [hbm, map_zero]

def chartBase (s : Finset J) : R →+* Chart I a s :=
  (HomogeneousLocalization.fromZeroRingHom (piece I)
    (Submonoid.powers (productGenerator I a s))).comp (zeroEquiv I).toRingHom

theorem chartMap_base (s : Finset J) (r : R) :
    chartMap I a s (chartBase I a s r) =
      algebraMap R (Localization.Away (coefficientProduct I a s)) r := by
  have h0 : algebraMap R (reesAlgebra I) r ∈ piece I (0 • s.card) := by
    simp [mem_piece]
  refine (chartMap_mk I a s 0 (algebraMap R (reesAlgebra I) r) h0).trans ?_
  have he : evaluation I (algebraMap R (reesAlgebra I) r) = r := by simp [evaluation]
  rw [he, powerDenominator_zero, IsLocalization.mk'_one]

variable {s : Finset J} {j : J} (hj : j ∈ s)
include hj

omit [Fintype J] in
theorem coefficientProduct_eq_pivot :
    coefficientProduct I a s = (a j).val * coefficientProduct I a (s.erase j) := by
  exact (Finset.mul_prod_erase s (fun i => (a i).val) hj).symm

def ratio (b : I) : Chart I a s :=
  HomogeneousLocalization.Away.mk (piece I) (productGenerator_mem I a s) 1
    (generator I b * productGenerator I a (s.erase j)) (by
      have h := SetLike.mul_mem_graded (generator_mem I b)
        (productGenerator_mem I a (s.erase j))
      simpa only [one_nsmul, Nat.add_comm 1, Finset.card_erase_add_one hj] using h)

theorem chartMap_ratio (b : I) :
    chartMap I a s (ratio I a hj b) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a s))
        (b.val * coefficientProduct I a (s.erase j))
        (powerDenominator (coefficientProduct I a s) 1) := by
  rw [ratio, chartMap_mk, map_mul, evaluation_generator, evaluation_productGenerator]

theorem base_mul_ratio (b : I) :
    chartBase I a s (a j).val * ratio I a hj b = chartBase I a s b.val := by
  apply chartMap_injective I a s
  rw [map_mul, chartMap_base, chartMap_ratio, chartMap_base,
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply IsLocalization.mk'_eq_iff_eq_mul.mpr
  rw [← map_mul]
  congr 1
  change (a j).val * (b.val * coefficientProduct I a (s.erase j)) =
    b.val * coefficientProduct I a s ^ 1
  rw [pow_one, coefficientProduct_eq_pivot I a hj]
  ring

theorem map_ideal_principal :
    I.map (chartBase I a s) = Ideal.span {chartBase I a s (a j).val} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change chartBase I a s b ∈ Ideal.span {chartBase I a s (a j).val}
    rw [Ideal.mem_span_singleton]
    exact ⟨ratio I a hj ⟨b, hb⟩, (base_mul_ratio I a hj ⟨b, hb⟩).symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ (a j).property

theorem chart_ordinaryPower_principal (n : ℕ) :
    (I ^ n).map (chartBase I a s) = Ideal.span {(chartBase I a s (a j).val) ^ n} := by
  rw [Ideal.map_pow, map_ideal_principal I a hj, Ideal.span_singleton_pow]

theorem chart_generator_regular : IsRegular (chartBase I a s (a j).val) := by
  have hu : IsUnit (chartMap I a s (chartBase I a s (a j).val)) := by
    rw [chartMap_base]
    exact IsLocalization.Away.isUnit_of_dvd (coefficientProduct I a s)
      ⟨coefficientProduct I a (s.erase j), coefficientProduct_eq_pivot I a hj⟩
  constructor
  · intro x y h
    apply chartMap_injective I a s
    apply hu.isRegular.left
    simpa only [map_mul] using congrArg (chartMap I a s) h
  · intro x y h
    apply chartMap_injective I a s
    apply hu.isRegular.right
    simpa only [map_mul] using congrArg (chartMap I a s) h

end
end PiExponent.ReesProductChart

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesProductSchemeChart
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.ReesProductPowerSections
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesProductChart
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) {s : Finset J} (hs : s.Nonempty)

theorem exists_chartMorphism :
    ∃ j : Spec (CommRingCat.of (Chart I a s)) ⟶ affineBlowup I,
      j = Proj.awayι (piece I) (productGenerator I a s) (productGenerator_mem I a s)
        (Finset.card_pos.mpr hs) :=
  ⟨_, rfl⟩

def chartMorphism : Spec (CommRingCat.of (Chart I a s)) ⟶ affineBlowup I :=
  (exists_chartMorphism I a hs).choose

theorem chartMorphism_eq :
    chartMorphism I a hs =
      Proj.awayι (piece I) (productGenerator I a s) (productGenerator_mem I a s)
        (Finset.card_pos.mpr hs) :=
  (exists_chartMorphism I a hs).choose_spec

instance chartMorphism_open : IsOpenImmersion (chartMorphism I a hs) := by
  rw [chartMorphism_eq]
  exact inferInstanceAs (IsOpenImmersion
    (Proj.awayι (m := s.card) (piece I) (productGenerator I a s)
      (productGenerator_mem I a s) (Finset.card_pos.mpr hs)))

theorem chartMorphism_projection :
    chartMorphism I a hs ≫ projection I =
      Spec.map (CommRingCat.ofHom (ReesProductChart.chartBase I a s)) := by
  rw [chartMorphism_eq]
  change Proj.awayι (piece I) (productGenerator I a s) _ _ ≫
    (Proj.toSpecZero (piece I) ≫ Spec.map (zeroIso I).hom) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private local instance (q : I) : IsOpenImmersion ((chartCover I).f q) :=
  (chartCover I).map_prop q

theorem chartMorphism_opensRange :
    (chartMorphism I a hs).opensRange =
      s.inf (fun j => ((chartCover I).f (a j)).opensRange) := by
  have he : (chartMorphism I a hs).opensRange =
      (Proj.awayι (piece I) (productGenerator I a s) (productGenerator_mem I a s)
        (Finset.card_pos.mpr hs)).opensRange := by
    apply SetLike.coe_injective
    simp only [Scheme.Hom.coe_opensRange]
    rw [chartMorphism_eq]
    rfl
  rw [he]
  change (Proj.awayι (piece I) (productGenerator I a s) _ _).opensRange = _
  rw [Proj.opensRange_awayι, productGenerator_eq_prod]
  have h : ∀ t : Finset J,
      Proj.basicOpen (piece I) (∏ j ∈ t, generator I (a j)) =
      t.inf (fun j => Proj.basicOpen (piece I) (generator I (a j))) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih => rw [Finset.prod_insert hj, Proj.basicOpen_mul, ih, Finset.inf_insert]
  rw [h]
  congr 1
  funext j
  exact (Proj.opensRange_awayι (piece I) (generator I (a j))
    (generator_mem I (a j)) (by decide)).symm

def chartOpen : (affineBlowup I).affineOpens :=
  ⟨(chartMorphism I a hs).opensRange, isAffineOpen_opensRange _⟩

variable {p : J} (hp : p ∈ s)

def chartEquation : Γ(Spec (CommRingCat.of (Chart I a s)), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Chart I a s))).inv
    (ReesProductChart.chartBase I a s (a p).val)

include hp in
theorem exceptional_chart :
    ((exceptionalIdeal I).comap (chartMorphism I a hs)).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {chartEquation I a (s := s) (p := p)} := by
  rw [exceptionalIdeal, ← Scheme.IdealSheafData.comap_comp, chartMorphism_projection,
    PiExponentSeshadri.IdealPullback.specIdeal_comap,
    PiExponentSeshadri.IdealPullback.specIdeal_top,
    ReesProductChart.map_ideal_principal I a hp, Ideal.map_span, Set.image_singleton]
  rfl

include hp in
theorem chartEquation_regular : IsLeftRegular (chartEquation I a (s := s) (p := p)) := by
  exact PiExponentSeshadri.IdealModule.regular_map_flat _
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (Chart I a s))).inv))
    (ReesProductChart.chart_generator_regular I a hp).left

end PiExponent.ReesProductPowerSections
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesProductFrames
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.ReesProductPowerSections
open PiExponentSeshadri.ReesGrading PiExponent.ReesProductChart
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) {s : Finset J} (hs : s.Nonempty)
variable {p : J} (hp : p ∈ s)
attribute [local irreducible] affineBlowup projection exceptionalLineBundle exceptionalInclusion exceptionalIdeal
  PiExponentSeshadri.Geometry.LineBundle.pow PiExponentSeshadri.Geometry.PresentsPullbackIdeal
  PiExponent.ExceptionalAffineChart.sectionsEquiv PiExponent.ExceptionalAffineChart.idealChartFrame

include hp in

theorem chartFrame_nonempty :
    Nonempty ((exceptionalLineBundle I).sheaf.restrict (chartOpen I a hs).1.ι ≅
      O (chartOpen I a hs).1.toScheme) := by
  rw [exceptionalLineBundle_sheaf_eq]
  exact ⟨ExceptionalAffineChart.idealChartFrame (Y := affineBlowup I) (chartMorphism I a hs) (exceptionalIdeal I)
    (chartEquation I a (s := s) (p := p))
    (exceptional_chart I a hs hp) (chartEquation_regular I a hp)⟩

def chartFrame :
    (exceptionalLineBundle I).sheaf.restrict (chartOpen I a hs).1.ι ≅
      O (chartOpen I a hs).1.toScheme :=
  (chartFrame_nonempty I a hs hp).some

end PiExponent.ReesProductPowerSections
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesProductPower
section
namespace OAI

namespace PiExponent.ReesProductPower
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
open PiExponent.ReesLocalizedIntersections PiExponent.ReesProductChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) {s : Finset J} {j : J} (hj : j ∈ s)
include hj

theorem pieceEvaluation_mem_chartPower (n : ℕ) (z : Piece I a s n) :
    ∃ q : ↥((I ^ n).map (ReesProductChart.chartBase I a s)),
      ReesProductChart.chartMap I a s q.val = pieceEvaluation I a s n z := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨k, m, hm, hrep⟩ := z.property
  have hm' : m ∈ piece I (n + k * s.card) := by
    change m ∈ integerPiece I (↑(n + k * s.card))
    simpa only [Nat.cast_add, Nat.cast_mul] using hm
  have hc : s.card = (s.erase j).card + 1 := (Finset.card_erase_add_one hj).symm
  have hdeg : (n + k * s.card) + n • (s.erase j).card = (n + k) • s.card := by
    rw [hc]
    simp only [nsmul_eq_mul, Nat.cast_id]
    ring
  have hnum : m * productGenerator I a (s.erase j) ^ n ∈ piece I ((n + k) • s.card) := by
    have h := SetLike.mul_mem_graded hm'
      (SetLike.pow_mem_graded n (productGenerator_mem I a (s.erase j)))
    simpa only [hdeg] using h
  let q : Chart I a s := HomogeneousLocalization.Away.mk (piece I)
    (productGenerator_mem I a s) (n + k) (m * productGenerator I a (s.erase j) ^ n) hnum
  have hmem : (ReesProductChart.chartBase I a s (a j).val) ^ n * q ∈
      (I ^ n).map (ReesProductChart.chartBase I a s) := by
    rw [chart_ordinaryPower_principal I a hj]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span (by simp))
  refine ⟨⟨(ReesProductChart.chartBase I a s (a j).val) ^ n * q, hmem⟩, ?_⟩
  change ReesProductChart.chartMap I a s
    ((ReesProductChart.chartBase I a s (a j).val) ^ n * q) =
      localizationEvaluation I a s z.val
  have hmap : ReesProductChart.chartMap I a s
      ((ReesProductChart.chartBase I a s (a j).val) ^ n) =
      algebraMap R (Localization.Away (coefficientProduct I a s)) ((a j).val ^ n) := by
    calc
      _ = (ReesProductChart.chartMap I a s
        (ReesProductChart.chartBase I a s (a j).val)) ^ n :=
          (ReesProductChart.chartMap I a s).map_pow _ n
      _ = _ := by rw [ReesProductChart.chartMap_base, map_pow]
  rw [hrep, localizationEvaluation_fraction, map_mul, hmap]
  change algebraMap R (Localization.Away (coefficientProduct I a s)) ((a j).val ^ n) *
    ReesProductChart.chartMap I a s (HomogeneousLocalization.Away.mk (piece I)
      (productGenerator_mem I a s) (n + k) (m * productGenerator I a (s.erase j) ^ n) hnum) = _
  rw [ReesProductChart.chartMap_mk, map_mul, (evaluation I).map_pow, evaluation_productGenerator,
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply IsLocalization.mk'_eq_of_eq
  change coefficientProduct I a s ^ (n + k) * evaluation I m =
    coefficientProduct I a s ^ k * ((a j).val ^ n *
      (evaluation I m * coefficientProduct I a (s.erase j) ^ n))
  rw [pow_add, coefficientProduct_eq_pivot I a hj, mul_pow]
  ring

theorem chartPower_mem_pieceEvaluation (n : ℕ)
    (q : ↥((I ^ n).map (ReesProductChart.chartBase I a s))) :
    ∃ z : Piece I a s n,
      pieceEvaluation I a s n z = ReesProductChart.chartMap I a s q.val := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  have hq : q.val ∈ Ideal.span {(ReesProductChart.chartBase I a s (a j).val) ^ n} :=
    (congrArg (fun K : Ideal (Chart I a s) => q.val ∈ K)
      (chart_ordinaryPower_principal I a hj n)).mp q.property
  rw [Ideal.mem_span_singleton] at hq
  obtain ⟨r, hr⟩ := hq
  obtain ⟨k, p, hp, hrep⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (productGenerator_mem I a s) r
  let m : reesAlgebra I := generator I (a j) ^ n * p
  have hm' : m ∈ piece I (n + k * s.card) := by
    have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded n (generator_mem I (a j))) hp
    simpa only [nsmul_eq_mul, mul_one, Nat.cast_id, m] using h
  have hm : m ∈ integerPiece I ((n : ℤ) + (k : ℤ) * (s.card : ℤ)) := by
    have h : m ∈ integerPiece I (↑(n + k * s.card)) := hm'
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  let z : Piece I a s n := ⟨fraction
    (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s) m k,
      k, m, hm, rfl⟩
  refine ⟨z, ?_⟩
  change localizationEvaluation I a s (fraction
    (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s) m k) = _
  have hmap : ReesProductChart.chartMap I a s
      ((ReesProductChart.chartBase I a s (a j).val) ^ n) =
      algebraMap R (Localization.Away (coefficientProduct I a s)) ((a j).val ^ n) := by
    calc
      _ = (ReesProductChart.chartMap I a s
        (ReesProductChart.chartBase I a s (a j).val)) ^ n :=
          (ReesProductChart.chartMap I a s).map_pow _ n
      _ = _ := by rw [ReesProductChart.chartMap_base, map_pow]
  rw [localizationEvaluation_fraction, hr, (ReesProductChart.chartMap I a s).map_mul,
    hmap, ← hrep, ReesProductChart.chartMap_mk,
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  congr 1
  change evaluation I (generator I (a j) ^ n * p) = (a j).val ^ n * evaluation I p
  rw [map_mul, map_pow, evaluation_generator]

def chartPowerMap (n : ℕ) : Piece I a s n →+
    ↥((I ^ n).map (ReesProductChart.chartBase I a s)) where
  toFun z := (pieceEvaluation_mem_chartPower I a hj n z).choose
  map_zero' := by
    apply Subtype.ext
    apply ReesProductChart.chartMap_injective I a s
    rw [(pieceEvaluation_mem_chartPower I a hj n 0).choose_spec, map_zero]
    change 0 = ReesProductChart.chartMap I a s 0
    exact (map_zero _).symm
  map_add' z w := by
    apply Subtype.ext
    apply ReesProductChart.chartMap_injective I a s
    change ReesProductChart.chartMap I a s _ = ReesProductChart.chartMap I a s (_ + _)
    rw [(pieceEvaluation_mem_chartPower I a hj n (z+w)).choose_spec, map_add, map_add,
      (pieceEvaluation_mem_chartPower I a hj n z).choose_spec,
      (pieceEvaluation_mem_chartPower I a hj n w).choose_spec]

theorem chartPowerMap_evaluation (n : ℕ) (z : Piece I a s n) :
    ReesProductChart.chartMap I a s (chartPowerMap I a hj n z).val = pieceEvaluation I a s n z :=
  (pieceEvaluation_mem_chartPower I a hj n z).choose_spec

def chartPowerEquiv (n : ℕ) : Piece I a s n ≃+
    ↥((I ^ n).map (ReesProductChart.chartBase I a s)) :=
  AddEquiv.ofBijective (chartPowerMap I a hj n) ⟨by
    intro z w hzw
    apply pieceEvaluation_injective I a s n
    rw [← chartPowerMap_evaluation I a hj n z, ← chartPowerMap_evaluation I a hj n w, hzw], by
    intro q
    obtain ⟨z, hz⟩ := chartPower_mem_pieceEvaluation I a hj n q
    refine ⟨z, ?_⟩
    apply Subtype.ext
    apply ReesProductChart.chartMap_injective I a s
    rw [chartPowerMap_evaluation I a hj n z, hz]⟩

end
end PiExponent.ReesProductPower

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesProductAugmentation
section
namespace OAI

namespace PiExponent.ReesProductAugmentation
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
open PiExponent.ReesLocalizedIntersections PiExponent.ReesProductChart PiExponent.ReesProductPower
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)

def ordinaryFraction (s : Finset J) (n : ℕ) (b : ↥(I ^ n : Ideal R)) : Piece I a s n := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact ⟨fraction (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s)
    (ordinaryPowerEquivIntegerPiece I n b).val 0,
      0, (ordinaryPowerEquivIntegerPiece I n b).val,
      by simpa only [Nat.cast_zero, zero_mul, add_zero] using
        (ordinaryPowerEquivIntegerPiece I n b).property, rfl⟩

theorem ordinaryFraction_evaluation (s : Finset J) (n : ℕ) (b : ↥(I ^ n : Ideal R)) :
    pieceEvaluation I a s n (ordinaryFraction I a s n b) =
      algebraMap R (Localization.Away (coefficientProduct I a s)) b.val := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  change localizationEvaluation I a s
    (fraction (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s)
      (ordinaryPowerEquivIntegerPiece I n b).val 0) = _
  rw [localizationEvaluation_fraction, powerDenominator_zero, IsLocalization.mk'_one]
  congr 1
  change evaluation I (ReesPushdown.ordinaryPowerEquivPiece I n b).val = b.val
  rw [evaluation_piece I (ReesPushdown.ordinaryPowerEquivPiece I n b)]
  exact ReesPushdown.ordinaryPowerEquivPiece_apply_coeff I n b

theorem chartPowerMap_ordinaryFraction {s : Finset J} {j : J} (hj : j ∈ s)
    (n : ℕ) (b : ↥(I ^ n : Ideal R)) :
    (chartPowerMap I a hj n (ordinaryFraction I a s n b)).val =
      ReesProductChart.chartBase I a s b.val := by
  apply ReesProductChart.chartMap_injective I a s
  rw [chartPowerMap_evaluation I a hj, ordinaryFraction_evaluation,
    ReesProductChart.chartMap_base]

theorem augmentation_eq_ordinaryFraction (n : ℕ) (b : ↥(I ^ n : Ideal R)) (t : Fin 1 → J) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    augmentation (grading (J := J) (R := R)) (integerPiece I) MvPolynomial.X variable_mem n
      (ordinaryPowerEquivIntegerPiece I n b) t = ordinaryFraction I a (tupleSet t) n b := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply Subtype.ext
  rfl

end
end PiExponent.ReesProductAugmentation

end OAI
end
