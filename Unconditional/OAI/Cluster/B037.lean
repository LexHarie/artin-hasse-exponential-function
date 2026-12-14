-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B017
import OAI.Cluster.B013
import OAI.Cluster.B036
import OAI.Cluster.B035
import OAI.Cluster.B014
import OAI.Cluster.B032
import OAI.Cluster.B018
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import OAI.Cluster.B034

-- Begin OAI.NumberTheory.PiExponent.Geometry.LineBundleFrameCocycle
section
namespace OAI

namespace PiExponentSeshadri.LineBundleFrameCocycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ProjectiveChartSections

variable {X : Scheme} {ι : Type} (M : X.Modules) (U : ι → X.Opens)
  (e : ∀ i, M.restrict (U i).ι ≅ structureSheaf (U i).toScheme)

abbrev frame (i : ι) (W : X.Opens) (hi : W ≤ U i) := restrictOpenFrame hi (e i)

abbrev coeff (i : ι) (W : X.Opens) (hi : W ≤ U i) :=
  framedCoefficientsEquiv W M (frame M U e i W hi)

lemma coeff_restrict {V W : X.Opens} (h : V ≤ W) (i : ι) (hi : W ≤ U i)
    (s : Γ(M,W)) :
    coeff M U e i V (h.trans hi) (M.presheaf.map (homOfLE h).op s) =
      X.presheaf.map (homOfLE h).op (coeff M U e i W hi s) := by
  change framedCoefficientsEquiv V M (restrictOpenFrame (h.trans hi) (e i)) _ = _
  rw [← restrictOpenFrame_trans h hi (e i)]
  exact framedCoefficientsEquiv_restrict M h _ s

def transition (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) : Γ(X,W)ˣ :=
  Units.map W.topIso.hom.hom.toMonoidHom
    (frameChange (frame M U e j W hj) (frame M U e i W hi))

lemma coeff_change (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j)
    (s : Γ(M,W)) :
    coeff M U e i W hi s = (transition M U e i j W hi hj : Γ(X,W)) *
      coeff M U e j W hj s := by
  exact framedCoefficientsEquiv_change W M (frame M U e j W hj) (frame M U e i W hi) s

def ofFrames : LineBundleGluing.Cocycle U where
  transition := transition M U e
  restriction i j {V W} h hi hj := by
    let s := (coeff M U e j W hj).symm 1
    have hj1 : coeff M U e j W hj s = (1 : Γ(X,W)) :=
      (coeff M U e j W hj).apply_symm_apply 1
    have hi1 : coeff M U e i W hi s = (transition M U e i j W hi hj : Γ(X,W)) := by
      rw [coeff_change M U e i j W hi hj, hj1, mul_one]
    have hjV : coeff M U e j V (h.trans hj) (M.presheaf.map (homOfLE h).op s) = 1 := by
      rw [coeff_restrict M U e h j hj, hj1]
      exact map_one (X.presheaf.map (homOfLE h).op).hom
    calc
      _ = X.presheaf.map (homOfLE h).op (coeff M U e i W hi s) := congrArg _ hi1.symm
      _ = coeff M U e i V (h.trans hi) (M.presheaf.map (homOfLE h).op s) :=
        (coeff_restrict M U e h i hi s).symm
      _ = _ := by rw [coeff_change M U e i j V (h.trans hi) (h.trans hj), hjV, mul_one]
  identity i W hi := by
    apply Units.ext
    change W.topIso.hom (endValue ((frame M U e i W hi).inv ≫
      (frame M U e i W hi).hom)) = 1
    simp
  cocycle i j k W hi hj hk := by
    apply Units.ext
    change W.topIso.hom (endValue ((frame M U e j W hj).inv ≫
      (frame M U e i W hi).hom)) *
      W.topIso.hom (endValue ((frame M U e k W hk).inv ≫
        (frame M U e j W hj).hom)) =
      W.topIso.hom (endValue ((frame M U e k W hk).inv ≫
        (frame M U e i W hi).hom))
    rw [← map_mul, mul_comm, ← endValue_comp]
    simp

def toSections (V : X.Opens) (s : Γ(M,V)) : LineBundleGluing.sections (ofFrames M U e) V :=
  ⟨fun p => coeff M U e p.1 p.2.val p.2.property.2
    (M.presheaf.map (homOfLE p.2.property.1).op s), by
    constructor
    · intro i W W' hW hi h
      change X.presheaf.map (homOfLE h).op
        (coeff M U e i W hi (M.presheaf.map (homOfLE hW).op s)) = _
      rw [← coeff_restrict]
      congr 1
      change (M.presheaf.map _ ≫ M.presheaf.map _) s = _
      rw [← Functor.map_comp]
      rfl
    · intro i j W hW hi hj
      exact coeff_change M U e i j W hi hj _⟩

lemma chartEquiv_toSections (i : ι) (V : X.Opens) (hi : V ≤ U i) (s : Γ(M,V)) :
    LineBundleGluing.chartEquiv (ofFrames M U e) i hi (toSections M U e V s) =
      coeff M U e i V hi s := by
  change coeff M U e i V hi (M.presheaf.map (homOfLE (le_refl V)).op s) = _
  simp

lemma toSections_bijective (i : ι) (V : X.Opens) (hi : V ≤ U i) :
    Function.Bijective (toSections M U e V) := by
  constructor
  · intro s t h
    apply (coeff M U e i V hi).injective
    simpa only [chartEquiv_toSections] using
      congrArg (LineBundleGluing.chartEquiv (ofFrames M U e) i hi) h
  · intro t
    refine ⟨(coeff M U e i V hi).symm
      (LineBundleGluing.chartEquiv (ofFrames M U e) i hi t), ?_⟩
    apply (LineBundleGluing.chartEquiv (ofFrames M U e) i hi).injective
    rw [chartEquiv_toSections, AddEquiv.apply_symm_apply]

def presheafHom : M.val ⟶ LineBundleGluing.presheaf (ofFrames M U e) where
  app V := ModuleCat.ofHom
    (X := M.val.obj V)
    (Y := (LineBundleGluing.presheaf (ofFrames M U e)).obj V)
    { toFun := toSections M U e V.unop
      map_add' := by
        intro s t
        apply Subtype.ext
        funext p
        change coeff M U e p.1 p.2.val p.2.property.2
          (M.presheaf.map (homOfLE p.2.property.1).op (s + t)) = _
        erw [map_add]
        exact map_add _ _ _
      map_smul' := by
        intro a s
        apply Subtype.ext
        funext p
        change coeff M U e p.1 p.2.val p.2.property.2
          (M.presheaf.map (homOfLE p.2.property.1).op (a • s)) =
          X.presheaf.map (homOfLE p.2.property.1).op a *
            coeff M U e p.1 p.2.val p.2.property.2
              (M.presheaf.map (homOfLE p.2.property.1).op s)
        erw [M.map_smul]
        exact framedCoefficientsEquiv_smul _ _ _ _ _ }
  naturality {V W} f := by
    ext s
    apply Subtype.ext
    funext p
    change coeff M U e p.1 p.2.val p.2.property.2
      (M.presheaf.map (homOfLE p.2.property.1).op (M.presheaf.map f s)) =
      coeff M U e p.1 p.2.val p.2.property.2 (M.presheaf.map _ s)
    congr 1
    change (M.presheaf.map _ ≫ M.presheaf.map _) s = _
    rw [← Functor.map_comp]
    rfl

lemma restrict_presheafHom_isIso (i : ι) :
    IsIso ((modulePresheafRestrict (U i).ι).map (presheafHom M U e)) := by
  let f := (modulePresheafRestrict (U i).ι).map (presheafHom M U e)
  have (V : (U i).toScheme.Opensᵒᵖ) : IsIso (f.app V) := by
    apply (ConcreteCategory.isIso_iff_bijective (f.app V)).mpr
    exact toSections_bijective M U e i ((U i).ι ''ᵁ V.unop) ((U i).ι_image_le V.unop)
  let a := PresheafOfModules.isoMk (fun V => asIso (f.app V))
    (fun {_ _} k => f.naturality k)
  change IsIso a.hom
  infer_instance

lemma sheafification_presheafHom_isIso (hcover : ⊤ ≤ ⨆ i, U i) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (presheafHom M U e)) := by
  apply SectionOpens.isIso_of_locally_isIso
  intro x
  have hx : x ∈ ⨆ i, U i := hcover (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨U i, hi, ?_⟩
  let := restrict_presheafHom_isIso M U e i
  apply (NatIso.isIso_map_iff (moduleSheafificationRestrict (U i).ι)
    (presheafHom M U e)).mpr
  change IsIso ((PresheafOfModules.sheafification (𝟙 (U i).toScheme.ringCatSheaf.obj)).map
    ((modulePresheafRestrict (U i).ι).map (presheafHom M U e)))
  infer_instance

def isoSheaf (hcover : ⊤ ≤ ⨆ i, U i) :
    M ≅ LineBundleGluing.sheaf (ofFrames M U e) := by
  letI := sheafification_presheafHom_isIso M U e hcover
  exact ((asIso (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)).counit).app M).symm ≪≫
    @asIso _ _ _ _
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (presheafHom M U e))
      (sheafification_presheafHom_isIso M U e hcover)

end
end PiExponentSeshadri.LineBundleFrameCocycle

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.CoordinateFrameIdentification
section
namespace OAI

namespace PiExponentSeshadri.LineBundleFrameCocycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme} {ι : Type} {U : ι → X.Opens}

lemma cocycle_ext {c d : LineBundleGluing.Cocycle U}
    (h : c.transition = d.transition) : c = d := by
  cases c
  cases d
  cases h
  rfl

def isoOfCoordinateCoefficients (M N : X.Modules)
    (e : ∀ i, M.restrict (U i).ι ≅ O (U i).toScheme)
    (f : ∀ i, N.restrict (U i).ι ≅ O (U i).toScheme)
    (s : ι → (O X ⟶ M)) (t : ι → (O X ⟶ N))
    (hnorm : ∀ i, coefficient (e i) (restrictSection (U i).ι (s i)) = 1)
    (hcoeff : ∀ i j, coefficient (f i) (restrictSection (U i).ι (t j)) =
      coefficient (e i) (restrictSection (U i).ι (s j)))
    (hcover : ⊤ ≤ ⨆ i, U i) : M ≅ N := by
  have hnorm' (i : ι) : coefficient (f i) (restrictSection (U i).ι (t i)) = 1 :=
    (hcoeff i i).trans (hnorm i)
  have hc : ofFrames M U e = ofFrames N U f := by
    apply cocycle_ext
    funext i j W hi hj
    apply Units.ext
    change W.topIso.hom
      (frameChange (restrictOpenFrame hj (e j)) (restrictOpenFrame hi (e i)) : Γ(W.toScheme,⊤)) =
      W.topIso.hom
        (frameChange (restrictOpenFrame hj (f j)) (restrictOpenFrame hi (f i)) : Γ(W.toScheme,⊤))
    rw [frameChange_restrictOpenFrame hj hi (e j) (e i) (s j) (hnorm j),
      frameChange_restrictOpenFrame hj hi (f j) (f i) (t j) (hnorm' j), hcoeff i j]
  exact isoSheaf M U e hcover ≪≫ eqToIso (congrArg LineBundleGluing.sheaf hc) ≪≫
    (isoSheaf N U f hcover).symm

end
end PiExponentSeshadri.LineBundleFrameCocycle

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateValues
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri

namespace Projective
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] (i : σ)

lemma evalAway_coordinate {R : Type} [CommRing R]
    (k : K →+* R) (a : σ → R) (hi : a i = 1) (j : σ) :
    evalAway (eval₂Hom k a) (X i)
      (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R)))
      (chartCoordinate (R := K) i j) = a j := by
  have h := evalAway_mk_clear (eval₂Hom k a) (poly_X_mem (R := K) i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R)))
    1 (X j) (by simpa using poly_X_mem (R := K) j)
  simpa only [chartCoordinate, eval₂Hom_X', hi, one_pow, mul_one] using h

lemma coordinatesMap_pullback_coordinate {Y : Scheme}
    (k : K →+* Γ(Y,⊤)) (a : σ → Γ(Y,⊤)) (hi : a i = 1)
    (g : Y ⟶ Spec (CommRingCat.of (PolyChart (R := K) i)))
    (heq : coordinatesMap Y k a i hi =
      g ≫ Proj.awayι (PolyGrade K σ) (X i) (poly_X_mem i) (by decide))
    (j : σ) :
    a j = ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv ≫
      g.appTop).hom (chartCoordinate (R := K) i j) := by
  let F := evalAway (𝒜 := PolyGrade K σ) (eval₂Hom k a) (X i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : Γ(Y,⊤))))
  have hfactor : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom F) = g := by
    apply (cancel_mono (Proj.awayι (PolyGrade K σ) (X i) (poly_X_mem i) (by decide))).1
    simpa only [coordinatesMap, fromUnitCoordinate, Category.assoc] using heq
  have hf := congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv ≫
    Scheme.Hom.appTop g) hfactor
  simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id] at hf
  have h := congrArg (fun g : CommRingCat.of (PolyChart (R := K) i) ⟶ _ =>
    g.hom (chartCoordinate (R := K) i j)) hf
  change F (chartCoordinate (R := K) i j) = _ at h
  rw [evalAway_coordinate i k a hi j] at h
  exact h

lemma sectionFrame_coordinate {Y : Scheme} {M : Y.Modules}
    (k : K →+* Γ(Y,⊤)) (s : σ → (PiExponentSeshadri.Frames.O Y ⟶ M))
    (hc : (⨆ a, SectionOpens.isoOpen (s a)) = ⊤)
    (g : (SectionOpens.isoOpen (s i)).toScheme ⟶
      Spec (CommRingCat.of (PolyChart (R := K) i)))
    (hg : (SectionOpens.isoOpen (s i)).ι ≫ sectionsMorphism k s hc =
      g ≫ Proj.awayι (PolyGrade K σ) (X i) (poly_X_mem i) (by decide)) (j : σ) :
    PiExponentSeshadri.Frames.coefficient (sectionFrame (s i))
      (PiExponentSeshadri.Frames.restrictSection (SectionOpens.isoOpen (s i)).ι (s j)) =
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv ≫
      g.appTop).hom (chartCoordinate (R := K) i j) := by
  exact coordinatesMap_pullback_coordinate i
    ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
    (fun j => PiExponentSeshadri.Frames.coefficient (sectionFrame (s i))
      (PiExponentSeshadri.Frames.restrictSection (SectionOpens.isoOpen (s i)).ι (s j)))
    (sectionFrame_normalized (s i)) g
    ((sectionsMorphism_local k s hc i).symm.trans hg) j

end Projective

namespace Frames
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X Y Z W : Scheme}

lemma normalized_overlap_coefficients (φ : Y ⟶ X) (ψ : Z ⟶ X)
    (a : W ⟶ Y) (b : W ⟶ Z) [IsOpenImmersion φ] [IsOpenImmersion ψ]
    [IsOpenImmersion a] [IsOpenImmersion b] (h : a ≫ φ = b ≫ ψ)
    {M : X.Modules} (e : M.restrict φ ≅ O Y) (f : M.restrict ψ ≅ O Z)
    (si : O X ⟶ M) (hi : coefficient e (restrictSection φ si) = 1) :
    ∃ c : Γ(W,⊤)ˣ,
      (c : Γ(W,⊤)) = b.appTop (coefficient f (restrictSection ψ si)) ∧
      ∀ s : O X ⟶ M,
        b.appTop (coefficient f (restrictSection ψ s)) =
          (c : Γ(W,⊤)) * a.appTop (coefficient e (restrictSection φ s)) := by
  obtain ⟨c, hc⟩ := overlap_coefficients φ ψ a b h e f
  refine ⟨c, ?_, hc⟩
  have hci := hc si
  rw [hi, map_one, mul_one] at hci
  exact hci.symm

end Frames

end PiExponentSeshadri

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.SectionPowerFrames
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames
variable {X : Scheme} {M : X.Modules}

def normalizedPowerFrame (U : X.Opens) (s : structureSheaf X ⟶ M)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map s)] (n : ℕ) :
    (modulePow X M n).restrict U.ι ≅ structureSheaf U.toScheme := by
  letI := powerSection_restrict_isIso U s n
  exact (asIso ((Scheme.Modules.restrictFunctor U.ι).map (powerSection s n))).symm ≪≫
    Scheme.Modules.restrictUnitIso U.ι

lemma normalizedPowerFrame_normalized (U : X.Opens) (s : structureSheaf X ⟶ M)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map s)] (n : ℕ) :
    coefficient (normalizedPowerFrame U s n) (restrictSection U.ι (powerSection s n)) = 1 := by
  change coefficient (normalizedPowerFrame U s n) (normalizedPowerFrame U s n).inv = 1
  exact coefficient_frame _

lemma normalizedPowerFrame_coefficient (U : X.Opens) (si sj : structureSheaf X ⟶ M)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map si)]
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (hi : coefficient e (restrictSection U.ι si) = 1) (n : ℕ) :
    coefficient (normalizedPowerFrame U si n) (restrictSection U.ι (powerSection sj n)) =
      coefficient e (restrictSection U.ι sj) ^ n := by
  have hc := coefficient_change (localPowerFrame U e n) (normalizedPowerFrame U si n)
    (restrictSection U.ι (powerSection sj n))
  have hbase := coefficient_change (localPowerFrame U e n) (normalizedPowerFrame U si n)
    (restrictSection U.ι (powerSection si n))
  rw [normalizedPowerFrame_normalized, local_powerSection_coefficient, hi,
    one_pow, mul_one] at hbase
  rw [local_powerSection_coefficient, ← mul_assoc, ← hbase, one_mul] at hc
  exact hc

def coordinatePowerFrame (s : structureSheaf X ⟶ M) (n : ℕ) :
    (modulePow X M n).restrict (SectionOpens.isoOpen s).ι ≅
      structureSheaf (SectionOpens.isoOpen s).toScheme := by
  letI := SectionOpens.isIso_restrict_isoOpen s
  exact normalizedPowerFrame _ s n

lemma coordinatePowerFrame_coefficient (si sj : structureSheaf X ⟶ M) (n : ℕ) :
    coefficient (coordinatePowerFrame si n)
      (restrictSection (SectionOpens.isoOpen si).ι (powerSection sj n)) =
    coefficient (PiExponentSeshadri.Projective.sectionFrame si)
      (restrictSection (SectionOpens.isoOpen si).ι sj) ^ n := by
  exact @normalizedPowerFrame_coefficient X M _ si sj
    (SectionOpens.isIso_restrict_isoOpen si) (PiExponentSeshadri.Projective.sectionFrame si)
    (PiExponentSeshadri.Projective.sectionFrame_normalized si) n

@[simp] lemma coordinatePowerFrame_normalized (s : structureSheaf X ⟶ M) (n : ℕ) :
    coefficient (coordinatePowerFrame s n)
      (restrictSection (SectionOpens.isoOpen s).ι (powerSection s n)) = 1 := by
  erw [coordinatePowerFrame_coefficient, PiExponentSeshadri.Projective.sectionFrame_normalized, one_pow]
  rfl

lemma coordinatePowerFrame_overlap {W : Scheme}
    (si sj : structureSheaf X ⟶ M) (n : ℕ)
    (a : W ⟶ (SectionOpens.isoOpen si).toScheme)
    (b : W ⟶ (SectionOpens.isoOpen sj).toScheme)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (h : a ≫ (SectionOpens.isoOpen si).ι = b ≫ (SectionOpens.isoOpen sj).ι) :
    ∃ c : Γ(W,⊤)ˣ,
      (c : Γ(W,⊤)) =
        b.appTop (coefficient (PiExponentSeshadri.Projective.sectionFrame sj)
          (restrictSection (SectionOpens.isoOpen sj).ι si)) ^ n ∧
      ∀ t : structureSheaf X ⟶ modulePow X M n,
        b.appTop (coefficient (coordinatePowerFrame sj n)
          (restrictSection (SectionOpens.isoOpen sj).ι t)) =
        (c : Γ(W,⊤)) * a.appTop (coefficient (coordinatePowerFrame si n)
          (restrictSection (SectionOpens.isoOpen si).ι t)) := by
  obtain ⟨c, hc, ht⟩ := normalized_overlap_coefficients
    (SectionOpens.isoOpen si).ι (SectionOpens.isoOpen sj).ι a b h
    (coordinatePowerFrame si n) (coordinatePowerFrame sj n)
    (powerSection si n) (coordinatePowerFrame_normalized si n)
  refine ⟨c, ?_, ht⟩
  erw [coordinatePowerFrame_coefficient, map_pow] at hc
  exact hc

lemma coordinatePowerFrame_frameChange (si sj : structureSheaf X ⟶ M) (n : ℕ)
    {W : X.Opens} (hi : W ≤ SectionOpens.isoOpen si) (hj : W ≤ SectionOpens.isoOpen sj) :
    (frameChange (restrictOpenFrame hi (coordinatePowerFrame si n))
      (restrictOpenFrame hj (coordinatePowerFrame sj n)) : Γ(W.toScheme,⊤)) =
      (X.homOfLE hj).appTop
        (coefficient (PiExponentSeshadri.Projective.sectionFrame sj)
          (restrictSection (SectionOpens.isoOpen sj).ι si)) ^ n := by
  erw [frameChange_restrictOpenFrame hi hj _ _ (powerSection si n)
    (coordinatePowerFrame_normalized si n), coordinatePowerFrame_coefficient, map_pow]
  rfl

lemma coordinatePowerFrame_change (si sj : structureSheaf X ⟶ M) (n : ℕ)
    {W : X.Opens} (hi : W ≤ SectionOpens.isoOpen si) (hj : W ≤ SectionOpens.isoOpen sj)
    (t : O W.toScheme ⟶ (modulePow X M n).restrict W.ι) :
    coefficient (restrictOpenFrame hj (coordinatePowerFrame sj n)) t =
      (X.homOfLE hj).appTop
        (coefficient (PiExponentSeshadri.Projective.sectionFrame sj)
          (restrictSection (SectionOpens.isoOpen sj).ι si)) ^ n *
      coefficient (restrictOpenFrame hi (coordinatePowerFrame si n)) t := by
  erw [coefficient_change (restrictOpenFrame hi (coordinatePowerFrame si n)),
    coordinatePowerFrame_frameChange]

end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateSections
section
namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
attribute [local instance] MvPolynomial.gradedAlgebra

def schemeIsoGammaEquiv {Y : Scheme} {A : CommRingCat} (g : Y ≅ Spec A) :
    Γ(Y,⊤) ≃+* A :=
  (Scheme.Γ.mapIso g.symm.op ≪≫ Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv

@[simp] lemma schemeIsoGammaEquiv_symm_apply {Y : Scheme} {A : CommRingCat}
    (g : Y ≅ Spec A) (a : A) :
    (schemeIsoGammaEquiv g).symm a = ((Scheme.ΓSpecIso A).inv ≫ g.hom.appTop).hom a := rfl

private abbrev schemeFreeOpen (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

variable {X : Scheme} {K σ : Type} [CommRing K]
variable (M : X.Modules) (k : K →+* Γ(X,⊤))
variable (s : σ → (O X ⟶ M)) (hc : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc = f.hom)
include hf

lemma sectionOpen_eq_coordinate_preimage (i : σ) :
    SectionOpens.isoOpen (s i) = f.hom ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i) := by
  rw [← hf]
  exact (sectionsMorphism_preimage k s hc i).symm

def coordinateSectionChartIso (i : σ) :
    (SectionOpens.isoOpen (s i)).toScheme ≅ Spec (CommRingCat.of (PolyChart (R := K) i)) :=
  X.isoOfEq (sectionOpen_eq_coordinate_preimage M k s hc f hf i) ≪≫
    f.hom.preimageIso (Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i)) ≪≫
      Proj.basicOpenIsoSpec (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide)

lemma coordinateSectionChartIso_hom_away (i : σ) :
    (coordinateSectionChartIso M k s hc f hf i).hom ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
    (SectionOpens.isoOpen (s i)).ι ≫ sectionsMorphism k s hc := by
  rw [hf]
  simp only [coordinateSectionChartIso, Iso.trans_hom, Category.assoc, Proj.awayι,
    Iso.hom_inv_id_assoc, Scheme.Hom.preimageIso_hom_ι, Scheme.isoOfEq_hom_ι_assoc]

def coordinateSectionRingEquiv (i : σ) :
    Γ(X,SectionOpens.isoOpen (s i)) ≃+* MvPolynomial (ChartVariables i) K :=
  (SectionOpens.isoOpen (s i)).topIso.commRingCatIsoToRingEquiv.symm.trans
    ((schemeIsoGammaEquiv (coordinateSectionChartIso M k s hc f hf i)).trans
      (polynomialChartEquiv i))

lemma coordinateSectionRingEquiv_coordinate (i j : σ) :
    coordinateSectionRingEquiv M k s hc f hf i
      ((SectionOpens.isoOpen (s i)).topIso.hom
        (coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)))) =
      chartToPoly (R := K) i (chartCoordinate i j) := by
  have h := sectionFrame_coordinate i k s hc
    (coordinateSectionChartIso M k s hc f hf i).hom
    (coordinateSectionChartIso_hom_away M k s hc f hf i).symm j
  change coefficient (sectionFrame (s i))
      (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)) =
    (schemeIsoGammaEquiv (coordinateSectionChartIso M k s hc f hf i)).symm
      (chartCoordinate i j) at h
  simp only [coordinateSectionRingEquiv, RingEquiv.trans_apply, h]
  change (polynomialChartEquiv i)
    ((schemeIsoGammaEquiv (coordinateSectionChartIso M k s hc f hf i))
      ((SectionOpens.isoOpen (s i)).topIso.inv
        ((SectionOpens.isoOpen (s i)).topIso.hom
          ((schemeIsoGammaEquiv (coordinateSectionChartIso M k s hc f hf i)).symm
            (chartCoordinate i j))))) = _
  rw [Iso.hom_inv_id_apply, RingEquiv.apply_symm_apply]
  rfl

lemma coordinateSectionRingEquiv_power_coordinate (n : ℕ) (i j : σ) :
    coordinateSectionRingEquiv M k s hc f hf i
      ((SectionOpens.isoOpen (s i)).topIso.hom
        (coefficient (coordinatePowerFrame (s i) n)
          (restrictSection (SectionOpens.isoOpen (s i)).ι (powerSection (s j) n)))) =
      chartToPoly (R := K) i (chartCoordinate i j) ^ n := by
  erw [coordinatePowerFrame_coefficient, map_pow, map_pow,
    coordinateSectionRingEquiv_coordinate]

variable [Fintype σ]

def coordinatePowerVertex (n : ℕ) (i : σ) :
    (schemeFreeOpen X (SectionOpens.isoOpen (s i)) ⟶ modulePow X M n) →+
      Laurent σ K n :=
  framedLaurentVertex _ (modulePow X M n) i n
    (coordinatePowerFrame (s i) n)
    (coordinateSectionRingEquiv M k s hc f hf i)

lemma coordinatePowerVertex_regular (n : ℕ) (i : σ)
    (b : schemeFreeOpen X (SectionOpens.isoOpen (s i)) ⟶ modulePow X M n) :
    RegularOn {i} (coordinatePowerVertex M k s hc f hf n i b) :=
  framedLaurentVertex_regular _ _ _ _ _ _ b

lemma coordinatePowerVertex_injective (n : ℕ) (i : σ) :
    Function.Injective (coordinatePowerVertex M k s hc f hf n i) :=
  framedLaurentVertex_injective _ _ _ _ _ _

lemma coordinatePowerVertex_surjective_regular (n : ℕ) (i : σ)
    (p : Laurent σ K n) (hp : RegularOn {i} p) :
    ∃ b, coordinatePowerVertex M k s hc f hf n i b = p :=
  framedLaurentVertex_surjective_regular _ _ _ _ _ _ p hp

end
end PiExponentSeshadri.Projective

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveO1Sections
section
namespace OAI

noncomputable section

namespace PiExponent.ProjectiveO1

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.LineBundleGluing PiExponentSeshadri.Frames

variable {R σ : Type} [CommRing R]

def coordinateCoefficients (k : σ) (V : (projectiveSpace R σ).Opens) :
    sections (coordinateCocycle (R := R) (σ := σ)) V :=
  ⟨fun p => coordinateRatio p.1 k p.2.val p.2.property.2,
   ⟨fun i _ _ _ hi h => coordinateRatio_restrict i k h hi,
    fun i j W _ hi hj => (coordinateRatio_mul i j k W hi hj).symm⟩⟩

def coordinateSection (k : σ) :
    O (projectiveSpace R σ) ⟶ (lineBundle (R := R) (σ := σ)).sheaf :=
  globalSection coordinateCocycle (coordinateCoefficients k ⊤)

theorem coordinateSection_coefficient (i k : σ) (W : (projectiveSpace R σ).Opens)
    (hW : W ≤ coordinateOpen i) :
    W.topIso.hom (coefficient (openFrame coordinateCocycle i W hW)
      (restrictSection W.ι (coordinateSection k))) = coordinateRatio i k W hW := by
  exact globalSection_coefficient coordinateCocycle (coordinateCoefficients k ⊤) i W hW

theorem coordinateSection_coefficient_eq (i k : σ) (W : (projectiveSpace R σ).Opens)
    (hW : W ≤ coordinateOpen i) :
    coefficient (openFrame coordinateCocycle i W hW)
      (restrictSection W.ι (coordinateSection k)) =
        W.topIso.inv (coordinateRatio i k W hW) := by
  apply (ConcreteCategory.bijective_of_isIso W.topIso.hom).1
  rw [coordinateSection_coefficient]
  exact (Iso.inv_hom_id_apply W.topIso (coordinateRatio i k W hW)).symm

theorem coordinateSection_normalized (i : σ) (W : (projectiveSpace R σ).Opens)
    (hW : W ≤ coordinateOpen i) :
    coefficient (openFrame coordinateCocycle i W hW)
      (restrictSection W.ι (coordinateSection i)) = 1 := by
  apply (ConcreteCategory.bijective_of_isIso W.topIso.hom).1
  rw [coordinateSection_coefficient, coordinateRatio_self, map_one]

theorem coordinateOpen_le_isoOpen (i : σ) :
    coordinateOpen (R := R) i ≤ PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection i) := by
  intro x hx
  have h := preimage_isoOpen (coordinateSection (R := R) i) (coordinateOpen i).ι
    (openFrame coordinateCocycle i (coordinateOpen i) le_rfl)
  have hn := coordinateSection_normalized (R := R) i (coordinateOpen i) le_rfl
  have hbasic := congrArg (coordinateOpen (R := R) i).toScheme.basicOpen hn
  have hone := h.trans (hbasic.trans (Scheme.basicOpen_one _))
  have hp : (⟨x,hx⟩ : (coordinateOpen (R := R) i).toScheme) ∈
      (coordinateOpen i).ι ⁻¹ᵁ PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection i) := by
    rw [hone]
    trivial
  exact hp

theorem coordinateSection_cover :
    (⨆ i : σ, PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection (R := R) i)) = ⊤ := by
  apply top_unique
  rw [← show (⨆ i : σ, coordinateOpen (R := R) i) = ⊤ from
    PiExponentSeshadri.Projective.standardChart_cover]
  exact iSup_mono coordinateOpen_le_isoOpen

end PiExponent.ProjectiveO1

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.FramedPullback
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Frames
variable {X Y : Scheme.{0}}

lemma endValue_conjugation (b : O Y ≅ O Y) (a : O Y ⟶ O Y) :
    endValue (b.hom ≫ a ≫ b.inv) = endValue a := by
  rw [endValue_comp, endValue_comp]
  have hb : endValue b.hom * endValue b.inv = 1 := by
    rw [← endValue_comp, b.hom_inv_id, endValue_id]
  calc
    endValue b.hom * (endValue a * endValue b.inv) =
      endValue a * (endValue b.hom * endValue b.inv) := by ring
    _ = endValue a := by rw [hb, mul_one]

lemma exists_frame_natIso (F G : X.Modules ⥤ Y.Modules) (v : F ≅ G)
    (uF : F.obj (O X) ≅ O Y) (uG : G.obj (O X) ≅ O Y)
    {M : X.Modules} (e : G.obj M ≅ O Y) (s : O X ⟶ M) :
    ∃ eF : F.obj M ≅ O Y,
      coefficient eF (uF.inv ≫ F.map s) = coefficient e (uG.inv ≫ G.map s) := by
  let b : O Y ≅ O Y := uF.symm ≪≫ v.app (O X) ≪≫ uG
  refine ⟨v.app M ≪≫ e ≪≫ b.symm, ?_⟩
  have h : (uF.inv ≫ F.map s) ≫ (v.app M).hom =
      b.hom ≫ (uG.inv ≫ G.map s) := by
    simp only [b, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    simp only [Iso.hom_inv_id_assoc]
    exact congrArg (fun q => uF.inv ≫ q) (v.hom.naturality s)
  change endValue (((uF.inv ≫ F.map s) ≫ (v.app M).hom) ≫ e.hom ≫ b.inv) = _
  rw [h]
  change endValue (b.hom ≫ (uG.inv ≫ G.map s ≫ e.hom) ≫ b.inv) = _
  exact endValue_conjugation b _

def pullbackRestrictNatIso (f : Y ⟶ X) (U : X.Opens) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f ∣_ U) :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
    (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι) ≪≫
  Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f ≪≫
  Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm ≪≫
  (Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm ≪≫
  Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
    (Scheme.Modules.pullback (f ∣_ U))

theorem exists_restricted_pullback_frame (f : Y ⟶ X) (U : X.Opens)
    {M : X.Modules} (e : M.restrict U.ι ≅ O U.toScheme) (s : O X ⟶ M) :
    ∃ eF : ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι ≅
        O (f ⁻¹ᵁ U).toScheme,
      coefficient eF (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s)) =
        (f ∣_ U).appTop (coefficient e (restrictSection U.ι s)) := by
  let F : X.Modules ⥤ (f ⁻¹ᵁ U).toScheme.Modules :=
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι
  let G : X.Modules ⥤ (f ⁻¹ᵁ U).toScheme.Modules :=
    Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f ∣_ U)
  let uF : F.obj (O X) ≅ O (f ⁻¹ᵁ U).toScheme :=
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapIso (pullbackUnitIso f) ≪≫
      Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι
  let uG : G.obj (O X) ≅ O (f ⁻¹ᵁ U).toScheme :=
    (Scheme.Modules.pullback (f ∣_ U)).mapIso (Scheme.Modules.restrictUnitIso U.ι) ≪≫
      pullbackUnitIso (f ∣_ U)
  obtain ⟨eF,he⟩ := exists_frame_natIso F G (pullbackRestrictNatIso f U) uF uG
    (pullbackFrame (f ∣_ U) e) s
  refine ⟨eF, ?_⟩
  have he' : coefficient eF (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s)) =
      coefficient (pullbackFrame (f ∣_ U) e)
        (pullbackSection (f ∣_ U) (restrictSection U.ι s)) := by
    let P : X.Modules ⥤ Y.Modules := Scheme.Modules.pullback f
    let R : Y.Modules ⥤ (f ⁻¹ᵁ U).toScheme.Modules :=
      Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι
    let S : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
    let Q : U.toScheme.Modules ⥤ (f ⁻¹ᵁ U).toScheme.Modules :=
      Scheme.Modules.pullback (f ∣_ U)
    let p : P.obj (O X) ≅ O Y := pullbackUnitIso f
    let r : R.obj (O Y) ≅ O (f ⁻¹ᵁ U).toScheme :=
      Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι
    let a : S.obj (O X) ≅ O U.toScheme := Scheme.Modules.restrictUnitIso U.ι
    let q : Q.obj (O U.toScheme) ≅ O (f ⁻¹ᵁ U).toScheme := pullbackUnitIso (f ∣_ U)
    have hl : restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s) = uF.inv ≫ F.map s := by
      simp only [restrictSection, pullbackSection]
      change r.inv ≫ R.map (p.inv ≫ P.map s) = (r.inv ≫ R.map p.inv) ≫ R.map (P.map s)
      exact (congrArg (fun k => r.inv ≫ k) (R.map_comp p.inv (P.map s))).trans
        (Category.assoc r.inv (R.map p.inv) (R.map (P.map s))).symm
    have hr : pullbackSection (f ∣_ U) (restrictSection U.ι s) = uG.inv ≫ G.map s := by
      change q.inv ≫ Q.map (a.inv ≫ S.map s) = (q.inv ≫ Q.map a.inv) ≫ Q.map (S.map s)
      exact (congrArg (fun k => q.inv ≫ k) (Q.map_comp a.inv (S.map s))).trans
        (Category.assoc q.inv (Q.map a.inv) (Q.map (S.map s))).symm
    exact (congrArg (coefficient eF) hl).trans
      (he.trans (congrArg (coefficient (pullbackFrame (f ∣_ U) e)) hr).symm)
  rw [he', coefficient_pullback]

end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.PullbackFrameCoefficient
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

namespace PiExponent.PullbackFrameCoefficient

theorem exists_frame_natIso_all {X Y : Scheme.{0}}
    (F G : X.Modules ⥤ Y.Modules) (v : F ≅ G)
    (uF : F.obj (O X) ≅ O Y) (uG : G.obj (O X) ≅ O Y)
    {M : X.Modules} (e : G.obj M ≅ O Y) :
    ∃ eF : F.obj M ≅ O Y, ∀ s : O X ⟶ M,
      coefficient eF (uF.inv ≫ F.map s) = coefficient e (uG.inv ≫ G.map s) := by
  let b : O Y ≅ O Y := uF.symm ≪≫ v.app (O X) ≪≫ uG
  refine ⟨v.app M ≪≫ e ≪≫ b.symm, ?_⟩
  intro s
  have h : (uF.inv ≫ F.map s) ≫ (v.app M).hom =
      b.hom ≫ (uG.inv ≫ G.map s) := by
    simp only [b, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    simp only [Iso.hom_inv_id_assoc]
    exact congrArg (fun q => uF.inv ≫ q) (v.hom.naturality s)
  change endValue (((uF.inv ≫ F.map s) ≫ (v.app M).hom) ≫ e.hom ≫ b.inv) = _
  rw [h]
  change endValue (b.hom ≫ (uG.inv ≫ G.map s ≫ e.hom) ≫ b.inv) = _
  exact endValue_conjugation b (uG.inv ≫ G.map s ≫ e.hom)

theorem exists_frame_of_factors_through_open {X Y : Scheme.{0}}
    (U : X.Opens) (g : Y ⟶ U.toScheme)
    {M : X.Modules} (e : M.restrict U.ι ≅ O U.toScheme) :
    ∃ eF : (Scheme.Modules.pullback (g ≫ U.ι)).obj M ≅ O Y,
      ∀ s : O X ⟶ M,
      coefficient eF (pullbackSection (g ≫ U.ι) s) =
        g.appTop (coefficient e (restrictSection U.ι s)) := by
  let F : X.Modules ⥤ Y.Modules := Scheme.Modules.pullback (g ≫ U.ι)
  let G : X.Modules ⥤ Y.Modules :=
    Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback g
  let v : F ≅ G := (Scheme.Modules.pullbackComp g U.ι).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
      (Scheme.Modules.pullback g)
  let uG : G.obj (O X) ≅ O Y :=
    (Scheme.Modules.pullback g).mapIso (Scheme.Modules.restrictUnitIso U.ι) ≪≫
      pullbackUnitIso g
  obtain ⟨eF, he⟩ := exists_frame_natIso_all F G v (pullbackUnitIso (g ≫ U.ι)) uG
    (pullbackFrame g e)
  refine ⟨eF, fun s => ?_⟩
  have hs := he s
  have hs' : coefficient eF (pullbackSection (g ≫ U.ι) s) =
      coefficient (pullbackFrame g e) (pullbackSection g (restrictSection U.ι s)) := by
    let S : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
    let Q : U.toScheme.Modules ⥤ Y.Modules := Scheme.Modules.pullback g
    let a : S.obj (O X) ≅ O U.toScheme := Scheme.Modules.restrictUnitIso U.ι
    let q : Q.obj (O U.toScheme) ≅ O Y := pullbackUnitIso g
    have hr : pullbackSection g (restrictSection U.ι s) = uG.inv ≫ G.map s := by
      change q.inv ≫ Q.map (a.inv ≫ S.map s) = (q.inv ≫ Q.map a.inv) ≫ Q.map (S.map s)
      exact (congrArg (fun k => q.inv ≫ k) (Q.map_comp a.inv (S.map s))).trans
        (Category.assoc q.inv (Q.map a.inv) (Q.map (S.map s))).symm
    exact hs.trans (congrArg (coefficient (pullbackFrame g e)) hr).symm
  rw [hs', coefficient_pullback]

end PiExponent.PullbackFrameCoefficient

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectivePullbackFrames
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames
variable {X Y : Scheme.{0}}

def pullbackRestrictFactorNatIso (f : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (g : V.toScheme ⟶ U.toScheme) (h : V.ι ≫ f = g ≫ U.ι) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor V.ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback g :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
    (Scheme.Modules.restrictFunctorIsoPullback V.ι) ≪≫
  Scheme.Modules.pullbackComp V.ι f ≪≫
  Scheme.Modules.pullbackCongr h ≪≫
  (Scheme.Modules.pullbackComp g U.ι).symm ≪≫
  Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
    (Scheme.Modules.pullback g)

theorem exists_restricted_pullback_frame_all_of_factor
    (f : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (g : V.toScheme ⟶ U.toScheme) (h : V.ι ≫ f = g ≫ U.ι)
    {M : X.Modules} (e : M.restrict U.ι ≅ O U.toScheme) :
    ∃ eF : ((Scheme.Modules.pullback f).obj M).restrict V.ι ≅ O V.toScheme,
      ∀ s : O X ⟶ M,
      coefficient eF (restrictSection V.ι (pullbackSection f s)) =
        g.appTop (coefficient e (restrictSection U.ι s)) := by
  let F : X.Modules ⥤ V.toScheme.Modules :=
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor V.ι
  let G : X.Modules ⥤ V.toScheme.Modules :=
    Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback g
  let uF : F.obj (O X) ≅ O V.toScheme :=
    (Scheme.Modules.restrictFunctor V.ι).mapIso (pullbackUnitIso f) ≪≫
      Scheme.Modules.restrictUnitIso V.ι
  let uG : G.obj (O X) ≅ O V.toScheme :=
    (Scheme.Modules.pullback g).mapIso (Scheme.Modules.restrictUnitIso U.ι) ≪≫
      pullbackUnitIso g
  obtain ⟨eF, he⟩ := PiExponent.PullbackFrameCoefficient.exists_frame_natIso_all
    F G (pullbackRestrictFactorNatIso f U V g h) uF uG (pullbackFrame g e)
  refine ⟨eF, fun s => ?_⟩
  have hs : coefficient eF (restrictSection V.ι (pullbackSection f s)) =
      coefficient (pullbackFrame g e) (pullbackSection g (restrictSection U.ι s)) := by
    let P : X.Modules ⥤ Y.Modules := Scheme.Modules.pullback f
    let R : Y.Modules ⥤ V.toScheme.Modules :=
      Scheme.Modules.restrictFunctor V.ι
    let S : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
    let Q : U.toScheme.Modules ⥤ V.toScheme.Modules :=
      Scheme.Modules.pullback g
    let p : P.obj (O X) ≅ O Y := pullbackUnitIso f
    let r : R.obj (O Y) ≅ O V.toScheme :=
      Scheme.Modules.restrictUnitIso V.ι
    let a : S.obj (O X) ≅ O U.toScheme := Scheme.Modules.restrictUnitIso U.ι
    let q : Q.obj (O U.toScheme) ≅ O V.toScheme := pullbackUnitIso g
    have hl : restrictSection V.ι (pullbackSection f s) = uF.inv ≫ F.map s := by
      change r.inv ≫ R.map (p.inv ≫ P.map s) = (r.inv ≫ R.map p.inv) ≫ R.map (P.map s)
      exact (congrArg (fun k => r.inv ≫ k) (R.map_comp p.inv (P.map s))).trans
        (Category.assoc r.inv (R.map p.inv) (R.map (P.map s))).symm
    have hr : pullbackSection g (restrictSection U.ι s) = uG.inv ≫ G.map s := by
      change q.inv ≫ Q.map (a.inv ≫ S.map s) = (q.inv ≫ Q.map a.inv) ≫ Q.map (S.map s)
      exact (congrArg (fun k => q.inv ≫ k) (Q.map_comp a.inv (S.map s))).trans
        (Category.assoc q.inv (Q.map a.inv) (Q.map (S.map s))).symm
    exact (congrArg (coefficient eF) hl).trans
      ((he s).trans (congrArg (coefficient (pullbackFrame g e)) hr).symm)
  rw [hs, coefficient_pullback]

theorem exists_restricted_pullback_frame_all (f : Y ⟶ X) (U : X.Opens)
    {M : X.Modules} (e : M.restrict U.ι ≅ O U.toScheme) :
    ∃ eF : ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι ≅
        O (f ⁻¹ᵁ U).toScheme,
      ∀ s : O X ⟶ M,
      coefficient eF (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s)) =
        (f ∣_ U).appTop (coefficient e (restrictSection U.ι s)) :=
  exists_restricted_pullback_frame_all_of_factor f U (f ⁻¹ᵁ U) (f ∣_ U)
    (morphismRestrict_ι f U).symm e

def restrictedPullbackFrame (f : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (g : V.toScheme ⟶ U.toScheme) (h : V.ι ≫ f = g ≫ U.ι)
    {M : X.Modules} (e : M.restrict U.ι ≅ O U.toScheme) :
    ((Scheme.Modules.pullback f).obj M).restrict V.ι ≅ O V.toScheme :=
  (exists_restricted_pullback_frame_all_of_factor f U V g h e).choose

lemma restrictedPullbackFrame_coefficient (f : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (g : V.toScheme ⟶ U.toScheme) (h : V.ι ≫ f = g ≫ U.ι)
    {M : X.Modules} (e : M.restrict U.ι ≅ O U.toScheme) (s : O X ⟶ M) :
    coefficient (restrictedPullbackFrame f U V g h e)
      (restrictSection V.ι (pullbackSection f s)) =
      g.appTop (coefficient e (restrictSection U.ι s)) :=
  (exists_restricted_pullback_frame_all_of_factor f U V g h e).choose_spec s

end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.ClosedImmersionSerreTransfer
section
namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite
open PiExponentSeshadri.FlasqueCohomology

namespace PiExponent.ClosedImmersionSerreTransfer

universe u
private abbrev schemeUnit (Z : Scheme.{u}) : Z.Modules :=
  SheafOfModules.unit Z.ringCatSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def structureMap : schemeUnit Y ⟶
    (Scheme.Modules.pushforward f).obj (schemeUnit X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

lemma globalHom_push (M : X.Modules) (g : schemeUnit X ⟶ M) :
    globalHomEquiv Y.ringCatSheaf ((Scheme.Modules.pushforward f).obj M)
      (structureMap f ≫ (Scheme.Modules.pushforward f).map g) =
    globalHomEquiv X.ringCatSheaf M g := by
  change (g.val.app (op ⊤)) ((f.app ⊤) 1) = (g.val.app (op ⊤)) (1 : Γ(X,⊤))
  rw [map_one]
  rfl

lemma globalHom_push_bijective (M : X.Modules) :
    Function.Bijective (fun g : schemeUnit X ⟶ M =>
      structureMap f ≫ (Scheme.Modules.pushforward f).map g) := by
  constructor
  · intro a b h
    apply (globalHomEquiv X.ringCatSheaf M).injective
    exact (globalHom_push f M a).symm.trans
      ((congrArg (globalHomEquiv Y.ringCatSheaf _) h).trans (globalHom_push f M b))
  · intro b
    obtain ⟨a, ha⟩ := (globalHomEquiv X.ringCatSheaf M).surjective
      (globalHomEquiv Y.ringCatSheaf ((Scheme.Modules.pushforward f).obj M) b)
    refine ⟨a, ?_⟩
    apply (globalHomEquiv Y.ringCatSheaf _).injective
    exact (globalHom_push f M a).trans ha

instance pushforward_flasque (M : X.Modules)
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)] :
    TopCat.Sheaf.IsFlasque
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj M)) :=
  TopCat.Sheaf.IsFlasque.pushforward_isFlasque
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) f.base

local instance : HasExt.{u+1} X.Modules := HasExt.standard _
local instance : HasExt.{u+1} Y.Modules := HasExt.standard _

variable [PreservesFiniteColimits (Scheme.Modules.pushforward f)]

def cohomologyMap (M : X.Modules) (n : ℕ) :
    Ext.{u+1} (C := X.Modules) (schemeUnit X) M n →+
      Ext.{u+1} (C := Y.Modules) (schemeUnit Y)
        ((Scheme.Modules.pushforward f).obj M) n :=
  PiExponentSeshadri.ExtSectionComparison.mapFrom
    (Scheme.Modules.pushforward f) (structureMap f) M n

theorem cohomologyMap_bijective (M : X.Modules) (n : ℕ) :
    Function.Bijective (cohomologyMap f M n) := by
  let : EnoughInjectives X.Modules :=
    PiExponentSeshadri.ModuleGrothendieck.enoughInjectives X.ringCatSheaf
  apply PiExponentSeshadri.ExtSectionComparison.mapFrom_bijective
  · exact globalHom_push_bijective f
  · intro I hI q x
    let : Injective (C := SheafOfModules X.ringCatSheaf) I := hI
    let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj I) :=
      PiExponentSeshadri.ModuleFlasque.injective_isFlasque X.ringCatSheaf I
    exact flasque_ext_zero Y.ringCatSheaf q ((Scheme.Modules.pushforward f).obj I) x

def cohomologyEquiv (M : X.Modules) (n : ℕ) :
    Ext.{u+1} (C := X.Modules) (schemeUnit X) M n ≃+
      Ext.{u+1} (C := Y.Modules) (schemeUnit Y)
        ((Scheme.Modules.pushforward f).obj M) n :=
  AddEquiv.ofBijective (cohomologyMap f M n) (cohomologyMap_bijective f M n)

theorem ext_zero_iff (M : X.Modules) (n : ℕ) :
    (∀ x : Ext.{u+1} (C := X.Modules) (schemeUnit X) M n, x = 0) ↔
      (∀ x : Ext.{u+1} (C := Y.Modules) (schemeUnit Y)
        ((Scheme.Modules.pushforward f).obj M) n, x = 0) := by
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := (cohomologyEquiv f M n).surjective x
    rw [h y, map_zero]
  · intro h x
    apply (cohomologyEquiv f M n).injective
    rw [map_zero]
    exact h _

def closedCohomologyEquiv {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsClosedImmersion f] (M : X.Modules) (n : ℕ) :
    Ext.{1} (C := X.Modules) (schemeUnit X) M n ≃+
      Ext.{1} (C := Y.Modules) (schemeUnit Y)
        ((Scheme.Modules.pushforward f).obj M) n :=
  cohomologyEquiv f M n

end PiExponent.ClosedImmersionSerreTransfer

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.AmpleGlobalGeneration
section
namespace OAI

namespace PiExponent.AmpleGlobalGeneration
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CoherentAffineFinite
variable {X : Scheme.{0}}

theorem sectionMultiply_isIso_restrict (M : X.Modules) {L : X.Modules}
    (s : structureSheaf X ⟶ L) (U : X.Opens)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map s)] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (moduleSectionMultiplyRight M s)) := by
  let R := Scheme.Modules.restrictFunctor U.ι
  have h : IsIso (R.map (moduleTensorMap (𝟙 M) s)) := by
    apply (isIso_comp_right_iff _ (moduleTensorRestrict U M L).hom).mp
    rw [moduleTensorRestrict_natural]
    infer_instance
  change IsIso (R.map ((moduleTensorRightUnit M).inv ≫ moduleTensorMap (𝟙 M) s))
  rw [Functor.map_comp]
  infer_instance

theorem twistSection_isIso_restrict (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) (n : ℕ) :
    IsIso ((Scheme.Modules.restrictFunctor (sectionOpen X s).ι).map
      ((moduleTwistSection L s n).app M)) := by
  have : IsIso ((Scheme.Modules.restrictFunctor (sectionOpen X s).ι).map s) :=
    PiExponentSeshadri.SectionOpens.isIso_restrict_isoOpen s
  induction n with
  | zero => change IsIso ((Scheme.Modules.restrictFunctor (sectionOpen X s).ι).map (𝟙 M)); infer_instance
  | succ n ih =>
    change IsIso ((Scheme.Modules.restrictFunctor (sectionOpen X s).ι).map
      (((moduleTwistSection L s n).app M) ≫
        moduleSectionMultiplyRight ((moduleTwistFunctor L n).obj M) s))
    rw [Functor.map_comp]
    have := sectionMultiply_isIso_restrict ((moduleTwistFunctor L n).obj M) s (sectionOpen X s)
    infer_instance

lemma openSectionEquiv_restrict_from_top (M : X.Modules) (U : X.Opens)
    (z : Γ(M,⊤)) :
    openSectionEquiv M U (restrictSection U.ι ((moduleSectionEquiv M).symm z)) =
      M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op z := by
  rw [openSectionEquiv_restrict]
  have h := section_value_natural ((moduleSectionEquiv M).symm z)
    (homOfLE (show U ≤ ⊤ from le_top))
  rw [← moduleSectionEquiv_apply, Equiv.apply_symm_apply] at h
  exact h.symm

lemma openSectionEquiv_postcomp {M N : X.Modules} (f : M ⟶ N) (U : X.Opens)
    (a : structureSheaf U.toScheme ⟶ M.restrict U.ι) :
    openSectionEquiv N U (a ≫ (Scheme.Modules.restrictFunctor U.ι).map f) =
      f.app U (openSectionEquiv M U a) := by
  change N.presheaf.map (eqToHom U.ι_image_top.symm).op
    (f.app (U.ι ''ᵁ ⊤) (a.app ⊤ (1 : Γ(U.toScheme,⊤)))) =
    f.app U (M.presheaf.map (eqToHom U.ι_image_top.symm).op
      (a.app ⊤ (1 : Γ(U.toScheme,⊤))))
  exact (congr($(f.mapPresheaf.naturality (eqToHom U.ι_image_top.symm).op)
    (a.app ⊤ (1 : Γ(U.toScheme,⊤))))).symm

theorem affine_local_generators (M : X.Modules) [M.IsFinitePresentation]
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ σ : (M.restrict U.ι).GeneratingSections, σ.IsFiniteType := by
  have : IsAffine U.toScheme := hU
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  have := affine_sections_finite_of_localGenerators (M.restrict U.ι)
    ((locallyFinitelyGenerated_of_finitePresentation M).restrict U.ι)
  exact affine_exists_finite_generators (M.restrict U.ι)

theorem eventual_global_generators_of_section_cover [NoetherianSpace X]
    (L : LineBundle X) (M : X.Modules) [M.IsFinitePresentation]
    {ι : Type} [Finite ι] (s : ι → (structureSheaf X ⟶ L.sheaf))
    (hcover : (⨆ i, sectionOpen X (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (sectionOpen X (s i))) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : ((moduleTwistFunctor L n).obj M).GeneratingSections, G.IsFiniteType := by
  classical
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  let U (i : ι) := sectionOpen X (s i)
  choose σ hσ using fun i => affine_local_generators M (U i) (haffine i)
  let (i : ι) : (σ i).IsFiniteType := hσ i
  let (i : ι) : Finite (σ i).I := (hσ i).finite
  let a (i : ι) (j : (σ i).I) :=
    (M.restrict (U i).ι).unitHomEquiv.symm ((σ i).s j)
  let x (i : ι) (j : (σ i).I) : Γ(M,U i) := openSectionEquiv M (U i) (a i j)
  choose d hd using fun ij : Σ i, (σ i).I =>
    PiExponent.TwistGlobalExtension.global_twist_extension_native L (s ij.1) M (x ij.1 ij.2)
  let : Fintype (Σ i, (σ i).I) := Fintype.ofFinite _
  let N := Finset.univ.sup d
  refine ⟨N, fun n hn => ?_⟩
  let Q := (moduleTwistFunctor L n).obj M
  have hn' (ij : Σ i, (σ i).I) : d ij ≤ n :=
    (Finset.le_sup (f := d) (Finset.mem_univ ij)).trans hn
  choose z hz using fun ij : Σ i, (σ i).I => hd ij n (hn' ij)
  let f (i : ι) : M.restrict (U i).ι ⟶ Q.restrict (U i).ι :=
    (Scheme.Modules.restrictFunctor (U i).ι).map ((moduleTwistSection L (s i) n).app M)
  have hf (i : ι) : IsIso (f i) := twistSection_isIso_restrict L (s i) M n
  let τ (i : ι) : (Q.restrict (U i).ι).GeneratingSections :=
    SheafOfModules.GeneratingSections.equivOfIso
      (@asIso _ _ _ _ (f i) (hf i)) (σ i)
  let (i : ι) : (τ i).IsFiniteType := ⟨(hσ i).finite⟩
  let t (i : ι) (j : (τ i).I) : GlobalSections X Q :=
    (moduleSectionEquiv Q).symm (z ⟨i,j⟩)
  have ht (i : ι) (j : (τ i).I) : restrictSection (U i).ι (t i j) =
      (Q.restrict (U i).ι).unitHomEquiv.symm ((τ i).s j) := by
    apply (openSectionEquiv Q (U i)).injective
    change openSectionEquiv Q (U i)
      (restrictSection (U i).ι ((moduleSectionEquiv Q).symm (z ⟨i,j⟩))) =
      openSectionEquiv Q (U i) ((Q.restrict (U i).ι).unitHomEquiv.symm
        (SheafOfModules.sectionsMap (f i) ((σ i).s j)))
    erw [openSectionEquiv_restrict_from_top, ← SheafOfModules.unitHomEquiv_symm_comp]
    erw [openSectionEquiv_postcomp]
    exact hz ⟨i,j⟩
  exact PiExponent.GlueGlobalGenerators.exists_finite_global_generators Q U hcover τ t ht

theorem ample_power_eventual_global_generators [NoetherianSpace X]
    (L : LineBundle X) (hL : L.IsAmple) (M : X.Modules) [M.IsFinitePresentation] :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : ((moduleTwistFunctor (L.pow d) n).obj M).GeneratingSections, G.IsFiniteType := by
  obtain ⟨d, hd, l, s, hcover, haffine, _⟩ := L.ample_common_degree_cover hL
  exact ⟨d, hd, eventual_global_generators_of_section_cover (L.pow d) M s hcover haffine⟩

end
end PiExponent.AmpleGlobalGeneration

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.TwistPresentations
section
namespace OAI

namespace PiExponent.GeometrySupport.TwistPresentations
noncomputable section
universe w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry

private abbrev schemeUnit (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

variable {X : Scheme.{0}}

def twistShiftIso (L : LineBundle X) (M : X.Modules) (n0 n : ℕ) :
    (moduleTwistFunctor L n).obj ((moduleTwistFunctor L n0).obj M) ≅
      (moduleTwistFunctor L (n0+n)).obj M :=
  eqToIso (by rw [moduleTwistFunctor_add]; rfl)

def twistFreeIsoBiproduct [HasFiniteBiproducts X.Modules]
    (L : LineBundle X) (n : ℕ) (I : Type) [Fintype I] :
    (moduleTwistFunctor L n).obj (SheafOfModules.free (R := X.ringCatSheaf) I) ≅
      ⨁ (fun _ : I => modulePow X L.sheaf n) :=
  (moduleTwistFunctor L n).mapIso
      (biproduct.isoCoproduct (fun _ : I => structureSheaf X)).symm ≪≫
    (moduleTwistFunctor L n).mapBiproduct (fun _ : I => structureSheaf X) ≪≫
    biproduct.mapIso (fun _ : I => moduleTwistUnitIso L n)

variable (L : LineBundle X) {M : X.Modules} {n0 : ℕ}
    (s : ((moduleTwistFunctor L n0).obj M).GeneratingSections)

abbrev presentationKernel : X.Modules := kernel (C := X.Modules) s.π

abbrev presentationMiddle (n : ℕ) : X.Modules :=
  (moduleTwistFunctor L n).obj (SheafOfModules.free s.I)

def presentationLeft (n : ℕ) :
    (moduleTwistFunctor L n).obj (presentationKernel L s) ⟶ presentationMiddle L s n :=
  (moduleTwistFunctor L n).map (kernel.ι (C := X.Modules) s.π)

def presentationRight (n : ℕ) :
    presentationMiddle L s n ⟶ (moduleTwistFunctor L (n0+n)).obj M :=
  (moduleTwistFunctor L n).map s.π ≫ (twistShiftIso L M n0 n).hom

theorem presentation_comp_zero (n : ℕ) :
    presentationLeft L s n ≫ presentationRight L s n = 0 := by
  unfold presentationLeft presentationRight
  erw [← Category.assoc, ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]

theorem presentation_shortExact (n : ℕ) :
    (ShortComplex.mk (presentationLeft L s n) (presentationRight L s n)
      (presentation_comp_zero L s n)).ShortExact := by
  have : Epi s.π := s.epi
  have hbase : (ShortComplex.kernelSequence (C := X.Modules) s.π).ShortExact := {
    exact := ShortComplex.kernelSequence_exact s.π
    mono_f := equalizer.ι_mono (C := X.Modules) (f := s.π)
    epi_g := s.epi }
  have : Functor.PreservesZeroMorphisms (C := X.Modules) (D := X.Modules)
      (moduleTwistFunctor L n) := inferInstance
  let T := (ShortComplex.kernelSequence (C := X.Modules) s.π).map (moduleTwistFunctor L n)
  let e : T ≅ ShortComplex.mk (presentationLeft L s n) (presentationRight L s n)
      (presentation_comp_zero L s n) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (twistShiftIso L M n0 n)
      (by
        simp only [presentationLeft]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
      (by
        simp only [presentationRight]
        exact Category.id_comp _)
  exact ShortComplex.shortExact_of_iso e (moduleTwistFunctor_shortExact L n _ hbase)

theorem presentationKernel_isFinitePresentation [IsLocallyNoetherian X]
    [M.IsFinitePresentation] [s.IsFiniteType] : (presentationKernel L s).IsFinitePresentation := by
  have := PiExponent.FiniteGlobalPresentation.moduleTwist_isFinitePresentation L n0 M
  let : ((moduleTwistFunctor L n0).obj M).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((moduleTwistFunctor L n0).obj M)).choose.isQuasicoherent
  exact PiExponent.FiniteGlobalPresentation.kernel_generators_isFinitePresentation _ s

theorem presentationMiddle_ext_zero [HasExt.{w} X.Modules]
    (L : LineBundle X) {M : X.Modules} {n0 : ℕ}
    (s : ((moduleTwistFunctor L n0).obj M).GeneratingSections) [hs : s.IsFiniteType]
    (A : X.Modules)
    (hpow : ∀ n q, 0 < q → ∀ x : Ext.{w} A (modulePow X L.sheaf n) q, x = 0)
    (n q : ℕ) (hq : 0 < q) (x : Ext.{w} A (presentationMiddle L s n) q) : x = 0 := by
  let : Finite s.I := hs.finite
  let : Fintype s.I := Fintype.ofFinite s.I
  let : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let e := twistFreeIsoBiproduct L n s.I
  let e' := (extFunctorObj A q).mapIso e
  apply (ConcreteCategory.bijective_of_isIso e'.hom).injective
  change e'.hom x = e'.hom 0
  rw [map_zero]
  exact SerreDimensionShift.ext_eq_zero_of_biproduct A
    (biproduct.isBilimit (fun _ : s.I => modulePow X L.sheaf n)) q
    (fun _ => hpow n q hq) (e'.hom x)

def coherentTwistFamily (L : LineBundle X)
    (M : {M : X.Modules // M.IsFinitePresentation}) (n : ℕ) : X.Modules :=
  (moduleTwistFunctor L n).obj M.val

def acyclicPresentationOfGenerators [IsLocallyNoetherian X] [HasExt.{w} X.Modules]
    (L : LineBundle X) (M : {M : X.Modules // M.IsFinitePresentation}) (n0 : ℕ)
    (s : ((moduleTwistFunctor L n0).obj M.val).GeneratingSections) [s.IsFiniteType]
    (hpow : ∀ n q, 0 < q →
      ∀ x : Ext.{w} (C := X.Modules) (schemeUnit X) (modulePow X L.sheaf n) q, x = 0) :
    SerreDimensionShift.AcyclicPresentation.{w} (C := X.Modules) (schemeUnit X)
      (coherentTwistFamily L) M := by
  have : M.val.IsFinitePresentation := M.property
  exact {
    kernel := ⟨presentationKernel L s, presentationKernel_isFinitePresentation L s⟩
    shift := n0
    middle := presentationMiddle L s
    left := presentationLeft L s
    right := presentationRight L s
    comp_zero := presentation_comp_zero L s
    shortExact := presentation_shortExact L s
    acyclic := presentationMiddle_ext_zero L s (schemeUnit X) hpow }

end
end PiExponent.GeometrySupport.TwistPresentations

end OAI
end
