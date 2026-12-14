-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B035
import OAI.Cluster.B026
import OAI.Cluster.B045
import OAI.Cluster.B040
import OAI.Cluster.B043

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineCharts
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectiveLine

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open PiExponentSeshadri.Projective
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (F : Type u) [CommRing F]

instance boolChartVariablesUnique (i : Bool) : Unique (ChartVariables i) where
  default := ⟨!i, by cases i <;> decide⟩
  uniq j := by
    apply Subtype.ext
    rcases j with ⟨j, hj⟩
    cases i <;> cases j <;> simp_all

def lineEvaluation (i : Bool) : MvPolynomial Bool F →+* Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then 1 else Polynomial.X)

@[simp] theorem lineEvaluation_X (i j : Bool) :
    lineEvaluation F i (MvPolynomial.X j) = if j = i then 1 else Polynomial.X := by
  simp [lineEvaluation]

@[simp] theorem lineEvaluation_C (i : Bool) (r : F) :
    lineEvaluation F i (MvPolynomial.C r) = Polynomial.C r := by
  simp [lineEvaluation]

def chartRingEquiv (i : Bool) : PolyChart (R := F) i ≃+* Polynomial F :=
  (polynomialChartEquiv i).trans
    (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)).toRingEquiv

lemma unique_dehomogenize (i : Bool) :
    (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)).toRingHom.comp
      (dehomogenize (R := F) i) = lineEvaluation F i := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [dehomogenize, MvPolynomial.uniqueAlgEquiv_apply]
  · intro j
    by_cases h : j = i
    · subst j
      simp
    · simp [dehomogenize, h, MvPolynomial.uniqueAlgEquiv_apply]

lemma chartRingEquiv_eq_evalAway (i : Bool) :
    (chartRingEquiv F i).toRingHom =
      evalAway (𝒜 := PolyGrade F Bool) (lineEvaluation F i) (MvPolynomial.X i)
        (by simp) := by
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (poly_X_mem (R := F) i) x
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i))
    (chartToPoly i (Away.mk _ (poly_X_mem (R := F) i) n p hp)) = _
  rw [chartToPoly_mk]
  have h := RingHom.congr_fun (unique_dehomogenize F i) p
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)) (dehomogenize i p) = _ at h
  rw [h]
  symm
  simpa using evalAway_mk_clear (lineEvaluation F i) (poly_X_mem (R := F) i)
    (by simp) n p hp

def chartMap (i : Bool) : Spec (CommRingCat.of (Polynomial F)) ⟶ projectiveLine F :=
  Spec.map (CommRingCat.ofHom (chartRingEquiv F i).toRingHom) ≫
    Proj.awayι (PolyGrade F Bool) (MvPolynomial.X i) (poly_X_mem i) (by decide)

instance chartRingEquiv_isIso (i : Bool) :
    IsIso (CommRingCat.ofHom (chartRingEquiv F i).toRingHom) :=
  (chartRingEquiv F i).toCommRingCatIso.isIso_hom

instance chartMap_isOpenImmersion (i : Bool) : IsOpenImmersion (chartMap F i) := by
  unfold chartMap
  infer_instance

lemma chartMap_eq_fromUnitCoordinate (i : Bool) :
    chartMap F i = fromUnitCoordinate (𝒜 := PolyGrade F Bool)
      (lineEvaluation F i) (by decide) (poly_X_mem i) (by simp) := by
  unfold chartMap fromUnitCoordinate
  rw [chartRingEquiv_eq_evalAway]

@[simp] lemma chartMap_opensRange (i : Bool) :
    (chartMap F i).opensRange = Proj.basicOpen (PolyGrade F Bool) (MvPolynomial.X i) := by
  unfold chartMap
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

lemma chartMap_cover : (⨆ i : Bool, (chartMap F i).opensRange) = ⊤ := by
  simp only [chartMap_opensRange]
  exact standardChart_cover

lemma chartMap_preimage (i j : Bool) :
    chartMap F i ⁻¹ᵁ Proj.basicOpen (PolyGrade F Bool) (MvPolynomial.X j) =
      PrimeSpectrum.basicOpen (if j = i then (1 : Polynomial F) else Polynomial.X) := by
  rw [chartMap_eq_fromUnitCoordinate, fromUnitCoordinate_preimage _ (poly_X_mem i)
    (by simp) (by simp) (by decide) (poly_X_mem j), lineEvaluation_X]

lemma chartMap_preimage_other (i : Bool) :
    chartMap F i ⁻¹ᵁ (chartMap F (!i)).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial F) := by
  rw [chartMap_opensRange, chartMap_preimage]
  cases i <;> simp <;> rfl

@[reassoc] lemma chartMap_structureMap (i : Bool) :
    chartMap F i ≫ structureMap F = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  unfold chartMap structureMap
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (chartRingEquiv F i) (chartConstants i r) = Polynomial.C r
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i))
    (chartToPoly i (chartConstants i r)) = _
  simp [MvPolynomial.uniqueAlgEquiv_apply]

end PiExponent.ProjectiveLine

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineReciprocal
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectiveLine

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open PiExponentSeshadri.Projective
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (F : Type u) [CommRing F]

private def inverseCoordinateUnit : (LaurentPolynomial F)ˣ where
  val := LaurentPolynomial.T (-1)
  inv := LaurentPolynomial.T 1
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

private lemma zeroEvaluation_eq :
    (zeroPolynomialMap F).comp (lineEvaluation F false) =
      MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun j : Bool => if j = false then 1 else LaurentPolynomial.T 1) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [zeroPolynomialMap]
  · intro j
    cases j <;> simp [zeroPolynomialMap]

private lemma infinityEvaluation_eq :
    (infinityPolynomialMap F).comp (lineEvaluation F true) =
      MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun j : Bool => LaurentPolynomial.T (-1) *
          (if j = false then 1 else LaurentPolynomial.T 1)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, lineEvaluation_C, infinityPolynomialMap_C, MvPolynomial.eval₂Hom_C]
  · intro j
    simp only [RingHom.comp_apply, lineEvaluation_X, MvPolynomial.eval₂Hom_X']
    cases j with
    | false =>
      change infinityPolynomialMap F Polynomial.X = LaurentPolynomial.T (-1) * 1
      rw [infinityPolynomialMap_X, mul_one]
    | true =>
      change infinityPolynomialMap F 1 = LaurentPolynomial.T (-1) * LaurentPolynomial.T 1
      rw [map_one, ← LaurentPolynomial.T_add]
      norm_num

@[reassoc] theorem reciprocalChart_compatibility :
    zeroChartOverlap F ≫ chartMap F false =
      infinityChartOverlap F ≫ chartMap F true := by
  unfold zeroChartOverlap infinityChartOverlap
  rw [chartMap_eq_fromUnitCoordinate, chartMap_eq_fromUnitCoordinate,
    fromUnitCoordinate_natural, fromUnitCoordinate_natural]
  let f := (zeroPolynomialMap F).comp (lineEvaluation F false)
  let g := (infinityPolynomialMap F).comp (lineEvaluation F true)
  have hf : IsUnit (f (MvPolynomial.X false)) := by simp [f, zeroPolynomialMap]
  have hg : IsUnit (g (MvPolynomial.X false)) := by
    simpa [g, infinityPolynomialMap] using LaurentPolynomial.isUnit_T (R := F) (-1)
  have hg' : IsUnit (g (MvPolynomial.X true)) := by simp [g, infinityPolynomialMap]
  have H : ∀ n p, p ∈ PolyGrade F Bool n →
      g p = (inverseCoordinateUnit F : LaurentPolynomial F) ^ n * f p := by
    intro n p hp
    change ((infinityPolynomialMap F).comp (lineEvaluation F true)) p = _
    rw [infinityEvaluation_eq]
    change MvPolynomial.eval₂ _ _ p = _
    rw [homogeneous_eval₂_scale hp]
    congr 1
    exact (RingHom.congr_fun (zeroEvaluation_eq F) p).symm
  exact (fromUnitCoordinate_scale (𝒜 := PolyGrade F Bool) f (by decide)
    (poly_X_mem false) hf g hg (inverseCoordinateUnit F) H).trans
      (fromUnitCoordinate_eq (𝒜 := PolyGrade F Bool) g (by decide) (by decide)
        (poly_X_mem false) (poly_X_mem true) hg hg')

theorem reciprocalChart_isPullback :
    CategoryTheory.IsPullback (infinityChartOverlap F) (zeroChartOverlap F)
      (chartMap F true) (chartMap F false) := by
  apply IsOpenImmersion.isPullback
  · exact reciprocalChart_compatibility F
  · rw [← show (!false) = true from rfl, chartMap_preimage_other,
      zeroChartOverlap_opensRange]

def affineChartCover : (projectiveLine F).OpenCover where
  I₀ := Bool
  X _ := Spec (CommRingCat.of (Polynomial F))
  f := chartMap F
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstance⟩
    intro x
    have hx : x ∈ (⨆ i : Bool, (chartMap F i).opensRange) := by
      rw [chartMap_cover]
      trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
    exact ⟨i, hi⟩

end PiExponent.ProjectiveLine

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationProper
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open scoped Polynomial
open AlgebraicGeometry CategoryTheory
open PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)

def parameterOverlapProjection : Spec (.of (parameterLaurentChart f hf)) ⟶
    Spec (.of (LaurentPolynomial F)) :=
  letI := parameterLaurentAlgebra f hf
  Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial F) (parameterLaurentChart f hf)))

@[reassoc] theorem zeroOverlap_projection :
    zeroOverlap f hf ≫ parameterChartProjection f hf =
      parameterOverlapProjection f hf ≫ ProjectiveLine.zeroChartOverlap F := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  let := parameterLaurent_scalarTower f hf
  unfold zeroOverlap parameterChartProjection parameterOverlapProjection
    ProjectiveLine.zeroChartOverlap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply F[X] (LaurentPolynomial F) E p

@[reassoc] theorem infinityOverlap_projection :
    infinityOverlap f hf ≫ parameterChartProjection f⁻¹ (transcendental_inverse f hf) =
      parameterOverlapProjection f hf ≫ ProjectiveLine.infinityChartOverlap F := by
  let := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
  let := parameterLaurentAlgebra f hf
  unfold infinityOverlap parameterChartProjection parameterOverlapProjection
    ProjectiveLine.infinityChartOverlap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    apply Subtype.ext
    change algebraMap F[X] E (Polynomial.C c) =
      parameterLaurentMap f hf (ProjectiveLine.infinityPolynomialMap F (Polynomial.C c))
    rw [parameterPolynomialAlgebra_map]
    simp [parameterLaurentMap, LaurentPolynomial.eval₂_C]
  · apply Subtype.ext
    change algebraMap F[X] E Polynomial.X =
      parameterLaurentMap f hf (ProjectiveLine.infinityPolynomialMap F Polynomial.X)
    rw [parameterPolynomialAlgebra_map]
    simp

def parameterCurveProjection : parameterCurve f hf ⟶ ProjectiveLine.projectiveLine F :=
  Limits.pushout.desc
    (parameterChartProjection f hf ≫ ProjectiveLine.chartMap F false)
    (parameterChartProjection f⁻¹ (transcendental_inverse f hf) ≫
      ProjectiveLine.chartMap F true) (by
      rw [zeroOverlap_projection_assoc, infinityOverlap_projection_assoc]
      rw [ProjectiveLine.reciprocalChart_compatibility])

@[reassoc] theorem zeroChart_projection :
    zeroChartInclusion f hf ≫ parameterCurveProjection f hf =
      parameterChartProjection f hf ≫ ProjectiveLine.chartMap F false :=
  Limits.pushout.inl_desc _ _ _

@[reassoc] theorem infinityChart_projection :
    infinityChartInclusion f hf ≫ parameterCurveProjection f hf =
      parameterChartProjection f⁻¹ (transcendental_inverse f hf) ≫
        ProjectiveLine.chartMap F true :=
  Limits.pushout.inr_desc _ _ _

theorem parameterCurveProjection_preimage_zero :
    parameterCurveProjection f hf ⁻¹ᵁ (ProjectiveLine.chartMap F false).opensRange =
      (zeroChartInclusion f hf).opensRange := by
  ext x
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change parameterCurveProjection f hf (zeroChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F false).opensRange ↔
        zeroChartInclusion f hf q ∈ Set.range (zeroChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, zeroChart_projection, Scheme.Hom.comp_apply]
    exact iff_of_true ⟨_, rfl⟩ ⟨q, rfl⟩
  · change parameterCurveProjection f hf (infinityChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F false).opensRange ↔
        infinityChartInclusion f hf q ∈ Set.range (zeroChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, infinityChart_projection, Scheme.Hom.comp_apply,
      infinityChart_mem_zero_iff]
    change parameterChartProjection f⁻¹ (transcendental_inverse f hf) q ∈
      (ProjectiveLine.chartMap F true ⁻¹ᵁ (ProjectiveLine.chartMap F (!true)).opensRange) ↔ _
    rw [ProjectiveLine.chartMap_preimage_other]
    let := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
    change q ∈ PrimeSpectrum.basicOpen
      (algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf)) Polynomial.X) ↔ _
    rw [infinityOverlap_range]
    rfl

theorem parameterCurveProjection_preimage_infinity :
    parameterCurveProjection f hf ⁻¹ᵁ (ProjectiveLine.chartMap F true).opensRange =
      (infinityChartInclusion f hf).opensRange := by
  ext x
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change parameterCurveProjection f hf (zeroChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F true).opensRange ↔
        zeroChartInclusion f hf q ∈ Set.range (infinityChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, zeroChart_projection, Scheme.Hom.comp_apply,
      zeroChart_mem_infinity_iff]
    change parameterChartProjection f hf q ∈
      (ProjectiveLine.chartMap F false ⁻¹ᵁ (ProjectiveLine.chartMap F (!false)).opensRange) ↔ _
    rw [ProjectiveLine.chartMap_preimage_other]
    let := parameterPolynomialAlgebra f hf
    change q ∈ PrimeSpectrum.basicOpen
      (algebraMap F[X] (parameterChart f hf) Polynomial.X) ↔ _
    rw [zeroOverlap_range]
    rfl
  · change parameterCurveProjection f hf (infinityChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F true).opensRange ↔
        infinityChartInclusion f hf q ∈ Set.range (infinityChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, infinityChart_projection, Scheme.Hom.comp_apply]
    exact iff_of_true ⟨_, rfl⟩ ⟨q, rfl⟩

theorem zeroChartProjection_isPullback :
    IsPullback (zeroChartInclusion f hf) (parameterChartProjection f hf)
      (parameterCurveProjection f hf) (ProjectiveLine.chartMap F false) :=
  (IsOpenImmersion.isPullback _ _ _ _ (zeroChart_projection f hf)
    (parameterCurveProjection_preimage_zero f hf)).flip

theorem infinityChartProjection_isPullback :
    IsPullback (infinityChartInclusion f hf)
      (parameterChartProjection f⁻¹ (transcendental_inverse f hf))
      (parameterCurveProjection f hf) (ProjectiveLine.chartMap F true) :=
  (IsOpenImmersion.isPullback _ _ _ _ (infinityChart_projection f hf)
    (parameterCurveProjection_preimage_infinity f hf)).flip

instance parameterCurveProjection_isFinite [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsFinite (parameterCurveProjection f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let hAffine := AlgebraicGeometry.IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop.{u}
  let : IsZariskiLocalAtTarget (@AlgebraicGeometry.IsFinite.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hAffine
  apply IsZariskiLocalAtTarget.of_openCover (P := @AlgebraicGeometry.IsFinite.{u})
    (ProjectiveLine.affineChartCover F)
  intro i
  cases i
  · change IsFinite (Limits.pullback.snd (parameterCurveProjection f hf)
      (ProjectiveLine.chartMap F false))
    rw [← (zeroChartProjection_isPullback f hf).isoPullback_inv_snd]
    infer_instance
  · change IsFinite (Limits.pullback.snd (parameterCurveProjection f hf)
      (ProjectiveLine.chartMap F true))
    rw [← (infinityChartProjection_isPullback f hf).isoPullback_inv_snd]
    infer_instance

def parameterCurveStructureMap : parameterCurve f hf ⟶ Spec (.of F) :=
  parameterCurveProjection f hf ≫ ProjectiveLine.structureMap F

instance parameterCurveStructureMap_isProper [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsProper (parameterCurveStructureMap f hf) := by
  unfold parameterCurveStructureMap
  infer_instance

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyCharts
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry.BaseSections

section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}

def Sections (_k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) := OpenSections M U
instance (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    AddCommGroup (Sections k M U) := inferInstanceAs (AddCommGroup (OpenSections M U))
instance globalModule (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module Γ(X,⊤) (Sections k M U) := inferInstanceAs (Module Γ(X,⊤) (OpenSections M U))
instance baseModule (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module K (Sections k M U) := Module.compHom (OpenSections M U) k

def res (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    Sections k M V →ₗ[K] Sections k M U where
  toFun := openRestriction M h
  map_add' := map_add _
  map_smul' r m := (openRestriction M h).map_smul (k r) m

def congr (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U = V) :
    Sections k M U ≃ₗ[K] Sections k M V := by
  subst V
  exact LinearEquiv.refl K _

lemma congr_res (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U = V)
    (m : Sections k M ⊤) : congr k M h (res k M (show U ≤ ⊤ from le_top) m) = res k M (show V ≤ ⊤ from le_top) m := by
  subst V
  rfl

lemma congr_naturality (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U V U' V' : X.Opens} (eU : U = U') (eV : V = V')
    (h : U ≤ V) (h' : U' ≤ V') (m : Sections k M V) :
    congr k M eU (res k M h m) = res k M h' (congr k M eV m) := by
  subst U' V'
  rfl

def restrictEquiv (k : K →+* Γ(X,⊤)) (M : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] (U : Y.Opens) :
    Sections (f.appTop.hom.comp k) (M.restrict f) U ≃ₗ[K]
      Sections k M (f ''ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' r m := (restrictedOpenSections M f U).map_smul (k r) m

lemma restrictEquiv_res (k : K →+* Γ(X,⊤)) (M : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] {U V : Y.Opens} (h : U ≤ V)
    (m : Sections (f.appTop.hom.comp k) (M.restrict f) V) :
    restrictEquiv k M f U (res _ _ h m) =
      res k M (f.image_mono h) (restrictEquiv k M f V m) := rfl

lemma chart_image_top (U : X.Opens) : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]

lemma chart_image_preimage (U V : X.Opens) : U.ι ''ᵁ U.ι ⁻¹ᵁ V = U ⊓ V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

def chartTop (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤ ≃ₗ[K] Sections k M U :=
  (restrictEquiv k M U.ι ⊤).trans (congr k M (chart_image_top U))

def chartOverlap (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) (U.ι ⁻¹ᵁ V) ≃ₗ[K]
      Sections k M (U ⊓ V) :=
  (restrictEquiv k M U.ι (U.ι ⁻¹ᵁ V)).trans
    (congr k M (chart_image_preimage U V))

lemma chartRestriction (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens)
    (m : Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤) :
    chartOverlap k M U V (res _ _ le_top m) =
      res k M (show U ⊓ V ≤ U from inf_le_left) (chartTop k M U m) := by
  change congr k M (chart_image_preimage U V)
    (restrictEquiv k M U.ι (U.ι ⁻¹ᵁ V) (res _ _ le_top m)) = _
  rw [restrictEquiv_res]
  exact congr_naturality k M (chart_image_preimage U V) (chart_image_top U)
    _ _ _

end

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [CommRing K] {X : Scheme.{0}}

@[instance_reducible]
def polynomialModule (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module K[X] (Sections k M U) :=
  Module.compHom (Sections k M U) (Polynomial.eval₂RingHom k t)

theorem polynomialTower (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    letI := polynomialModule k t M U
    IsScalarTower K K[X] (Sections k M U) := by
  let := polynomialModule k t M U
  apply IsScalarTower.of_algebraMap_smul
  intro r m
  change (Polynomial.eval₂RingHom k t) (Polynomial.C r) • (m : OpenSections M U) =
    k r • (m : OpenSections M U)
  simp

def polynomialRes (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules)
    {U V : X.Opens} (h : U ≤ V) :
    letI := polynomialModule k t M U
    letI := polynomialModule k t M V
    Sections k M V →ₗ[K[X]] Sections k M U := by
  letI := polynomialModule k t M U
  letI := polynomialModule k t M V
  exact { toFun := openRestriction M h
          map_add' := map_add _
          map_smul' := fun r m => (openRestriction M h).map_smul _ m }

theorem polynomial_localization [IsAffine X] (k : K →+* Γ(X,⊤))
    (t : Γ(X,⊤)) (M : X.Modules) [M.IsQuasicoherent] :
    letI := polynomialModule k t M ⊤
    letI := polynomialModule k t M (X.basicOpen t)
    IsLocalizedModule.Away (Polynomial.X : K[X])
      (polynomialRes k t M (X.basicOpen_le t)) := by
  let e := Polynomial.eval₂RingHom k t
  let : Algebra K[X] Γ(X,⊤) := e.toAlgebra
  let := polynomialModule k t M ⊤
  let := polynomialModule k t M (X.basicOpen t)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k M ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k M (X.basicOpen t)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let f : Sections k M ⊤ →ₗ[Γ(X,⊤)] Sections k M (X.basicOpen t) :=
    openRestriction M (X.basicOpen_le t)
  have he : algebraMap K[X] Γ(X,⊤) Polynomial.X = t := by
    change (Polynomial.eval₂RingHom k t) Polynomial.X = t
    simp
  let : IsLocalizedModule (.powers (algebraMap K[X] Γ(X,⊤) Polynomial.X)) f := by
    rw [he]
    exact affine_openRestriction_localize M t
  exact IsLocalizedModule.restrictScalars_powers (Polynomial.X : K[X]) f

theorem polynomial_finite [IsAffine X] (k : K →+* Γ(X,⊤))
    (t : Γ(X,⊤)) (L : LineBundle X)
    (h : (Polynomial.eval₂RingHom k t).Finite) :
    letI := polynomialModule k t L.sheaf ⊤
    Module.Finite K[X] (Sections k L.sheaf ⊤) := by
  let : Algebra K[X] Γ(X,⊤) := (Polynomial.eval₂RingHom k t).toAlgebra
  let : Module.Finite K[X] Γ(X,⊤) := h
  let := polynomialModule k t L.sheaf ⊤
  let : Module.Finite Γ(X,⊤) (Sections k L.sheaf ⊤) := L.affine_openSections_finite
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k L.sheaf ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  exact Module.Finite.trans Γ(X,⊤) (Sections k L.sheaf ⊤)

end PiExponentSeshadri.Geometry.BaseSections

namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}

def chartModuleEquiv (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {N : Y.Modules} (e : M.restrict f ≅ N) :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    OpenSections (M.restrict f) ⊤ ≃ₗ[Γ(X,⊤)] OpenSections N ⊤ := by
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let E := moduleIsoSections e ⊤
  exact { E.toEquiv with
    map_add' := E.map_add
    map_smul' := fun r m => E.map_smul (f.appTop r) m }

def chartModuleMap (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {N : Y.Modules} (e : M.restrict f ≅ N) :
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    OpenSections M ⊤ →ₗ[Γ(X,⊤)] OpenSections N ⊤ := by
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  exact (chartModuleEquiv M f e).toLinearMap ∘ₗ openImmersionTop M f

theorem chartModuleMap_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] {N : Y.Modules} (e : M.restrict f ≅ N)
    (t : Γ(X,⊤)) (ht : f.opensRange = X.basicOpen t) :
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    IsLocalizedModule.Away t (chartModuleMap M f e) := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let : IsLocalizedModule.Away t (openImmersionTop M f) :=
    openImmersionTop_localize M f t ht
  exact IsLocalizedModule.of_linearEquiv (.powers t) (openImmersionTop M f)
    (chartModuleEquiv M f e)

namespace BaseSections
variable {K : Type} [CommRing K]

def chartMap (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N) :
    Sections kX M ⊤ →ₗ[K] Sections kY N ⊤ := by
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  refine { toFun := chartModuleMap M f e
           map_add' := (chartModuleMap M f e).map_add
           map_smul' := ?_ }
  intro r m
  have h := (chartModuleMap M f e).map_smul (kX r) m
  change _ = (f.appTop (kX r)) • (chartModuleMap M f e m) at h
  exact h.trans (congrArg (fun c : Γ(Y,⊤) => c • chartModuleMap M f e m)
    (RingHom.congr_fun hk r))

lemma chartMap_smul (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N)
    (r : Γ(X,⊤)) (m : Sections kX M ⊤) :
    chartMap kX kY f hk M e (r • m) = f.appTop r • chartMap kX kY f hk M e m := by
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  exact (chartModuleMap M f e).map_smul r m

end BaseSections
end PiExponentSeshadri.Geometry

namespace PiExponentSeshadri.Geometry.BaseSections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}

lemma eval_transport (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) (hk : f.appTop.hom.comp kX = kY) (t : Γ(X,⊤))
    (p : K[X]) : f.appTop ((Polynomial.eval₂RingHom kX t) p) =
      (Polynomial.eval₂RingHom kY (f.appTop t)) p := by
  have h : f.appTop.hom.comp (Polynomial.eval₂RingHom kX t) =
      Polynomial.eval₂RingHom kY (f.appTop t) := by
    apply Polynomial.ringHom_ext
    · intro r
      simpa using RingHom.congr_fun hk r
    · simp
  exact RingHom.congr_fun h p

def chartPolynomialMap (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N) (t : Γ(X,⊤)) :
    letI := polynomialModule kX t M ⊤
    letI := polynomialModule kY (f.appTop t) N ⊤
    Sections kX M ⊤ →ₗ[K[X]] Sections kY N ⊤ := by
  letI := polynomialModule kX t M ⊤
  letI := polynomialModule kY (f.appTop t) N ⊤
  refine { toFun := chartMap kX kY f hk M e
           map_add' := (chartMap kX kY f hk M e).map_add
           map_smul' := ?_ }
  intro p m
  change chartMap kX kY f hk M e ((Polynomial.eval₂RingHom kX t) p • m) =
    (Polynomial.eval₂RingHom kY (f.appTop t)) p • chartMap kX kY f hk M e m
  rw [chartMap_smul, eval_transport kX kY f hk]

theorem chartPolynomialMap_localize [IsAffine X]
    (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) [M.IsQuasicoherent] {N : Y.Modules} (e : M.restrict f ≅ N)
    (t : Γ(X,⊤)) (ht : f.opensRange = X.basicOpen t) :
    letI := polynomialModule kX t M ⊤
    letI := polynomialModule kY (f.appTop t) N ⊤
    IsLocalizedModule.Away (Polynomial.X : K[X])
      (chartPolynomialMap kX kY f hk M e t) := by
  let : Algebra K[X] Γ(X,⊤) := (Polynomial.eval₂RingHom kX t).toAlgebra
  let := polynomialModule kX t M ⊤
  let := polynomialModule kY (f.appTop t) N ⊤
  let : Module Γ(X,⊤) (Sections kY N ⊤) :=
    Module.compHom (OpenSections N ⊤) f.appTop.hom
  let : IsScalarTower K[X] Γ(X,⊤) (Sections kX M ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections kY N ⊤) :=
    .of_algebraMap_smul (fun p m => by
      change f.appTop ((Polynomial.eval₂RingHom kX t) p) • (m : OpenSections N ⊤) =
        (Polynomial.eval₂RingHom kY (f.appTop t)) p • (m : OpenSections N ⊤)
      rw [eval_transport kX kY f hk])
  let F : Sections kX M ⊤ →ₗ[Γ(X,⊤)] Sections kY N ⊤ := chartModuleMap M f e
  have he : algebraMap K[X] Γ(X,⊤) Polynomial.X = t := by
    change (Polynomial.eval₂RingHom kX t) Polynomial.X = t
    simp
  let : IsLocalizedModule (.powers (algebraMap K[X] Γ(X,⊤) Polynomial.X)) F := by
    rw [he]
    exact chartModuleMap_localize M f e t ht
  have h := IsLocalizedModule.restrictScalars_powers (Polynomial.X : K[X]) F
  exact h
end PiExponentSeshadri.Geometry.BaseSections

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveModelPlaces
section
namespace OAI

noncomputable section
open scoped Polynomial nonZeroDivisors
namespace PiExponent.CurveModelPlaces
universe u
open CurveZeroPole CurveValuationCenter WeightedCurveDegree
open CurveNormalizationModel PlaceParameterModel
open AlgebraicGeometry CategoryTheory

theorem parameterValuationCenter_ne_bot
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    parameterValuationCenter f hf p.valuation p.constants_nonneg hp ≠ ⊥ := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective S (parameter p)
  have hbE : algebraMap S E b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have haE : algebraMap S E a ≠ 0 := by
    intro ha
    rw [ha, zero_div] at hab
    exact parameter_nonzero p hab.symm
  have hbval : 0 ≤ p.valuation (algebraMap S E b) :=
    parameterChart_mem_valuationSubring f hf p.valuation p.constants_nonneg hp b
  have hmul : parameter p * algebraMap S E b = algebraMap S E a :=
    (eq_div_iff hbE).mp hab.symm
  have hapos : 0 < p.valuation (algebraMap S E a) := by
    rw [← hmul, p.valuation.map_mul, parameter_value]
    exact lt_of_lt_of_le (by norm_num : (0 : WithTop ℤ) < 1)
      (le_add_of_nonneg_right hbval)
  have hamem : a ∈ parameterValuationCenter f hf p.valuation p.constants_nonneg hp :=
    (mem_parameterValuationCenter_iff f hf p.valuation p.constants_nonneg hp a).mpr hapos
  intro hzero
  rw [hzero, Ideal.mem_bot] at hamem
  exact haE (by rw [hamem, map_zero])

def chartCenter
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    IsDedekindDomain.HeightOneSpectrum (parameterChart f hf) where
  asIdeal := parameterValuationCenter f hf p.valuation p.constants_nonneg hp
  isPrime := inferInstance
  ne_bot := parameterValuationCenter_ne_bot f hf p hp

def chartValuation
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf)) :
    AddValuation E (WithTop ℤ) :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  primeFieldValuation (parameterChart f hf) E q

theorem valuation_eq_chartCenter
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    p.valuation = chartValuation f hf (chartCenter f hf p hp) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let q := parameterValuationCenter f hf p.valuation p.constants_nonneg hp
  let A := Localization.AtPrime q
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S
    (parameterValuationCenter_ne_bot f hf p hp) A
  change p.valuation = CurveLocalOrder.fractionAddValuation A E
  apply DVRValuationUnique.eq_fractionAddValuation p.valuation
  · exact parameterCenterLocal_nonneg f hf p.valuation p.constants_nonneg hp
  · intro a ha _
    exact parameterCenterLocal_positive f hf p.valuation p.constants_nonneg hp a ha
  · exact p.normalized

theorem chartValuation_nonneg
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf))
    (a : parameterChart f hf) : 0 ≤ chartValuation f hf q (a : E) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  exact primeFieldValuation_algebraMap_nonneg (parameterChart f hf) E q a

theorem chartValuation_positive_iff
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf))
    (a : parameterChart f hf) : 0 < chartValuation f hf q (a : E) ↔ a ∈ q.asIdeal := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  exact primeFieldValuation_positive_iff (parameterChart f hf) E q a

def chartPlace
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf)) :
    NormalizedPlace F E where
  valuation := chartValuation f hf q
  constants_nonneg c := by
    let := parameterPolynomialAlgebra f hf
    have hmap : ((algebraMap F[X] (parameterChart f hf) (Polynomial.C c)) : E) =
        algebraMap F E c := by
      change algebraMap F[X] E (Polynomial.C c) = _
      rw [parameterPolynomialAlgebra_map, Polynomial.aeval_C]
    rw [← hmap]
    exact chartValuation_nonneg f hf q _
  normalized := by
    let := parameterAlgebra f hf
    let := parameterPolynomialAlgebra f hf
    let := parameter_scalarTower f hf
    let := parameter_finite f hf
    exact primeFieldValuation_normalized (parameterChart f hf) E q

theorem chartPlace_parameter_nonneg
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf)) :
    0 ≤ (chartPlace f hf q).valuation f := by
  let := parameterPolynomialAlgebra f hf
  have hmap : ((algebraMap F[X] (parameterChart f hf) Polynomial.X) : E) = f := by
    change algebraMap F[X] E Polynomial.X = f
    rw [parameterPolynomialAlgebra_map, Polynomial.aeval_X]
  have hn := chartValuation_nonneg f hf q
    (algebraMap F[X] (parameterChart f hf) Polynomial.X)
  exact (congrArg (fun x : E => 0 ≤ chartValuation f hf q x) hmap).mp hn

@[simp] theorem chartPlace_chartCenter
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) :
    chartPlace f hf (chartCenter f hf p hp) = p :=
  NormalizedPlace.ext (valuation_eq_chartCenter f hf p hp).symm

@[simp] theorem chartCenter_chartPlace
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf)) :
    chartCenter f hf (chartPlace f hf q) (chartPlace_parameter_nonneg f hf q) = q := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext a
  exact (mem_parameterValuationCenter_iff f hf (chartPlace f hf q).valuation
    (chartPlace f hf q).constants_nonneg (chartPlace_parameter_nonneg f hf q) a).trans
      (chartValuation_positive_iff f hf q a)

def regularPlacesEquivChartPrimes
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    {p : NormalizedPlace F E // 0 ≤ p.valuation f} ≃
      IsDedekindDomain.HeightOneSpectrum (parameterChart f hf) where
  toFun p := chartCenter f hf p.1 p.2
  invFun q := ⟨chartPlace f hf q, chartPlace_parameter_nonneg f hf q⟩
  left_inv p := Subtype.ext (chartPlace_chartCenter f hf p.1 p.2)
  right_inv q := chartCenter_chartPlace f hf q

theorem parameterLaurentMap_mem
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹)
    (a : LaurentPolynomial F) :
    parameterLaurentMap f hf a ∈ p.valuation.toValuation.valuationSubring := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact p.valuation.toValuation.valuationSubring.toSubring.add_mem ha hb
  | C_mul_T n c =>
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      rw [parameterLaurentMap, LaurentPolynomial.eval₂_C_mul_T_n]
      exact p.valuation.toValuation.valuationSubring.toSubring.mul_mem
        (p.constants_nonneg c)
        (p.valuation.toValuation.valuationSubring.toSubring.pow_mem hp n)
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hn)
      rw [parameterLaurentMap, LaurentPolynomial.eval₂_C_mul_T_neg_n]
      exact p.valuation.toValuation.valuationSubring.toSubring.mul_mem
        (p.constants_nonneg c)
        (p.valuation.toValuation.valuationSubring.toSubring.pow_mem hpinv k)

theorem parameterLaurentChart_mem
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹)
    (a : parameterLaurentChart f hf) :
    (a : E) ∈ p.valuation.toValuation.valuationSubring := by
  let := parameterLaurentAlgebra f hf
  exact integral_mem_valuationSubring p.valuation.toValuation
    (parameterLaurentMap_mem f hf p hp hpinv) a.property

def laurentValuationHom
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    parameterLaurentChart f hf →+* p.valuation.toValuation.valuationSubring where
  toFun a := ⟨a, parameterLaurentChart_mem f hf p hp hpinv a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def laurentCenter
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    PrimeSpectrum (parameterLaurentChart f hf) :=
  ⟨(IsLocalRing.maximalIdeal p.valuation.toValuation.valuationSubring).comap
    (laurentValuationHom f hf p hp hpinv), inferInstance⟩

theorem laurentCenter_zero
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    zeroOverlap f hf (laurentCenter f hf p hp hpinv) =
      ⟨parameterValuationCenter f hf p.valuation p.constants_nonneg hp, inferInstance⟩ := by
  apply PrimeSpectrum.ext
  ext a
  rfl

theorem laurentCenter_infinity
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    infinityOverlap f hf (laurentCenter f hf p hp hpinv) =
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hpinv, inferInstance⟩ := by
  apply PrimeSpectrum.ext
  ext a
  rfl

theorem center_images_eq
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) (hpinv : 0 ≤ p.valuation f⁻¹) :
    zeroChartInclusion f hf
      ⟨parameterValuationCenter f hf p.valuation p.constants_nonneg hp, inferInstance⟩ =
    infinityChartInclusion f hf
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hpinv, inferInstance⟩ := by
  rw [← laurentCenter_zero f hf p hp hpinv, ← laurentCenter_infinity f hf p hp hpinv]
  exact congrArg (fun g => g (laurentCenter f hf p hp hpinv))
    (parameterCurve_overlap_compatibility f hf)

theorem regular_iff_inverse_not_positive
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (f : E) (hf : f ≠ 0) :
    0 ≤ p.valuation f ↔ ¬ 0 < p.valuation f⁻¹ := by
  let z := Units.mk0 f hf
  change 0 ≤ p.valuation (z : E) ↔ ¬ 0 < p.valuation ((z : E)⁻¹)
  rw [← Units.val_inv_eq_inv_val, ← coe_integerOrder, ← coe_integerOrder, integerOrder_inv]
  change ((0 : ℤ) : WithTop ℤ) ≤ (integerOrder p.valuation z : WithTop ℤ) ↔
    ¬ ((0 : ℤ) : WithTop ℤ) < (-integerOrder p.valuation z : ℤ)
  rw [WithTop.coe_le_coe, WithTop.coe_lt_coe]
  omega

theorem inverse_positive_of_not_regular
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (f : E) (hf : f ≠ 0)
    (hp : ¬ 0 ≤ p.valuation f) : 0 < p.valuation f⁻¹ := by
  exact Classical.not_not.mp ((not_congr (regular_iff_inverse_not_positive p f hf)).mp hp)

def placePoint
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E) : parameterCurve f hf :=
  if hp : 0 ≤ p.valuation f then
    zeroChartInclusion f hf
      ⟨parameterValuationCenter f hf p.valuation p.constants_nonneg hp, inferInstance⟩
  else
    infinityChartInclusion f hf
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg (inverse_positive_of_not_regular p f hf.ne_zero hp).le,
        inferInstance⟩

theorem placePoint_eq_zero
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f) :
    placePoint f hf p = zeroChartInclusion f hf
      ⟨parameterValuationCenter f hf p.valuation p.constants_nonneg hp, inferInstance⟩ := by
  simp only [placePoint, dite_eq_left hp]

theorem placePoint_eq_infinity
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E)
    (hp : 0 ≤ p.valuation f⁻¹) :
    placePoint f hf p = infinityChartInclusion f hf
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hp, inferInstance⟩ := by
  by_cases h : 0 ≤ p.valuation f
  · rw [placePoint_eq_zero f hf p h]
    exact center_images_eq f hf p h hp
  · simp only [placePoint, dite_eq_right h]

theorem placePoint_ne_genericPoint
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) : placePoint f hf p ≠ genericPoint (parameterCurve f hf) := by
  by_cases hp : 0 ≤ p.valuation f
  · rw [placePoint_eq_zero f hf p hp]
    intro h
    have hq := (zeroChartInclusion f hf).injective
      (h.trans (genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)).symm)
    rw [genericPoint_eq_bot_of_affine] at hq
    exact parameterValuationCenter_ne_bot f hf p hp (congrArg PrimeSpectrum.asIdeal hq)
  · let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    have hi := (inverse_positive_of_not_regular p f hf.ne_zero hp).le
    rw [placePoint_eq_infinity f hf p hi]
    intro h
    have hq := (infinityChartInclusion f hf).injective
      (h.trans (genericPoint_eq_of_isOpenImmersion (infinityChartInclusion f hf)).symm)
    rw [genericPoint_eq_bot_of_affine] at hq
    exact parameterValuationCenter_ne_bot f⁻¹ (transcendental_inverse f hf) p hi
      (congrArg PrimeSpectrum.asIdeal hq)

theorem regular_center_injective
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p q : NormalizedPlace F E) (hp : 0 ≤ p.valuation f) (hq : 0 ≤ q.valuation f)
    (h : parameterValuationCenter f hf p.valuation p.constants_nonneg hp =
      parameterValuationCenter f hf q.valuation q.constants_nonneg hq) : p = q := by
  have hc : chartCenter f hf p hp = chartCenter f hf q hq :=
    IsDedekindDomain.HeightOneSpectrum.ext h
  calc
    p = chartPlace f hf (chartCenter f hf p hp) := (chartPlace_chartCenter f hf p hp).symm
    _ = chartPlace f hf (chartCenter f hf q hq) := congrArg (chartPlace f hf) hc
    _ = q := chartPlace_chartCenter f hf q hq

theorem placePoint_mem_zero_iff
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : NormalizedPlace F E) :
    placePoint f hf p ∈ Set.range (zeroChartInclusion f hf) ↔ 0 ≤ p.valuation f := by
  constructor
  · intro h
    by_contra hp
    have hi := inverse_positive_of_not_regular p f hf.ne_zero hp
    let q : PrimeSpectrum (parameterChart f⁻¹ (transcendental_inverse f hf)) :=
      ⟨parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hi.le, inferInstance⟩
    have he : placePoint f hf p = infinityChartInclusion f hf q :=
      placePoint_eq_infinity f hf p hi.le
    have hm : infinityChartInclusion f hf q ∈ Set.range (zeroChartInclusion f hf) := he ▸ h
    have ho := (infinityChart_mem_zero_iff f hf q).mp hm
    let := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
    have h := (congrArg (fun s => q ∈ s) (infinityOverlap_range f hf)).mp ho
    change algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf)) Polynomial.X ∉
      parameterValuationCenter f⁻¹ (transcendental_inverse f hf)
        p.valuation p.constants_nonneg hi.le at h
    apply h
    rw [mem_parameterValuationCenter_iff]
    have hmap : ((algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf))
        Polynomial.X) : E) = f⁻¹ := by
      change algebraMap F[X] E Polynomial.X = f⁻¹
      rw [parameterPolynomialAlgebra_map, Polynomial.aeval_X]
    exact (congrArg (fun a : E => 0 < p.valuation a) hmap).mpr hi
  · intro hp
    rw [placePoint_eq_zero f hf p hp]
    exact ⟨_, rfl⟩

theorem placePoint_injective
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    Function.Injective (placePoint f hf) := by
  intro p q h
  have hreg : (0 ≤ p.valuation f) ↔ (0 ≤ q.valuation f) := by
    rw [← placePoint_mem_zero_iff f hf p, ← placePoint_mem_zero_iff f hf q, h]
  by_cases hp : 0 ≤ p.valuation f
  · have hq := hreg.mp hp
    rw [placePoint_eq_zero f hf p hp, placePoint_eq_zero f hf q hq] at h
    have hc := (zeroChartInclusion f hf).injective h
    exact regular_center_injective f hf p q hp hq (congrArg PrimeSpectrum.asIdeal hc)
  · have hq : ¬ 0 ≤ q.valuation f := fun hq => hp (hreg.mpr hq)
    have hip := (inverse_positive_of_not_regular p f hf.ne_zero hp).le
    have hiq := (inverse_positive_of_not_regular q f hf.ne_zero hq).le
    rw [placePoint_eq_infinity f hf p hip, placePoint_eq_infinity f hf q hiq] at h
    have hc := (infinityChartInclusion f hf).injective h
    let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    exact regular_center_injective f⁻¹ (transcendental_inverse f hf) p q hip hiq
      (congrArg PrimeSpectrum.asIdeal hc)

theorem exists_placePoint_eq
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) (hx : x ≠ genericPoint (parameterCurve f hf)) :
    ∃ p : NormalizedPlace F E, placePoint f hf p = x := by
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq : q.asIdeal ≠ ⊥ := by
      intro h
      have heq : q = genericPoint (Spec (.of (parameterChart f hf))) := by
        rw [genericPoint_eq_bot_of_affine]
        exact PrimeSpectrum.ext h
      apply hx
      rw [heq]
      exact genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)
    let Q : IsDedekindDomain.HeightOneSpectrum (parameterChart f hf) :=
      ⟨q.asIdeal, q.isPrime, hq⟩
    let p := chartPlace f hf Q
    refine ⟨p, ?_⟩
    rw [placePoint_eq_zero f hf p (chartPlace_parameter_nonneg f hf Q)]
    congr 1
    apply PrimeSpectrum.ext
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (chartCenter_chartPlace f hf Q)
  · let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    have hq : q.asIdeal ≠ ⊥ := by
      intro h
      have heq : q = genericPoint
          (Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))) := by
        rw [genericPoint_eq_bot_of_affine]
        exact PrimeSpectrum.ext h
      apply hx
      rw [heq]
      exact genericPoint_eq_of_isOpenImmersion (infinityChartInclusion f hf)
    let Q : IsDedekindDomain.HeightOneSpectrum
        (parameterChart f⁻¹ (transcendental_inverse f hf)) := ⟨q.asIdeal, q.isPrime, hq⟩
    let p := chartPlace f⁻¹ (transcendental_inverse f hf) Q
    refine ⟨p, ?_⟩
    rw [placePoint_eq_infinity f hf p
      (chartPlace_parameter_nonneg f⁻¹ (transcendental_inverse f hf) Q)]
    congr 1
    apply PrimeSpectrum.ext
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (chartCenter_chartPlace f⁻¹ (transcendental_inverse f hf) Q)

def placesEquivNongenericPoints
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    NormalizedPlace F E ≃ {x : parameterCurve f hf // x ≠ genericPoint (parameterCurve f hf)} :=
  Equiv.ofBijective (fun p => ⟨placePoint f hf p, placePoint_ne_genericPoint f hf p⟩) ⟨
    fun _ _ h => placePoint_injective f hf (congrArg Subtype.val h),
    fun x => by
      obtain ⟨p, hp⟩ := exists_placePoint_eq f hf x.1 x.2
      exact ⟨p, Subtype.ext hp⟩⟩

def placesEquivClosedPoints
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    NormalizedPlace F E ≃ {x : parameterCurve f hf // IsClosed ({x} : Set (parameterCurve f hf))} :=
  (placesEquivNongenericPoints f hf).trans
    { toFun := fun x => ⟨x.1, (parameterCurve_isClosed_iff_ne_generic f hf x.1).mpr x.2⟩
      invFun := fun x => ⟨x.1, (parameterCurve_isClosed_iff_ne_generic f hf x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end PiExponent.CurveModelPlaces

end

end OAI
end
