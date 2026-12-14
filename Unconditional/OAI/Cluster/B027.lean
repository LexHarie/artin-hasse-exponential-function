-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B024
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import OAI.Cluster.B022

-- Begin OAI.NumberTheory.PiExponent.Polynomials.WeightedMonomialPole
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.WeightedMonomialPole

open WeightedCurveDegree WeightedPolynomialPole PolynomialPoleBound

variable {K ι : Type*} [Field K] [Fintype ι]

theorem coordinateOrder_le_realValuation (v : AddValuation K (WithTop ℤ)) (x : K) :
    ((coordinateOrder v x : ℝ) : WithTop ℝ) ≤ realValuation v x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [realValuation_of_ne_zero v x hx]

theorem realValuation_le_iff (v : AddValuation K (WithTop ℤ)) (x y : K) :
    realValuation v x ≤ realValuation v y ↔ v x ≤ v y :=
  (Int.cast_strictMono (R := ℝ)).withTop_map.le_iff_le

theorem monomial_order_lower (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) (a : ι → ℕ) {R : ℚ}
    (ha : (∑ i, w i * (a i : ℚ)) ≤ R) :
    ((-(R : ℝ) * (coordinatePole v x w : ℝ) : ℝ) : WithTop ℝ) ≤
      realValuation v (∏ i, x i ^ a i) := by
  have hq : -R * coordinatePole v x w ≤
      ∑ i, (a i : ℚ) * (coordinateOrder v (x i) : ℚ) := by
    have h := monomial_pole_le w (fun i => (coordinateOrder v (x i) : ℚ)) hw a ha
    change -(∑ i, (a i : ℚ) * (coordinateOrder v (x i) : ℚ)) ≤ R * coordinatePole v x w at h
    linarith
  have hr : -(R : ℝ) * (coordinatePole v x w : ℝ) ≤
      ∑ i, (a i : ℝ) * (coordinateOrder v (x i) : ℝ) := by exact_mod_cast hq
  apply (WithTop.coe_le_coe.mpr hr).trans
  rw [WithTop.coe_sum, valuation_prod]
  apply Finset.sum_le_sum
  intro i hi
  rw [(realValuation v).map_pow]
  simpa only [← WithTop.coe_nsmul, nsmul_eq_mul] using
    nsmul_le_nsmul_right (coordinateOrder_le_realValuation v (x i)) (a i)

theorem coordinateOrder_pow (v : AddValuation K (WithTop ℤ))
    (x : K) (hx : x ≠ 0) (n : ℕ) :
    coordinateOrder v (x ^ n) = (n : ℤ) * coordinateOrder v x := by
  rw [coordinateOrder, dite_eq_right (pow_ne_zero n hx), coordinateOrder, dite_eq_right hx]
  have hu : Units.mk0 (x ^ n) (pow_ne_zero n hx) = (Units.mk0 x hx) ^ n := by
    apply Units.ext
    rfl
  rw [hu, integerOrder_pow]

theorem exists_attaining_monomial [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (_hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder v (∏ i, x i ^ a i) : ℚ) = -R * coordinatePole v x w := by
  by_cases hD : coordinatePole v x w = 0
  · refine ⟨0, hzero, by simp, ?_⟩
    simp [hD, coordinateOrder, integerOrder_one]
  have hDpos : 0 < coordinatePole v x w :=
    lt_of_le_of_ne (weightedPole_nonneg w _) (Ne.symm hD)
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Option ι))) Finset.univ_nonempty
    (fun i => i.elim 0 (fun j => -(coordinateOrder v (x j) : ℚ) / w j))
  change coordinatePole v x w = _ at ho
  cases o with
  | none => exact False.elim (hD ho)
  | some i =>
    change coordinatePole v x w = -(coordinateOrder v (x i) : ℚ) / w i at ho
    have hx : x i ≠ 0 := by
      intro hx
      have hh : coordinatePole v x w = 0 := by simpa [hx, coordinateOrder] using ho
      exact hD hh
    have heval : (∏ j, x j ^ (Pi.single i (powers i) : ι → ℕ) j) = x i ^ powers i := by
      simp [Pi.single_apply]
    refine ⟨Pi.single i (powers i), hpure i, ?_, ?_⟩
    · rw [heval]
      exact pow_ne_zero _ hx
    · rw [heval, coordinateOrder_pow v (x i) hx]
      push_cast
      change (powers i : ℚ) * (coordinateOrder v (x i) : ℚ) = -R * coordinatePole v x w
      rw [ho, ← hpowers i]
      field_simp [ne_of_gt (hw i)]

theorem exists_minimizing_monomial [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M)
    (hbudget : ∀ a ∈ M, (∑ i, w i * (a i : ℚ)) ≤ R) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder v (∏ i, x i ^ a i) : ℚ) = -R * coordinatePole v x w ∧
      ∀ b ∈ M, v (∏ i, x i ^ a i) ≤ v (∏ i, x i ^ b i) := by
  obtain ⟨a,ha,han,hao⟩ := exists_attaining_monomial v x w hw hR powers hpowers M hzero hpure
  refine ⟨a,ha,han,hao,?_⟩
  intro b hb
  apply (realValuation_le_iff v _ _).mp
  rw [realValuation_of_ne_zero v _ han]
  have he : (coordinateOrder v (∏ i, x i ^ a i) : ℝ) =
      -(R : ℝ) * (coordinatePole v x w : ℝ) := by exact_mod_cast hao
  rw [he]
  exact monomial_order_lower v x w hw b (hbudget b hb)

end PiExponent.WeightedMonomialPole

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.WeightedMonomialLattice
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.WeightedMonomialLattice

open CurveLocalOrder WeightedLocalLattice WeightedPolynomialPole WeightedMonomialPole

theorem exists_weighted_generator
    {A K ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι] [DecidableEq ι]
    (x : ι → K) (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M)
    (hbudget : ∀ a ∈ M, (∑ i, w i * (a i : ℚ)) ≤ R) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder (fractionAddValuation A K) (∏ i, x i ^ a i) : ℚ) =
        -R * coordinatePole (fractionAddValuation A K) x w ∧
      generatedLattice A (fun b => ∏ i, x i ^ b i) M =
        Submodule.span A {∏ i, x i ^ a i} ∧
      Nonempty (A ≃ₗ[A] generatedLattice A (fun b => ∏ i, x i ^ b i) M) := by
  obtain ⟨a,ha,han,hao,hmin⟩ := exists_minimizing_monomial
    (fractionAddValuation A K) x w hw hR powers hpowers M hzero hpure hbudget
  exact ⟨a,ha,han,hao,
    generatedLattice_eq_span_of_minimum _ M a ha han hmin,
    generatedLattice_rank_one_of_minimum _ M a ha han hmin⟩

end PiExponent.WeightedMonomialLattice

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveProperImageDimension
section
namespace OAI

noncomputable section
namespace PiExponent.CurveProperImageDimension
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
universe u

theorem genericPoint_map {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]
    (f : C ⟶ Y) [IsDominant f] : f (genericPoint C) = genericPoint Y := by
  have h : IsGenericPoint (f (genericPoint C)) (Set.univ : Set Y) := by
    simpa only [Set.image_univ, f.denseRange.closure_range] using
      (genericPoint_spec C).image f.continuous
  exact h.eq (genericPoint_spec Y)

theorem target_nongeneric_isClosed {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]
    (f : C ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim C ≤ 1) (y : Y) (hy : y ≠ genericPoint Y) :
    IsClosed ({y} : Set Y) := by
  obtain ⟨c, rfl⟩ := f.surjective y
  have hc : c ≠ genericPoint C := by
    intro heq
    apply hy
    rw [heq, genericPoint_map f]
  simpa only [Set.image_singleton] using f.isClosedMap {c}
    (CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint C hdim c hc)

theorem dimension_eq_one_of_proper_dominant {C Y : Scheme.{u}}
    [IsIntegral C] [IsIntegral Y] [Nontrivial Y]
    (f : C ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim C ≤ 1) : topologicalKrullDim Y = 1 := by
  let : PartialOrder Y := specializationOrder Y
  change Order.krullDim (IrreducibleCloseds Y) = 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  have hle := (Order.krullDim_le_one_iff_forall_isMin (α := Y)).mpr (by
    intro y hy z hzy
    have hclosed := target_nongeneric_isClosed f hdim y hy
    have hz : z ∈ closure ({y} : Set Y) := specializes_iff_mem_closure.mp hzy
    rw [hclosed.closure_eq] at hz
    exact (show z = y from hz).symm.le)
  have hge := (Order.one_le_krullDim_iff (α := Y)).mpr (by
    obtain ⟨y, hy⟩ := exists_ne (⊤ : Y)
    exact ⟨y, ⊤, lt_top_iff_ne_top.mpr hy⟩)
  exact le_antisymm hle hge

theorem image_dimension_eq_one {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) [IsProper f] [IsIntegral f.image] [Nontrivial f.image]
    (hdim : topologicalKrullDim C = 1) : topologicalKrullDim f.image = 1 := by
  have : IsProper (f.toImage ≫ f.imageι) := by
    rw [Scheme.Hom.toImage_imageι]
    infer_instance
  let : IsProper f.toImage := IsProper.of_comp f.toImage f.imageι
  exact dimension_eq_one_of_proper_dominant f.toImage hdim.le

theorem image_nontrivial_of_nonconstant {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) (hnonconstant : ¬ ∃ x : X, Set.range f ⊆ {x}) : Nontrivial f.image := by
  classical
  by_contra h
  let : Subsingleton f.image := not_nontrivial_iff_subsingleton.mp h
  apply hnonconstant
  refine ⟨f (genericPoint C), ?_⟩
  rintro _ ⟨c, rfl⟩
  change f c = f (genericPoint C)
  have hc : f.toImage c = f.toImage (genericPoint C) := Subsingleton.elim _ _
  have he := congrArg f.imageι hc
  simpa only [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι] using he

theorem image_dimension_eq_one_of_nonconstant {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) [IsProper f] [IsIntegral f.image]
    (hdim : topologicalKrullDim C = 1)
    (hnonconstant : ¬ ∃ x : X, Set.range f ⊆ {x}) : topologicalKrullDim f.image = 1 := by
  let : Nontrivial f.image := image_nontrivial_of_nonconstant f hnonconstant
  exact image_dimension_eq_one f hdim

end PiExponent.CurveProperImageDimension

end

end OAI
end
