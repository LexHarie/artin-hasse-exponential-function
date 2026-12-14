-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B040
import OAI.Cluster.B069
import OAI.Cluster.B062
import OAI.Cluster.B044
import OAI.Cluster.B068
import OAI.Cluster.B071
import OAI.Cluster.B056
import OAI.Cluster.B025
import OAI.NumberTheory.PiExponent.Approximation.WeightedSliceDegree

-- Begin OAI.NumberTheory.PiExponent.Cohomology.CurveCycleEuler
section
namespace OAI

namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal

def componentEulerDegree {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (C : irreducibleComponents X) : ℤ :=
  eulerCharacteristic (reducedComponentι X C ≫ p) 1
    (L.pullback (reducedComponentι X C)).sheaf -
  eulerCharacteristic (reducedComponentι X C ≫ p) 1 (structureSheaf (reducedComponent X C))

def cycleEulerDegree {X : Scheme.{0}} [NoetherianSpace X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) : ℤ := by
  classical
  letI : Fintype (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.fintype
  exact ∑ C : irreducibleComponents X,
    (componentMultiplicity X C : ℤ) * componentEulerDegree p L C

theorem componentEulerDegree_tensor {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) (C : irreducibleComponents X) :
    componentEulerDegree p (L.tensor M) C =
      componentEulerDegree p L C + componentEulerDegree p M C := by
  let i := reducedComponentι X C
  let : IsLocallyNoetherian (reducedComponent X C) :=
    LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
  let : CompactSpace (reducedComponent X C) :=
    QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  let : IsNoetherian (reducedComponent X C) := {}
  have hdim : topologicalKrullDim (reducedComponent X C) ≤ 1 :=
    i.isEmbedding.isInducing.topologicalKrullDim_le.trans hd
  have h := tensor_euler_add (i ≫ p) hdim (H.pullback i)
    (hH.pullback_closedImmersion H i) (L.pullback i) (M.pullback i)
  have he := eulerCharacteristic_iso (i ≫ p) (PiExponentSeshadri.PullbackTensor.iso i L M) 1
  unfold componentEulerDegree
  change eulerCharacteristic (i ≫ p) 1 ((L.tensor M).pullback i).sheaf =
    eulerCharacteristic (i ≫ p) 1 ((L.pullback i).tensor (M.pullback i)).sheaf at he
  rw [he]
  dsimp only [i] at h he ⊢
  omega

theorem cycleEulerDegree_tensor {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) :
    cycleEulerDegree p (L.tensor M) = cycleEulerDegree p L + cycleEulerDegree p M := by
  classical
  unfold cycleEulerDegree
  simp only [componentEulerDegree_tensor p hd H hH L M,mul_add,Finset.sum_add_distrib]

theorem componentEulerDegree_zero_of_dimension_le_zero {X : Scheme.{0}}
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (C : irreducibleComponents X)
    (hdim : topologicalKrullDim (reducedComponent X C) ≤ 0) :
    componentEulerDegree p L C = 0 := by
  let : IsLocallyNoetherian (reducedComponent X C) :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedComponentι X C)
  obtain ⟨e⟩ := NumericalAmpleness.lineBundle_trivial_of_dim_le_zero hdim
    (L.pullback (reducedComponentι X C))
  exact sub_eq_zero.mpr (eulerCharacteristic_iso (reducedComponentι X C ≫ p) e 1)

theorem regular_section_tensor_euler_eq_cycle {X : Scheme.{0}}
    [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s] :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      cycleEulerDegree p L := by
  classical
  let : Fintype (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.fintype
  let : Finite (zeroIdeal L s).subscheme :=
    GeneralCartierDegreeLength.finite_zeroIdeal_of_mono p hd L s
  let : Fintype (zeroIdeal L s).subscheme := Fintype.ofFinite _
  let : ∀ C : irreducibleComponents X,
    Fintype (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme := fun _ => Fintype.ofFinite _
  have hcomponent (C : irreducibleComponents X) :
      componentEulerDegree p L C =
        ∑ z, ((stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
          (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat : ℤ) := by
    let i := reducedComponentι X C
    let LC := L.pullback i
    let sC := pullbackSection i s
    have hsC : Mono sC := regular_component_section_mono X C L s
    have hdim : topologicalKrullDim (reducedComponent X C) ≤ 1 :=
      i.isEmbedding.isInducing.topologicalKrullDim_le.trans hd
    have hc := @regular_section_tensor_euler_eq_lengths _ inferInstance (i ≫ p)
      inferInstance hdim (H.pullback i) (hH.pullback_closedImmersion H i)
      LC (LC.pow 0) sC hsC
    have he := eulerCharacteristic_iso (i ≫ p) (moduleTensorRightUnit LC.sheaf) 1
    change eulerCharacteristic (i ≫ p) 1 (LC.tensor (LC.pow 0)).sheaf =
      eulerCharacteristic (i ≫ p) 1 LC.sheaf at he
    rw [he] at hc
    exact hc
  have hlength := zero_lengthNat_eq_component_sum hd L s
  have hlengthZ :
      (∑ y : (zeroIdeal L s).subscheme, ((stalkLength (zeroIdeal L s).subscheme y).toNat : ℤ)) =
        ∑ C : irreducibleComponents X, (componentMultiplicity X C : ℤ) *
          ∑ z, ((stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
            (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat : ℤ) := by
    exact_mod_cast hlength
  calc
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
        ∑ y : (zeroIdeal L s).subscheme, ((stalkLength (zeroIdeal L s).subscheme y).toNat : ℤ) :=
      regular_section_tensor_euler_eq_lengths p hd H hH L M s
    _ = ∑ C : irreducibleComponents X, (componentMultiplicity X C : ℤ) *
          ∑ z, ((stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
            (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat : ℤ) := hlengthZ
    _ = cycleEulerDegree p L := by
      unfold cycleEulerDegree
      apply Finset.sum_congr rfl
      intro C _
      exact congrArg (fun n : ℤ => (componentMultiplicity X C : ℤ) * n) (hcomponent C).symm

theorem tensor_euler_eq_cycle {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      cycleEulerDegree p L := by
  obtain ⟨B,s,t,hs,ht⟩ := NumericalAmpleness.exists_regular_twist_pair p H L hH
  let : Mono s := hs
  let : Mono t := ht
  have h₁ := regular_section_tensor_euler_eq_cycle p hd H hH (L.tensor B) M s
  have h₂ := regular_section_tensor_euler_eq_cycle p hd H hH B (L.tensor M) t
  have hcycle := cycleEulerDegree_tensor p hd H hH L B
  have ha := eulerCharacteristic_iso p
    (moduleTensorIso (moduleTensorComm L.sheaf B.sheaf) (Iso.refl M.sheaf) ≪≫
      lineTensorAssoc B L M) 1
  change eulerCharacteristic p 1 ((L.tensor B).tensor M).sheaf =
    eulerCharacteristic p 1 (B.tensor (L.tensor M)).sheaf at ha
  omega

end
end PiExponent.CurveCycle

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveComponentsDimension
section
namespace OAI

namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem reducedComponent_dimension (X : Scheme.{0}) (C : irreducibleComponents X) :
    topologicalKrullDim (reducedComponent X C) = topologicalKrullDim (C.val : Set X) := by
  change topologicalKrullDim
    ((Scheme.IdealSheafData.vanishingIdeal
      (⟨C.val,isClosed_of_mem_irreducibleComponents C.val C.property⟩ : Closeds X)).support : Set X) = _
  have he : ((Scheme.IdealSheafData.vanishingIdeal
      (⟨C.val,isClosed_of_mem_irreducibleComponents C.val C.property⟩ : Closeds X)).support : Set X) = C.val := by
    simp only [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [he]

def componentIntegralCurve {X : Scheme.{0}} (C : irreducibleComponents X)
    (hd : topologicalKrullDim (reducedComponent X C) = 1) :
    NumericalAmpleness.IntegralCurve X where
  scheme := reducedComponent X C
  embedding := reducedComponentι X C
  closedImmersion := inferInstance
  integral := inferInstance
  dimension := hd

theorem exists_component_dimension_one (X : Scheme.{0})
    (hd : topologicalKrullDim X = 1) :
    ∃ C : irreducibleComponents X, topologicalKrullDim (reducedComponent X C) = 1 := by
  obtain ⟨Z,hZ⟩ := NumericalAmpleness.exists_irreducibleClosed_full_dimension X 1 hd
  have hZ' : topologicalKrullDim (Z : Set X) = 1 := by simpa using hZ
  obtain ⟨S,hS,hZS⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (Z : Set X) Z.isIrreducible
  let C : irreducibleComponents X := ⟨S,hS⟩
  refine ⟨C, ?_⟩
  rw [reducedComponent_dimension]
  apply le_antisymm
  · exact (topologicalKrullDim_subspace_le X C.val).trans hd.le
  · rw [← hZ']
    exact (Topology.IsEmbedding.inclusion hZS).isInducing.topologicalKrullDim_le

theorem component_dimension_one_or_zero {X : Scheme.{0}}
    (hd : topologicalKrullDim X ≤ 1) (C : irreducibleComponents X) :
    topologicalKrullDim (reducedComponent X C) = 1 ∨
      topologicalKrullDim (reducedComponent X C) ≤ 0 := by
  have hdim := (reducedComponentι X C).isEmbedding.isInducing.topologicalKrullDim_le.trans hd
  by_cases h : topologicalKrullDim (reducedComponent X C) = 1
  · exact Or.inl h
  · right
    change topologicalKrullDim (reducedComponent X C) ≤ ((0 : ℕ) : WithBot ℕ∞)
    rw [← ENat.WithBot.lt_add_one_iff]
    simpa using lt_of_le_of_ne hdim h

end
end PiExponent.CurveCycle

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveCycleNumerical
section
namespace OAI

namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry

theorem componentEulerDegree_eq_curveDegree {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (C : irreducibleComponents X) (hd : topologicalKrullDim (reducedComponent X C) = 1) :
    componentEulerDegree p L C = NumericalAmpleness.curveDegree p L (componentIntegralCurve C hd) := rfl

theorem componentEulerDegree_nonneg_of_ample {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (L : LineBundle X) (hL : L.IsAmple)
    (C : irreducibleComponents X) : 0 ≤ componentEulerDegree p L C := by
  rcases component_dimension_one_or_zero hd C with hC | hC
  · rw [componentEulerDegree_eq_curveDegree p L C hC]
    exact le_of_lt (NumericalAmpleness.curveDegree_pos_of_ample p L hL _)
  · rw [componentEulerDegree_zero_of_dimension_le_zero p L C hC]

theorem cycleEulerDegree_pos_of_ample {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    0 < cycleEulerDegree p L := by
  classical
  let : Fintype (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.fintype
  unfold cycleEulerDegree
  apply Finset.sum_pos'
  · intro C _
    exact mul_nonneg (Int.natCast_nonneg _) (componentEulerDegree_nonneg_of_ample p hd.le L hL C)
  · obtain ⟨C,hC⟩ := exists_component_dimension_one X hd
    refine ⟨C,Finset.mem_univ _,mul_pos ?_ ?_⟩
    · exact_mod_cast componentMultiplicity_pos C
    · rw [componentEulerDegree_eq_curveDegree p L C hC]
      exact NumericalAmpleness.curveDegree_pos_of_ample p L hL _

theorem cycleEulerDegree_margin {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    (L H : LineBundle X) (ε : ℝ)
    (hmargin : ∀ C : NumericalAmpleness.IntegralCurve X,
      ε * (NumericalAmpleness.curveDegree p H C : ℝ) ≤
        (NumericalAmpleness.curveDegree p L C : ℝ)) :
    ε * (cycleEulerDegree p H : ℝ) ≤ (cycleEulerDegree p L : ℝ) := by
  classical
  have hc (C : irreducibleComponents X) :
      ε * (componentEulerDegree p H C : ℝ) ≤ (componentEulerDegree p L C : ℝ) := by
    rcases component_dimension_one_or_zero hd C with hC | hC
    · exact hmargin (componentIntegralCurve C hC)
    · rw [componentEulerDegree_zero_of_dimension_le_zero p H C hC,
        componentEulerDegree_zero_of_dimension_le_zero p L C hC]
      simp
  unfold cycleEulerDegree
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C _
  calc
    ε * ((componentMultiplicity X C : ℝ) * (componentEulerDegree p H C : ℝ)) =
        (componentMultiplicity X C : ℝ) * (ε * (componentEulerDegree p H C : ℝ)) := by ring
    _ ≤ (componentMultiplicity X C : ℝ) * (componentEulerDegree p L C : ℝ) :=
      mul_le_mul_of_nonneg_left (hc C) (Nat.cast_nonneg _)

theorem tensor_euler_margin {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (A : LineBundle X) (hA : A.IsAmple)
    (L H M N : LineBundle X) (ε : ℝ)
    (hmargin : ∀ C : NumericalAmpleness.IntegralCurve X,
      ε * (NumericalAmpleness.curveDegree p H C : ℝ) ≤
        (NumericalAmpleness.curveDegree p L C : ℝ)) :
    ε * ((eulerCharacteristic p 1 (H.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf : ℤ) : ℝ) ≤
      ((eulerCharacteristic p 1 (L.tensor N).sheaf - eulerCharacteristic p 1 N.sheaf : ℤ) : ℝ) := by
  rw [tensor_euler_eq_cycle p hd A hA H M,tensor_euler_eq_cycle p hd A hA L N]
  exact cycleEulerDegree_margin p hd L H ε hmargin

theorem euler_degree_pos_of_ample_curve {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    0 < eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  have h := tensor_euler_eq_cycle p hd.le L hL L (L.pow 0)
  have he := eulerCharacteristic_iso p (moduleTensorRightUnit L.sheaf) 1
  change eulerCharacteristic p 1 (L.tensor (L.pow 0)).sheaf =
    eulerCharacteristic p 1 L.sheaf at he
  rw [he] at h
  change eulerCharacteristic p 1 L.sheaf -
    eulerCharacteristic p 1 (structureSheaf X) = cycleEulerDegree p L at h
  rw [h]
  exact cycleEulerDegree_pos_of_ample p hd L hL

end
end PiExponent.CurveCycle

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.MixedEulerCurveMargin
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal

theorem mixedTop_curve_margin_aux (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H L : LineBundle X), H.IsAmple →
      topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞) →
      ∀ ε : ℝ, (∀ C : IntegralCurve X,
        ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) →
      ∀ ls : List (LineBundle X), ls.length = d →
      (∀ A ∈ ls, A.IsAmple) →
      ε * (mixedTop (lineEuler p (d+1)) (H :: ls) : ℝ) ≤
        (mixedTop (lineEuler p (d+1)) (L :: ls) : ℝ) := by
  induction d with
  | zero =>
    intro X _ _ p _ H L hH hdim ε hmargin ls hlen hamp
    have hz : ls = [] := List.length_eq_zero_iff.mp hlen
    subst ls
    exact CurveCycle.tensor_euler_margin p hdim.le H hH L H
      (structureLineBundle X) (structureLineBundle X) ε hmargin
  | succ d ih =>
    intro X _ _ p _ H L hH hdim ε hmargin ls hlen hamp
    cases ls with
    | nil => simp at hlen
    | cons A ls =>
      have hlen' : ls.length = d := by simpa using hlen
      have hA : A.IsAmple := hamp A (by simp)
      obtain ⟨n, hn, s, hs⟩ := exists_positive_power_regular_section p A hA
      let := hs
      let D := zeroIdeal (A.pow n) s
      let j := D.subschemeι
      have hd := regular_ample_sectionZero_dimension p (A.pow n) (hA.pow n hn) s (d+1) hdim
      let : Nonempty D.subscheme := hd.1
      let : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
      let : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace j
      let : IsNoetherian D.subscheme := {}
      have hHD := LineBundle.IsAmple.pullback_closedImmersion H hH j
      have hm := ih (j ≫ p) (H.pullback j) (L.pullback j) hHD hd.2 ε
        (uniform_curve_margin_restrict p L H ε hmargin j)
        (ls.map (fun B => B.pullback j)) (by simpa using hlen') (by
          intro B hB
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
          exact LineBundle.IsAmple.pullback_closedImmersion C (hamp C (by simp [hC])) j)
      have hrestrict (B : LineBundle X) :
          (n : ℤ) * mixedTop (lineEuler p (d+1+1)) (B :: A :: ls) =
            mixedTop (lineEuler (j ≫ p) (d+1))
              (B.pullback j :: ls.map (fun C => C.pullback j)) := by
        have he := mixedTop_power_cartier_restriction p H hH (d+1)
          (by simpa only [Nat.cast_add, Nat.cast_one] using hdim.le)
          A n s (B :: ls) (by simp [hlen'])
        have hswap := congrFun
          (mixedDifference_perm (List.Perm.swap B A ls) (lineEuler p (d+1+1))
            (lineEuler_isoInvariant p (d+1+1))) (structureLineBundle X)
        change mixedTop (lineEuler p (d+1+1)) (A :: B :: ls) =
          mixedTop (lineEuler p (d+1+1)) (B :: A :: ls) at hswap
        rw [hswap] at he
        exact he
      rw [← hrestrict H, ← hrestrict L] at hm
      push_cast at hm
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      apply (mul_le_mul_iff_right₀ hnR).mp
      nlinarith [hm]

theorem mixedTop_curve_margin {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞))
    (ε : ℝ) (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (ls : List (LineBundle X)) (hlen : ls.length = d) (hamp : ∀ A ∈ ls, A.IsAmple) :
    ε * (mixedTop (lineEuler p (d+1)) (H :: ls) : ℝ) ≤
      (mixedTop (lineEuler p (d+1)) (L :: ls) : ℝ) :=
  mixedTop_curve_margin_aux d p H L hH hdim ε hmargin ls hlen hamp

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.MixedEulerTop
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

def topEuler (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) (L : LineBundle X) : ℤ :=
  (fwdDiff (1 : ℕ))^[d] (fun n => eulerCharacteristic p d (L.pow n).sheaf) 0

def mixedEuler (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (ls : List (LineBundle X)) : ℤ := mixedTop (lineEuler p d) ls

theorem mixedEuler_replicate (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L : LineBundle X) : mixedEuler p d (List.replicate d L) = topEuler p d L :=
  mixedTop_replicate L _ (lineEuler_isoInvariant p d) d

theorem mixedEuler_perm (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    {ls ks : List (LineBundle X)} (h : ls.Perm ks) :
    mixedEuler p d ls = mixedEuler p d ks :=
  congrFun (mixedDifference_perm h _ (lineEuler_isoInvariant p d)) (structureLineBundle X)

theorem lineEuler_mixedDegreeLE [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) : MixedDegreeLE d (lineEuler p d) :=
  mixedDifference_lineEuler_of_ample p H hH d hdim

theorem mixedEuler_tensor_cons [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d)
    (A B : LineBundle X) (ls : List (LineBundle X)) (hlen : ls.length+1=d) :
    mixedEuler p d (A.tensor B :: ls) = mixedEuler p d (A :: ls) + mixedEuler p d (B :: ls) :=
  congrFun (mixedDifference_tensor_cons_of_degree (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) A B ls hlen) (structureLineBundle X)

theorem topEuler_pow [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (L : LineBundle X) (n : ℕ) :
    topEuler p d (L.pow n) = (n : ℤ)^d * topEuler p d L := by
  rw [← mixedEuler_replicate p d (L.pow n), ← mixedEuler_replicate p d L]
  have he := mixedTop_two_powers (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) L L n 0 d 0 (by omega)
  simpa only [List.replicate_zero, List.append_nil, pow_zero, mul_one, mixedEuler] using he

theorem topEuler_tensor_powers_binomial [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (A B : LineBundle X) (a b : ℕ) :
    topEuler p d ((A.pow a).tensor (B.pow b)) =
      ∑ k ∈ Finset.range (d+1), (d.choose k : ℤ) * (a : ℤ)^k * (b : ℤ)^(d-k) *
        mixedEuler p d (List.replicate k A ++ List.replicate (d-k) B) := by
  rw [← mixedEuler_replicate]
  exact mixedTop_tensor_powers_binomial (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) A B a b

theorem mixedEuler_tensor_powers_binomial_append [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (A B : LineBundle X) (a b n : ℕ)
    (ls : List (LineBundle X)) (hlen : n+ls.length=d) :
    mixedEuler p d (List.replicate n ((A.pow a).tensor (B.pow b)) ++ ls) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * (a : ℤ)^k * (b : ℤ)^(n-k) *
        mixedEuler p d (List.replicate k A ++ List.replicate (n-k) B ++ ls) :=
  mixedTop_tensor_powers_binomial_append (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) A B a b n ls hlen

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.MixedEulerSlope
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

def eulerSlopeCoefficient (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) (k : ℕ) : ℝ :=
  mixedEuler p d (List.replicate k H ++ List.replicate (d-k) L)

def eulerSlopePolynomial (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) : Polynomial ℝ :=
  mixedSlopePolynomial d (eulerSlopeCoefficient p d L H)

theorem topEuler_iso (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L M : LineBundle X) (e : L.sheaf ≅ M.sheaf) : topEuler p d L = topEuler p d M := by
  have he : (fun n => eulerCharacteristic p d (L.pow n).sheaf) =
      fun n => eulerCharacteristic p d (M.pow n).sheaf := by
    funext n
    exact eulerCharacteristic_iso p ((modulePowFunctor n).mapIso e) d
  unfold topEuler
  rw [he]

theorem mixedEuler_replicate_iso_append (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L M : LineBundle X) (e : L.sheaf ≅ M.sheaf) (n : ℕ) (ls : List (LineBundle X)) :
    mixedEuler p d (List.replicate n L ++ ls) =
      mixedEuler p d (List.replicate n M ++ ls) := by
  have he : mixedDifference (List.replicate n L ++ ls) (lineEuler p d) =
      mixedDifference (List.replicate n M ++ ls) (lineEuler p d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [List.replicate_succ, List.cons_append]
        rw [mixedDifference_iso_cons L M e _ _ (lineEuler_isoInvariant p d)]
        exact congrArg (tensorDifference M) ih
  exact congrFun he (structureLineBundle X)

theorem eulerSlopePolynomial_natDegree_le (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) : (eulerSlopePolynomial p d L H).natDegree ≤ d :=
  mixedSlopePolynomial_natDegree_le d _

theorem eulerSlopePolynomial_eval_zero (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) : (eulerSlopePolynomial p d L H).eval 0 = (topEuler p d L : ℝ) := by
  rw [eulerSlopePolynomial, mixedSlopePolynomial_eval_zero]
  simp only [eulerSlopeCoefficient, List.replicate_zero, Nat.sub_zero, List.nil_append,
    mixedEuler_replicate]

theorem topEuler_slopeBundle_eq [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (a b : ℕ) (hb : 0 < b) :
    (topEuler p d (slopeBundle L H a b) : ℝ) =
      (b : ℝ)^d * (eulerSlopePolynomial p d L H).eval ((a : ℝ)/b) := by
  have he := topEuler_iso p d (slopeBundle L H a b) ((H.pow a).tensor (L.pow b))
    (moduleTensorComm (L.pow b).sheaf (H.pow a).sheaf)
  rw [he, topEuler_tensor_powers_binomial p H hH d hdim H L a b,
    eulerSlopePolynomial, mixedSlopePolynomial_eval_div d _ _ _ (by exact_mod_cast (Nat.ne_of_gt hb))]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only [eulerSlopeCoefficient]
  ring

theorem mixedEuler_slopeBundle_eq_append [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (a b n : ℕ) (hb : 0 < b)
    (ls : List (LineBundle X)) (hlen : n+ls.length=d) :
    (mixedEuler p d (List.replicate n (slopeBundle L H a b) ++ ls) : ℝ) =
      (b : ℝ)^n * (mixedSlopePolynomial n (fun k =>
        (mixedEuler p d (List.replicate k H ++ List.replicate (n-k) L ++ ls) : ℝ))).eval
          ((a : ℝ)/b) := by
  rw [mixedEuler_replicate_iso_append p d (slopeBundle L H a b)
      ((H.pow a).tensor (L.pow b))
      (moduleTensorComm (L.pow b).sheaf (H.pow a).sheaf),
    mixedEuler_tensor_powers_binomial_append p H hH d hdim H L a b n ls hlen,
    mixedSlopePolynomial_eval_div n _ _ _ (by exact_mod_cast (Nat.ne_of_gt hb))]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem eulerSlopeCoefficient_succ (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) (k : ℕ) :
    eulerSlopeCoefficient p (d+1) L H (k+1) =
      (mixedEuler p (d+1) (List.replicate k H ++ List.replicate (d-k) L ++ [H]) : ℝ) := by
  dsimp only [eulerSlopeCoefficient]
  congr 1
  apply mixedEuler_perm
  simpa only [List.replicate_succ, List.cons_append, Nat.add_sub_add_right,
    List.append_nil] using
    (List.perm_middle (a := H)
      (l₁ := List.replicate k H ++ List.replicate (d-k) L) (l₂ := [])).symm

theorem eulerSlopePolynomial_derivative_eval_nat_div [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1) (a b : ℕ) (hb : 0 < b) :
    (b : ℝ)^d * (eulerSlopePolynomial p (d+1) L H).derivative.eval ((a : ℝ)/b) =
      (d+1 : ℕ) *
        (mixedEuler p (d+1) (H :: List.replicate d (slopeBundle L H a b)) : ℝ) := by
  rw [eulerSlopePolynomial, mixedSlopePolynomial_derivative_eval]
  have hc : (fun k => eulerSlopeCoefficient p (d+1) L H (k+1)) =
      fun k => (mixedEuler p (d+1)
        (List.replicate k H ++ List.replicate (d-k) L ++ [H]) : ℝ) := by
    funext k
    exact eulerSlopeCoefficient_succ p d L H k
  rw [hc]
  have he := mixedEuler_slopeBundle_eq_append p H hH L (d+1)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hdim) a b d hb [H] (by simp)
  have hp : mixedEuler p (d+1) (List.replicate d (slopeBundle L H a b) ++ [H]) =
      mixedEuler p (d+1) (H :: List.replicate d (slopeBundle L H a b)) := by
    apply mixedEuler_perm
    simpa only [List.append_nil] using
      (List.perm_middle (a := H) (l₁ := List.replicate d (slopeBundle L H a b)) (l₂ := []))
  rw [hp] at he
  calc
    _ = (d+1 : ℕ) * ((b : ℝ)^d * (mixedSlopePolynomial d (fun k =>
        (mixedEuler p (d+1) (List.replicate k H ++ List.replicate (d-k) L ++ [H]) : ℝ))).eval
          ((a : ℝ)/b)) := by ring
    _ = _ := by rw [← he]

theorem mixedEuler_pow_cons [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (L : LineBundle X) (n : ℕ)
    (ls : List (LineBundle X)) (hlen : ls.length+1=d) :
    mixedEuler p d (L.pow n :: ls) = (n : ℤ) * mixedEuler p d (L :: ls) := by
  have he := congrFun (mixedDifference_pow_cons_of_degree (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) L n ls hlen) (structureLineBundle X)
  simpa only [mixedEuler, mixedTop, Pi.smul_apply, nsmul_eq_mul,
    Pi.mul_apply, Pi.natCast_apply] using he

theorem topEuler_slopeBundle_split [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1) (a b : ℕ) :
    topEuler p (d+1) (slopeBundle L H a b) =
      (b : ℤ) * mixedEuler p (d+1) (L :: List.replicate d (slopeBundle L H a b)) +
      (a : ℤ) * mixedEuler p (d+1) (H :: List.replicate d (slopeBundle L H a b)) := by
  have hd : topologicalKrullDim X ≤ ((d+1 : ℕ) : WithBot ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hdim
  rw [← mixedEuler_replicate p (d+1), List.replicate_succ]
  change mixedEuler p (d+1) (((L.pow b).tensor (H.pow a)) ::
    List.replicate d (slopeBundle L H a b)) = _
  rw [mixedEuler_tensor_cons p H hH (d+1) hd _ _ _ (by simp),
    mixedEuler_pow_cons p H hH (d+1) hd L b _ (by simp),
    mixedEuler_pow_cons p H hH (d+1) hd H a _ (by simp)]

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoefficientBound
section
namespace OAI

noncomputable section
namespace PiExponent.ProjectiveCoefficientBound
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.AffineJetCoefficientInterface PiExponent.WeightedSliceDegree

def EventualBound {X : Scheme} {K ι : Type} [Field K]
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (L : LineBundle X) (ρ : ι → ℝ) (B : ℝ) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∀ e : Frame φ L, ∀ s : Sections L n,
    SupportBound ρ ((n : ℝ) * B) (AffineJetCoefficientInterface.coefficient φ L n e s)

variable {X : Scheme.{0}} {K ι σ : Type} [Field K] [Fintype σ] [Nonempty σ]

def HomogeneousPullbackBound
    (f : X ⟶ ProjectiveO1.projectiveSpace K σ)
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (ρ : ι → ℝ) (B : ℝ) : Prop :=
  ∀ n, ∀ e : Frame φ ((ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f),
    ∀ t : Sections (ProjectiveO1.lineBundle (R := K) (σ := σ)) n,
    ∀ p : MvPolynomial.homogeneousSubmodule σ K n,
    (∀ z, dehomogenize z p.val = ProjectiveO1.globalSectionChartPolynomial (R := K) n z
      (ProjectiveSectionInterface.sectionHom (ProjectiveO1.lineBundle (R := K) (σ := σ)) n t)) →
    SupportBound ρ ((n : ℝ) * B)
      (AffineJetCoefficientInterface.coefficient φ
        ((ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f) n e
        (ProjectiveSectionInterface.pullback (ProjectiveO1.lineBundle (R := K) (σ := σ)) f n t))

theorem eventual_of_homogeneous
    (f : X ⟶ ProjectiveO1.projectiveSpace K σ) [IsClosedImmersion f]
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (ρ : ι → ℝ) (B : ℝ) (h : HomogeneousPullbackBound f φ ρ B) :
    EventualBound φ ((ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f) ρ B := by
  obtain ⟨N, hN⟩ := ProjectiveSectionInterface.eventual_homogeneous_extension f
  refine ⟨N, fun n hn e s => ?_⟩
  obtain ⟨t, p, ht, hp⟩ := hN n hn s
  rw [← ht]
  exact h n e t p hp

end PiExponent.ProjectiveCoefficientBound
end

end OAI
end
