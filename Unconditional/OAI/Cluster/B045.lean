-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.Cluster.B023
import OAI.Cluster.B025
import OAI.Cluster.B042
import OAI.Cluster.B003
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import OAI.Cluster.B044
import OAI.Cluster.B018
import OAI.Cluster.B040
import OAI.Cluster.B037
import OAI.Cluster.B020
import OAI.Cluster.B017
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Noetherian

-- Begin OAI.NumberTheory.PiExponent.Jets.BranchContactIdeal
section
namespace OAI

noncomputable section
namespace PiExponent.BranchContactIdeal
open IsDiscreteValuationRing

variable {A ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

def powerIdeal (z : ι → A) (e : ι → ℕ) : Ideal A :=
  Ideal.span (Set.range (fun i => z i ^ e i))

theorem powerIdeal_eq_singleton (z : ι → A) (e : ι → ℕ) (i : ι)
    (hmin : ∀ j, addVal A (z i ^ e i) ≤ addVal A (z j ^ e j)) :
    powerIdeal z e = Ideal.span {z i ^ e i} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr (addVal_le_iff_dvd.mp (hmin j))
  · rw [Ideal.span_le]
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    exact Ideal.subset_span (Set.mem_range_self i)

theorem addVal_pow_toNat {a : A} (ha : a ≠ 0) (n : ℕ) :
    (addVal A (a ^ n)).toNat = n * (addVal A a).toNat := by
  have ht : addVal A a ≠ ⊤ := addVal_eq_top_iff.not.mpr ha
  rw [(addVal A).map_pow, ← ENat.natCast_toNat ht]
  simp [nsmul_eq_mul]

variable [Fintype ι] [Algebra ℂ A]
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]

def contact (v : ι → ℚ) (z : ι → A) (hne : ∃ i, z i ≠ 0) : ℚ :=
  BranchContact.contact v (fun i => DVRBranch.expansion ℂ A (z i)) (by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,(map_ne_zero_iff _ (DVRBranch.expansion_injective ℂ A)).mpr hi⟩)

theorem exists_generator_colength_eq_contact
    (v : ι → ℚ) (hv : ∀ i, 0 < v i) (z : ι → A) (hne : ∃ i, z i ≠ 0)
    (R : ℚ) (e : ι → ℕ) (he : ∀ i, v i * (e i : ℚ) = R) :
    ∃ i, z i ≠ 0 ∧ powerIdeal z e = Ideal.span {z i ^ e i} ∧
      ((Module.length A (A ⧸ powerIdeal z e)).toNat : ℚ) = R * contact v z hne := by
  classical
  let a : ι → PowerSeries ℂ := fun i => DVRBranch.expansion ℂ A (z i)
  have han : ∃ i, a i ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,(map_ne_zero_iff _ (DVRBranch.expansion_injective ℂ A)).mpr hi⟩
  obtain ⟨i,hi,hatt⟩ := BranchContact.exists_attains v a han
  have hzi : z i ≠ 0 := fun hz => hi (by simp [a,hz])
  have hival : (contact v z hne) * v i = ((addVal A (z i)).toNat : ℚ) := by
    have h := (eq_div_iff (ne_of_gt (hv i))).mp hatt
    simpa only [contact, a, DVRBranch.expansion_order] using h
  have hiR : ((addVal A (z i ^ e i)).toNat : ℚ) = R * contact v z hne := by
    rw [addVal_pow_toNat hzi, Nat.cast_mul, ← hival, ← he i]
    ring
  have hmin : ∀ j, addVal A (z i ^ e i) ≤ addVal A (z j ^ e j) := by
    intro j
    by_cases hzj : z j = 0
    · by_cases hej : e j = 0
      · have hR : R = 0 := by simpa [hej] using (he j).symm
        have hi0 : e i = 0 := by
          have hh := he i
          rw [hR, mul_eq_zero] at hh
          exact_mod_cast hh.resolve_left (ne_of_gt (hv i))
        simp [hej,hi0]
      · simp [hzj,zero_pow hej]
    · have haj : a j ≠ 0 := (map_ne_zero_iff _ (DVRBranch.expansion_injective ℂ A)).mpr hzj
      have hb := BranchContact.contact_bound v hv a han j (a j).order.toNat
        (PowerSeries.coe_toNat_order haj).symm
      have hb' : contact v z hne * v j ≤ ((addVal A (z j)).toNat : ℚ) := by
        simpa only [contact, a, DVRBranch.expansion_order] using hb
      have hrat : ((addVal A (z i ^ e i)).toNat : ℚ) ≤
          ((addVal A (z j ^ e j)).toNat : ℚ) := by
        rw [hiR, addVal_pow_toNat hzj, Nat.cast_mul, ← he j]
        nlinarith [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (e j) : (0:ℚ) ≤ e j)]
      have hnat : (addVal A (z i ^ e i)).toNat ≤ (addVal A (z j ^ e j)).toNat := by
        exact_mod_cast hrat
      rw [← ENat.natCast_toNat (addVal_eq_top_iff.not.mpr (pow_ne_zero _ hzi)),
        ← ENat.natCast_toNat (addVal_eq_top_iff.not.mpr (pow_ne_zero _ hzj))]
      exact_mod_cast hnat
  have heq := powerIdeal_eq_singleton z e i hmin
  refine ⟨i,hzi,heq,?_⟩
  rw [heq, CurveLocalOrder.length_quotient_span_eq_addVal (pow_ne_zero _ hzi)]
  exact hiR

theorem colength_eq_contact
    (v : ι → ℚ) (hv : ∀ i, 0 < v i) (z : ι → A) (hne : ∃ i, z i ≠ 0)
    (R : ℚ) (e : ι → ℕ) (he : ∀ i, v i * (e i : ℚ) = R) :
    ((Module.length A (A ⧸ powerIdeal z e)).toNat : ℚ) = R * contact v z hne := by
  obtain ⟨_,_,_,h⟩ := exists_generator_colength_eq_contact v hv z hne R e he
  exact h

end PiExponent.BranchContactIdeal

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.FormalBranchContact
section
namespace OAI

noncomputable section

namespace PiExponent.FormalBranchContact

open FormalBranchEvaluation

theorem composedLogTails_strict_contact {m : ℕ}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (a : Fin (m+1) → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0)
    (ha : ∀ i, PowerSeries.constantCoeff (a i) = 0)
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ < (T i : ℚ) * v 0) :
    ∀ i (k : ℕ), (composedLogTails a T i).order = (k : ℕ∞) →
      BranchContact.contact v a hne * v i < (k : ℚ) := by
  intro i k hk
  cases i using Fin.cases with
  | zero => simp [composedLogTails] at hk
  | succ i => exact composed_logTail_strict_contact v hv a hne ha T hT i k hk

theorem truncatedBranchCoordinates_not_all_zero {m : ℕ}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (c : Fin m → ℂ) (y : PowerSeries ℂ) (x : Fin m → PowerSeries ℂ)
    (hy : PowerSeries.constantCoeff y = 1)
    (hx : ∀ i, PowerSeries.constantCoeff (x i) = c i)
    (hne : ∃ i, branchCoordinates c y x i ≠ 0)
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ < (T i : ℚ) * v 0) :
    ∃ i, truncatedBranchCoordinates c y x T i ≠ 0 := by
  rw [truncatedBranchCoordinates_eq_add_tail c y x T hy]
  exact BranchContact.add_not_all_zero v hv _ _ hne
    (composedLogTails_strict_contact v hv _ hne
      (branchCoordinates_constantCoeff c y x hy hx) T hT)

theorem contact_truncatedBranchCoordinates_eq {m : ℕ}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (c : Fin m → ℂ) (y : PowerSeries ℂ) (x : Fin m → PowerSeries ℂ)
    (hy : PowerSeries.constantCoeff y = 1)
    (hx : ∀ i, PowerSeries.constantCoeff (x i) = c i)
    (hne : ∃ i, branchCoordinates c y x i ≠ 0)
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ < (T i : ℚ) * v 0) :
    BranchContact.contact v (truncatedBranchCoordinates c y x T)
      (truncatedBranchCoordinates_not_all_zero v hv c y x hy hx hne T hT) =
        BranchContact.contact v (branchCoordinates c y x) hne := by
  have hh := BranchContact.contact_add_high_tail v hv
    (branchCoordinates c y x) (composedLogTails (branchCoordinates c y x) T) hne
    (composedLogTails_strict_contact v hv _ hne
      (branchCoordinates_constantCoeff c y x hy hx) T hT)
  simpa only [← truncatedBranchCoordinates_eq_add_tail c y x T hy] using hh

end PiExponent.FormalBranchContact

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Analysis.LogarithmicContactIdeal
section
namespace OAI

noncomputable section

namespace PiExponent.LogarithmicContactIdeal

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra ℂ A] [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]

def truncatedCoordinates {m : ℕ} (c : Fin m → ℂ) (y : A) (x : Fin m → A)
    (T : Fin m → ℕ) : Fin (m+1) → A :=
  Fin.cases (y-1) (fun i => x i - algebraMap ℂ A (c i) -
    Polynomial.aeval (y-1) (PowerSeries.trunc (T i) (PowerSeries.log ℂ)))

def logarithmicIdeal {m : ℕ} (c : Fin m → ℂ) (y : A) (x : Fin m → A)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) : Ideal A :=
  BranchContactIdeal.powerIdeal (truncatedCoordinates c y x T) e

theorem expansion_polynomial_aeval (z : A) (p : Polynomial ℂ) :
    DVRBranch.expansion ℂ A (Polynomial.aeval z p) =
      Polynomial.aeval (DVRBranch.expansion ℂ A z) p := by
  have hh : (DVRBranch.expansion ℂ A).comp (Polynomial.aeval z) =
      Polynomial.aeval (DVRBranch.expansion ℂ A z) := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun hh p

theorem expansion_truncatedCoordinates {m : ℕ}
    (c : Fin m → ℂ) (y : A) (x : Fin m → A) (T : Fin m → ℕ)
    (hy : CurveLocalOrder.residueAugmentation ℂ A y = 1) :
    (fun i => DVRBranch.expansion ℂ A (truncatedCoordinates c y x T i)) =
      FormalBranchContact.truncatedBranchCoordinates c (DVRBranch.expansion ℂ A y)
        (fun i => DVRBranch.expansion ℂ A (x i)) T := by
  have ht : PowerSeries.constantCoeff (DVRBranch.expansion ℂ A y - 1) = 0 := by
    simp [hy]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' ht
  funext i
  cases i using Fin.cases with
  | zero => simp [truncatedCoordinates, FormalBranchContact.truncatedBranchCoordinates]
  | succ i =>
    simp only [truncatedCoordinates, FormalBranchContact.truncatedBranchCoordinates,
      Fin.cases_succ, map_sub, map_one, AlgHom.commutes, expansion_polynomial_aeval]
    rw [PowerSeries.subst_coe hs]
    rfl

theorem truncatedCoordinates_nonzero {m : ℕ}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (c : Fin m → ℂ) (y : A) (x : Fin m → A)
    (hy : CurveLocalOrder.residueAugmentation ℂ A y = 1)
    (hx : ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c i)
    (hnc : y ≠ 1 ∨ ∃ i, x i ≠ algebraMap ℂ A (c i))
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ < (T i : ℚ) * v 0) :
    ∃ i, truncatedCoordinates c y x T i ≠ 0 := by
  have hn := FormalBranchContact.truncatedBranchCoordinates_not_all_zero v hv c
    (DVRBranch.expansion ℂ A y) (fun i => DVRBranch.expansion ℂ A (x i))
    (by simpa using hy) (fun i => by simpa using hx i)
    (DVRBranchJet.coordinates_nonzero c y x hnc) T hT
  rw [← expansion_truncatedCoordinates c y x T hy] at hn
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, ?_⟩
  intro hz
  apply hi
  change DVRBranch.expansion ℂ A (truncatedCoordinates c y x T i) = 0
  rw [hz, map_zero]

theorem branchContact_congr {ι : Type*} [Fintype ι]
    (v : ι → ℚ) (a b : ι → PowerSeries ℂ)
    (ha : ∃ i, a i ≠ 0) (hb : ∃ i, b i ≠ 0) (hab : a = b) :
    BranchContact.contact v a ha = BranchContact.contact v b hb := by
  subst b
  rfl

theorem truncated_contact_eq {m : ℕ}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (c : Fin m → ℂ) (y : A) (x : Fin m → A)
    (hy : CurveLocalOrder.residueAugmentation ℂ A y = 1)
    (hx : ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c i)
    (hnc : y ≠ 1 ∨ ∃ i, x i ≠ algebraMap ℂ A (c i))
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ < (T i : ℚ) * v 0) :
    BranchContactIdeal.contact v (truncatedCoordinates c y x T)
      (truncatedCoordinates_nonzero v hv c y x hy hx hnc T hT) =
        DVRBranchJet.contact v c y x hnc := by
  unfold BranchContactIdeal.contact DVRBranchJet.contact
  trans BranchContact.contact v
    (FormalBranchContact.truncatedBranchCoordinates c (DVRBranch.expansion ℂ A y)
      (fun i => DVRBranch.expansion ℂ A (x i)) T)
    (FormalBranchContact.truncatedBranchCoordinates_not_all_zero v hv c
      (DVRBranch.expansion ℂ A y) (fun i => DVRBranch.expansion ℂ A (x i))
      (by simpa using hy) (fun i => by simpa using hx i)
      (DVRBranchJet.coordinates_nonzero c y x hnc) T hT)
  · apply branchContact_congr
    exact expansion_truncatedCoordinates c y x T hy
  · exact FormalBranchContact.contact_truncatedBranchCoordinates_eq v hv c
      (DVRBranch.expansion ℂ A y) (fun i => DVRBranch.expansion ℂ A (x i))
      (by simpa using hy) (fun i => by simpa using hx i)
      (DVRBranchJet.coordinates_nonzero c y x hnc) T hT

theorem logarithmicIdeal_colength_eq_contact {m : ℕ}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (c : Fin m → ℂ) (y : A) (x : Fin m → A)
    (hy : CurveLocalOrder.residueAugmentation ℂ A y = 1)
    (hx : ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c i)
    (hnc : y ≠ 1 ∨ ∃ i, x i ≠ algebraMap ℂ A (c i))
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ < (T i : ℚ) * v 0)
    (R : ℚ) (e : Fin (m+1) → ℕ) (he : ∀ i, v i * (e i : ℚ) = R) :
    ((Module.length A (A ⧸ logarithmicIdeal c y x T e)).toNat : ℚ) =
      R * DVRBranchJet.contact v c y x hnc := by
  change ((Module.length A (A ⧸ BranchContactIdeal.powerIdeal
    (truncatedCoordinates c y x T) e)).toNat : ℚ) = _
  rw [BranchContactIdeal.colength_eq_contact v hv _
    (truncatedCoordinates_nonzero v hv c y x hy hx hnc T hT) R e he,
    truncated_contact_eq v hv c y x hy hx hnc T hT]

theorem logarithmicIdeal_colength_ne_top {m : ℕ}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (c : Fin m → ℂ) (y : A) (x : Fin m → A)
    (hy : CurveLocalOrder.residueAugmentation ℂ A y = 1)
    (hx : ∀ i, CurveLocalOrder.residueAugmentation ℂ A (x i) = c i)
    (hnc : y ≠ 1 ∨ ∃ i, x i ≠ algebraMap ℂ A (c i))
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ < (T i : ℚ) * v 0)
    (R : ℚ) (e : Fin (m+1) → ℕ) (he : ∀ i, v i * (e i : ℚ) = R) :
    Module.length A (A ⧸ logarithmicIdeal c y x T e) ≠ ⊤ := by
  obtain ⟨i, hi, heq, _⟩ := BranchContactIdeal.exists_generator_colength_eq_contact
    v hv (truncatedCoordinates c y x T)
    (truncatedCoordinates_nonzero v hv c y x hy hx hnc T hT) R e he
  change Module.length A (A ⧸ BranchContactIdeal.powerIdeal
    (truncatedCoordinates c y x T) e) ≠ ⊤
  rw [heq]
  exact CurveLocalOrder.principal_colength_ne_top (pow_ne_zero _ hi)

end PiExponent.LogarithmicContactIdeal

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.CompactJetPolynomial
section
namespace OAI

noncomputable section

namespace PiExponent.CompactJetPolynomial

open MvPolynomial AlgebraicJetPackets
open scoped BigOperators

variable {k : Type*} [Field k] {m : ℕ}

def center (c : Fin m → k) : Fin (m+1) → k := Fin.cases 1 c

def coordinates (c : Fin m → k) (G : Fin m → Polynomial k) (i : Fin (m+1)) :
    MvPolynomial (Fin (m+1)) k := inverseTriangularMap c G (X i)

def powerIdeal (c : Fin m → k) (G : Fin m → Polynomial k) (e : Fin (m+1) → ℕ) :
    Ideal (MvPolynomial (Fin (m+1)) k) :=
  Ideal.span (Set.range (fun i => coordinates c G i ^ e i))

theorem eval_center_inverse (c : Fin m → k) (G : Fin m → Polynomial k)
    (hG : ∀ i, (G i).eval 0 = 0) :
    (MvPolynomial.aeval (center c)).comp (inverseTriangularMap c G) =
      MvPolynomial.aeval (0 : Fin (m+1) → k) := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases with
  | zero => simp [center]
  | succ i =>
    simp only [AlgHom.comp_apply, inverseTriangularMap_X_succ, map_sub,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, ← Polynomial.aeval_algHom_apply]
    simp [center, Polynomial.coe_aeval_eq_eval, hG i]

theorem span_coordinates (c : Fin m → k) (G : Fin m → Polynomial k)
    (hG : ∀ i, (G i).eval 0 = 0) :
    Ideal.span (Set.range (coordinates c G)) = WeightedBezout.pointIdeal (center c) := by
  let φ := (inverseTriangularMap c G).toRingHom
  have hs : Function.Surjective φ := (triangularEquiv c G).symm.surjective
  have hc : (WeightedBezout.pointIdeal (center c)).comap φ =
      WeightedBezout.pointIdeal (0 : Fin (m+1) → k) := by
    ext P
    change MvPolynomial.aeval (center c) (inverseTriangularMap c G P) = 0 ↔
      MvPolynomial.aeval (0 : Fin (m+1) → k) P = 0
    rw [← AlgHom.comp_apply, eval_center_inverse c G hG]
  calc
    Ideal.span (Set.range (coordinates c G)) =
        (Ideal.span (Set.range (X (R := k) : Fin (m+1) → _))).map φ := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    _ = (WeightedBezout.pointIdeal (0 : Fin (m+1) → k)).map φ := by
      congr 1
      rw [WeightedBezout.pointIdeal_eq_span]
      simp
    _ = WeightedBezout.pointIdeal (center c) := by
      rw [← hc, Ideal.map_comap_of_surjective φ hs]

theorem radical_powerIdeal (c : Fin m → k) (G : Fin m → Polynomial k)
    (hG : ∀ i, (G i).eval 0 = 0) (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    (powerIdeal c G e).radical = WeightedBezout.pointIdeal (center c) := by
  apply le_antisymm
  · apply (Ideal.IsPrime.radical_le_iff
      (inferInstance : (WeightedBezout.pointIdeal (center c)).IsPrime)).mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hz : coordinates c G i ∈ WeightedBezout.pointIdeal (center c) := by
      rw [← span_coordinates c G hG]
      exact Ideal.subset_span ⟨i,rfl⟩
    change MvPolynomial.aeval (center c) (coordinates c G i ^ e i) = 0
    rw [map_pow, (WeightedBezout.mem_pointIdeal _ _).mp hz, zero_pow (he i).ne']
  · rw [← span_coordinates c G hG]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨e i, Ideal.subset_span ⟨i,rfl⟩⟩

def centerPoint (c : Fin m → k) : PrimeSpectrum (MvPolynomial (Fin (m+1)) k) :=
  ⟨WeightedBezout.pointIdeal (center c), inferInstance⟩

theorem zeroLocus_powerIdeal (c : Fin m → k) (G : Fin m → Polynomial k)
    (hG : ∀ i, (G i).eval 0 = 0) (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    PrimeSpectrum.zeroLocus (powerIdeal c G e : Set _) = {centerPoint c} := by
  rw [← PrimeSpectrum.zeroLocus_radical, radical_powerIdeal c G hG e he]
  exact PrimeSpectrum.zeroLocus_eq_singleton _

theorem zeroLocus_finset_prod_powerIdeal {J : Type*} (s : Finset J)
    (c : J → Fin m → k) (G : Fin m → Polynomial k)
    (hG : ∀ i, (G i).eval 0 = 0) (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    PrimeSpectrum.zeroLocus (((∏ j ∈ s, powerIdeal (c j) G e) : Ideal (MvPolynomial (Fin (m+1)) k)) : Set _) =
      (fun j => centerPoint (c j)) '' (s : Set J) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, PrimeSpectrum.zeroLocus_mul,
      zeroLocus_powerIdeal (c j) G hG e he, ih]
    simp

theorem zeroLocus_prod_powerIdeal {J : Type*} [Fintype J]
    (c : J → Fin m → k) (G : Fin m → Polynomial k)
    (hG : ∀ i, (G i).eval 0 = 0) (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    PrimeSpectrum.zeroLocus (((∏ j, powerIdeal (c j) G e) : Ideal (MvPolynomial (Fin (m+1)) k)) : Set _) =
      Set.range (fun j => centerPoint (c j)) := by
  simpa using zeroLocus_finset_prod_powerIdeal Finset.univ c G hG e he

def logPolynomials (T : Fin m → ℕ) : Fin m → Polynomial ℂ :=
  fun i => PowerSeries.trunc (T i) (PowerSeries.log ℂ)

@[simp] theorem logPolynomials_eval_zero (T : Fin m → ℕ) (i : Fin m) :
    (logPolynomials T i).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simp [logPolynomials, PowerSeries.coeff_trunc, PowerSeries.coeff_log]

theorem truncatedFormalJet_coordinates (c : Fin m → ℂ) (T : Fin m → ℕ)
    (i : Fin (m+1)) :
    FormalLogTruncation.truncatedFormalJet c T (coordinates c (logPolynomials T) i) =
      MvPowerSeries.X i := by
  change FormalLogTruncation.truncatedFormalJet c T
    (inverseTriangularMap c (fun j => PowerSeries.trunc (T j) (PowerSeries.log ℂ)) (X i)) = _
  rw [truncatedFormalJet_inverse]
  simp

theorem map_powerIdeal_truncatedFormalJet (c : Fin m → ℂ) (T : Fin m → ℕ)
    (e : Fin (m+1) → ℕ) :
    (powerIdeal c (logPolynomials T) e).map
      (FormalLogTruncation.truncatedFormalJet c T).toRingHom =
        JetGeometry.coordinatePowerIdeal (R := ℂ) e := by
  rw [powerIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  change FormalLogTruncation.truncatedFormalJet c T
    (coordinates c (logPolynomials T) i ^ e i) = MvPowerSeries.X i ^ e i
  rw [map_pow, truncatedFormalJet_coordinates]

theorem map_powerIdeal_pow_truncatedFormalJet (c : Fin m → ℂ) (T : Fin m → ℕ)
    (e : Fin (m+1) → ℕ) (n : ℕ) :
    (powerIdeal c (logPolynomials T) e ^ n).map
      (FormalLogTruncation.truncatedFormalJet c T).toRingHom =
        JetGeometry.coordinatePowerIdeal (R := ℂ) e ^ n := by
  rw [Ideal.map_pow, map_powerIdeal_truncatedFormalJet]

theorem truncatedFormalJet_mem_weighted_of_mem_pow (c : Fin m → ℂ) (T : Fin m → ℕ)
    (e : Fin (m+1) → ℕ) (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (P : MvPolynomial (Fin (m+1)) ℂ) (hP : P ∈ powerIdeal c (logPolynomials T) e ^ n) :
    FormalLogTruncation.truncatedFormalJet c T P ∈
      JetGeometry.rationalWeightedIdeal v hv (n * R) := by
  apply JetGeometry.coordinatePowerIdeal_pow_le_rational v hv e R he n
  rw [← map_powerIdeal_pow_truncatedFormalJet c T e n]
  exact Ideal.mem_map_of_mem _ hP

theorem formalJet_mem_weighted_of_mem_pow (c : Fin m → ℂ) (T : Fin m → ℕ)
    (e : Fin (m+1) → ℕ) (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (P : MvPolynomial (Fin (m+1)) ℂ) (hP : P ∈ powerIdeal c (logPolynomials T) e ^ n) :
    FormalLogJet.formalJet c P ∈ JetGeometry.rationalWeightedIdeal v hv (n * R) := by
  rw [← FormalLogTruncation.shiftMap_truncatedFormalJet c T P]
  exact FormalLogTruncation.shiftMap_mem_rationalWeightedIdeal
    (fun i => FormalLogTruncation.logTail (T i))
    (fun i => FormalLogTruncation.logTail_constantCoeff (T i)) v hv
    (fun i => FormalLogTruncation.logTail_mem_rationalWeightedIdeal v hv (T i) (v i.succ) (hT i))
    (n * R) _ (truncatedFormalJet_mem_weighted_of_mem_pow c T e v hv R he n P hP)

theorem formalJet_packet_zero_of_mem_pow (c : Fin m → ℂ) (T : Fin m → ℕ)
    (e : Fin (m+1) → ℕ) (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (P : MvPolynomial (Fin (m+1)) ℂ) (hP : P ∈ powerIdeal c (logPolynomials T) e ^ n) :
    JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet c P) = (fun _ => (0 : ℂ)) := by
  funext d
  exact formalJet_mem_weighted_of_mem_pow c T e v hv hT R he n P hP d.val d.property

theorem aeval_coordinates {A : Type*} [CommRing A] [Algebra ℂ A]
    (c : Fin m → ℂ) (T : Fin m → ℕ) (y : A) (x : Fin m → A) (i : Fin (m+1)) :
    MvPolynomial.aeval (Fin.cases y x) (coordinates c (logPolynomials T) i) =
      LogarithmicContactIdeal.truncatedCoordinates c y x T i := by
  cases i using Fin.cases with
  | zero => simp [coordinates, LogarithmicContactIdeal.truncatedCoordinates]
  | succ i =>
    simp only [coordinates, inverseTriangularMap_X_succ, map_sub,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Fin.cases_succ,
      ← Polynomial.aeval_algHom_apply, Fin.cases_zero, map_one,
      LogarithmicContactIdeal.truncatedCoordinates]
    rfl

theorem map_powerIdeal_aeval {A : Type*} [CommRing A] [Algebra ℂ A]
    (c : Fin m → ℂ) (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (y : A) (x : Fin m → A) :
    (powerIdeal c (logPolynomials T) e).map (MvPolynomial.aeval (Fin.cases y x)).toRingHom =
      LogarithmicContactIdeal.logarithmicIdeal c y x T e := by
  rw [powerIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  change MvPolynomial.aeval (Fin.cases y x) (coordinates c (logPolynomials T) i ^ e i) =
    LogarithmicContactIdeal.truncatedCoordinates c y x T i ^ e i
  rw [map_pow, aeval_coordinates]

end PiExponent.CompactJetPolynomial

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.JetPowerIdealCoprime
section
namespace OAI

noncomputable section
namespace PiExponent.JetPowerIdealCoprime
open MvPolynomial CompactJetPolynomial

variable {k : Type*} [Field k] {m : ℕ}

theorem pointIdeal_injective {σ : Type*} :
    Function.Injective (WeightedBezout.pointIdeal (k := k) (σ := σ)) := by
  intro a b hab
  funext i
  have hx : X i - C (a i) ∈ WeightedBezout.pointIdeal b := by
    rw [← hab]
    simp
  have hzero := (WeightedBezout.mem_pointIdeal b _).mp hx
  have hz : b i - a i = 0 := by simpa using hzero
  exact (sub_eq_zero.mp hz).symm

theorem center_pointIdeal_injective :
    Function.Injective (fun c : Fin m → k => WeightedBezout.pointIdeal (center c)) := by
  intro a b hab
  have h := pointIdeal_injective hab
  funext i
  exact congrFun h i.succ

theorem powerIdeal_pairwise_isCoprime {J : Type*}
    (c : J → Fin m → k) (hc : Function.Injective c)
    (G : Fin m → Polynomial k) (hG : ∀ i, (G i).eval 0 = 0)
    (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    Pairwise (fun i j => IsCoprime (powerIdeal (c i) G e) (powerIdeal (c j) G e)) := by
  intro i j hij
  have hp : IsCoprime (WeightedBezout.pointIdeal (center (c i)))
      (WeightedBezout.pointIdeal (center (c j))) := by
    apply Ideal.isCoprime_of_isMaximal
    intro heq
    exact hij (hc (center_pointIdeal_injective heq))
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply Ideal.radical_eq_top.mp
  rw [Ideal.radical_sup, radical_powerIdeal (c i) G hG e he,
    radical_powerIdeal (c j) G hG e he, hp.sup_eq, Ideal.radical_top]

theorem powerIdeal_pow_pairwise_isCoprime {J : Type*}
    (c : J → Fin m → k) (hc : Function.Injective c)
    (G : Fin m → Polynomial k) (hG : ∀ i, (G i).eval 0 = 0)
    (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) (n : ℕ) :
    Pairwise (fun i j => IsCoprime (powerIdeal (c i) G e ^ n) (powerIdeal (c j) G e ^ n)) := by
  intro i j hij
  exact (powerIdeal_pairwise_isCoprime c hc G hG e he hij).pow

end PiExponent.JetPowerIdealCoprime

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.WeightedCompactificationImmersion
section
namespace OAI

noncomputable section

namespace PiExponent.WeightedCompactification

open MvPolynomial HomogeneousLocalization
open PiExponentSeshadri.Projective
open AlgebraicGeometry CategoryTheory
open scoped HomogeneousIdeal

universe u
variable {R ι σ : Type u} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev projectiveMonomialMap (a : σ → ι →₀ ℕ) :
    Proj (imageGrade (R := R) a) ⟶ Proj (homogeneousSubmodule σ R) :=
  Proj.map (gradedImageMap a) (gradedMap_irrelevant_le_map _ (gradedImageMap_surjective a))

@[simp]
theorem projectiveMonomialMap_preimage (a : σ → ι →₀ ℕ) (s : σ) :
    projectiveMonomialMap (R := R) a ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule σ R) (X s) =
      Proj.basicOpen (imageGrade a) (imageCoordinate a s) := rfl


theorem projectiveMonomialMap_restrict (a : σ → ι →₀ ℕ) (s : σ) :
    projectiveMonomialMap (R := R) a ∣_ Proj.basicOpen (homogeneousSubmodule σ R) (X s) =
      (Proj.basicOpenIsoSpec (imageGrade (R := R) a) ((gradedImageMap a) (X s))
        ((gradedImageMap a).map_mem (isHomogeneous_X R s)) (by decide)).hom ≫
        Spec.map (CommRingCat.ofHom (Away.map (gradedImageMap (R := R) a) (X s))) ≫
          (Proj.basicOpenIsoSpec _ _ (isHomogeneous_X R s) (by decide)).inv := by
  let e := Proj.basicOpenIsoSpec (imageGrade (R := R) a) ((gradedImageMap a) (X s))
    ((gradedImageMap a).map_mem (isHomogeneous_X R s)) (by decide)
  apply (cancel_epi e.inv).1
  apply (cancel_mono (Proj.basicOpen (homogeneousSubmodule σ R) (X s)).ι).1
  have h := Proj.awayι_comp_map (gradedImageMap (R := R) a)
    (gradedMap_irrelevant_le_map _ (gradedImageMap_surjective a))
    (by decide : 0 < (1 : ℕ)) (X s) (isHomogeneous_X R s)
  simp only [Category.assoc, e, Iso.inv_hom_id_assoc]
  erw [Category.assoc, morphismRestrict_ι]
  simpa only [Proj.awayι, Category.assoc, projectiveMonomialMap,
    Proj.map_preimage_basicOpen] using h

instance projectiveMonomialMap_isClosedImmersion (a : σ → ι →₀ ℕ) :
    IsClosedImmersion (projectiveMonomialMap (R := R) a) := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun s : σ => Proj.basicOpen (homogeneousSubmodule σ R) (X s)) (standardChart_cover)
  intro s
  rw [projectiveMonomialMap_restrict]
  have : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Away.map (gradedImageMap (R := R) a) (X s)))) :=
    IsClosedImmersion.spec_of_surjective _
      (homogeneousAway_map_surjective (gradedImageMap a) (gradedImageMap_surjective a)
        (isHomogeneous_X R s))
  let eB := Proj.basicOpenIsoSpec (imageGrade (R := R) a) ((gradedImageMap a) (X s))
    ((gradedImageMap a).map_mem (isHomogeneous_X R s)) (by decide)
  let eA := Proj.basicOpenIsoSpec (homogeneousSubmodule σ R) (X s)
    (isHomogeneous_X R s) (by decide)
  change IsClosedImmersion (eB.hom ≫ _ ≫ eA.inv)
  have : IsClosedImmersion eB.hom := inferInstance
  have : IsClosedImmersion eA.inv := inferInstance
  exact IsClosedImmersion.comp _ _

end PiExponent.WeightedCompactification

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.WeightedProjectiveStructure
section
namespace OAI

noncomputable section

namespace PiExponent.WeightedCompactification

open MvPolynomial AlgebraicGeometry CategoryTheory

universe u
variable {R ι σ : Type u} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

def projection (a : σ → ι →₀ ℕ) :
    Proj (imageGrade (R := R) a) ⟶ Spec (CommRingCat.of R) :=
  projectiveMonomialMap a ≫ polynomialProjectiveProjection R σ

instance projection_proper [Finite σ] (a : σ → ι →₀ ℕ) :
    IsProper (projection (R := R) a) := by
  have : IsProper (projectiveMonomialMap (R := R) a) := inferInstance
  exact MorphismProperty.comp_mem (@IsProper) _ _ inferInstance inferInstance

theorem projection_closed_projective_factorization [Finite σ] (a : σ → ι →₀ ℕ) :
    ∃ e : Proj (imageGrade (R := R) a) ⟶ Proj (homogeneousSubmodule σ R),
      IsClosedImmersion e ∧ e ≫ polynomialProjectiveProjection R σ = projection a :=
  ⟨projectiveMonomialMap a, inferInstance, rfl⟩

end PiExponent.WeightedCompactification

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.CompositePullbackFrame
section
namespace OAI

noncomputable section
namespace PiExponent.CompositePullbackFrame
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y Z : Scheme.{0}}

private theorem mapIso_trans_inv_comp {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B T : C} {U : D} (e : A ≅ B) (u : F.obj B ≅ U)
    (s : A ⟶ T) :
    (F.mapIso e ≪≫ u).inv ≫ F.map s = u.inv ≫ F.map (e.inv ≫ s) := by
  simp only [Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc]

private theorem map_comp_iso_inv {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B T : C} {U : D} (u : U ⟶ F.obj A)
    (s : A ⟶ B) (e : B ≅ T) :
    (u ≫ F.map (s ≫ e.hom)) ≫ (F.mapIso e).inv = u ≫ F.map s := by
  simp only [Functor.mapIso_inv, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, Category.comp_id]

theorem exists_frame (f : X ⟶ Y) (φ : Z ⟶ X) [IsOpenImmersion φ]
    (V : Y.Opens) (g : Z ⟶ V.toScheme) (h : φ ≫ f = g ≫ V.ι)
    {M : Y.Modules} (e : M.restrict V.ι ≅ O V.toScheme) :
    ∃ E : ((Scheme.Modules.pullback f).obj M).restrict φ ≅ O Z,
      ∀ s : O Y ⟶ M,
        coefficient E (restrictSection φ (pullbackSection f s)) =
          g.appTop (coefficient e (restrictSection V.ι s)) := by
  let F := Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor φ
  let G := Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.pullback g
  let v : F ≅ G :=
    Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
      (Scheme.Modules.restrictFunctorIsoPullback φ) ≪≫
    Scheme.Modules.pullbackComp φ f ≪≫
    Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp g V.ι).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback V.ι).symm
      (Scheme.Modules.pullback g)
  let uF : F.obj (O Y) ≅ O Z :=
    (Scheme.Modules.restrictFunctor φ).mapIso (pullbackUnitIso f) ≪≫
      Scheme.Modules.restrictUnitIso φ
  let uG : G.obj (O Y) ≅ O Z :=
    (Scheme.Modules.pullback g).mapIso (Scheme.Modules.restrictUnitIso V.ι) ≪≫
      pullbackUnitIso g
  obtain ⟨E, hE⟩ := PullbackFrameCoefficient.exists_frame_natIso_all F G v uF uG
    (pullbackFrame g e)
  refine ⟨E, fun s => ?_⟩
  have hs : coefficient E (restrictSection φ (pullbackSection f s)) =
      coefficient (pullbackFrame g e) (pullbackSection g (restrictSection V.ι s)) := by
    simp only [restrictSection, pullbackSection]
    exact (congrArg (coefficient E)
      (mapIso_trans_inv_comp (Scheme.Modules.restrictFunctor φ)
        (pullbackUnitIso f) (Scheme.Modules.restrictUnitIso φ)
        ((Scheme.Modules.pullback f).map s)).symm).trans
      ((hE s).trans (congrArg (coefficient (pullbackFrame g e))
        (mapIso_trans_inv_comp (Scheme.Modules.pullback g)
          (Scheme.Modules.restrictUnitIso V.ι) (pullbackUnitIso g)
          ((Scheme.Modules.restrictFunctor V.ι).map s))))
  rw [hs, coefficient_pullback]

theorem exists_power_frame (L : LineBundle Y) (f : X ⟶ Y)
    (φ : Z ⟶ X) [IsOpenImmersion φ] (V : Y.Opens)
    (g : Z ⟶ V.toScheme) (h : φ ≫ f = g ≫ V.ι) (n : ℕ)
    (e : (modulePow Y L.sheaf n).restrict V.ι ≅ O V.toScheme) :
    ∃ E : (modulePow X (L.pullback f).sheaf n).restrict φ ≅ O Z,
      ∀ s : O Y ⟶ modulePow Y L.sheaf n,
        coefficient E (restrictSection φ (pullbackPowerSection L f n s)) =
          g.appTop (coefficient e (restrictSection V.ι s)) := by
  obtain ⟨E, hE⟩ := exists_frame f φ V g h e
  refine ⟨(Scheme.Modules.restrictFunctor φ).mapIso
    (PiExponentSeshadri.PullbackTensor.powIso f L n).symm ≪≫ E, fun s => ?_⟩
  erw [coefficient_transport]
  have hs : restrictSection φ (pullbackPowerSection L f n s) ≫
      ((Scheme.Modules.restrictFunctor φ).mapIso (PiExponentSeshadri.PullbackTensor.powIso f L n).symm).hom =
      restrictSection φ (pullbackSection f s) := by
    simp only [restrictSection, pullbackPowerSection, Functor.mapIso_hom, Iso.symm_hom]
    exact map_comp_iso_inv (Scheme.Modules.restrictFunctor φ)
      (Scheme.Modules.restrictUnitIso φ).inv (pullbackSection f s)
      (PiExponentSeshadri.PullbackTensor.powIso f L n)
  exact (congrArg (coefficient E) hs).trans (hE s)

end PiExponent.CompositePullbackFrame
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveGlobalPolynomialAlgebra
section
namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveGlobalPolynomialAlgebra
noncomputable section
open scoped BigOperators
open MvPolynomial
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponentSeshadri.Projective


variable {σ K : Type*} [Fintype σ] [CommRing K]

def chartExponent (i : σ) (b : σ →₀ ℕ) : ChartExponent i :=
  Finsupp.equivFunOnFinite.symm (fun j => b j.val)

@[simp] theorem chartExponent_apply (i : σ) (b : σ →₀ ℕ) (j : ChartVariables i) :
    chartExponent i b j = b j.val := rfl

theorem dehomogenize_monomial (i : σ) (b : σ →₀ ℕ) (r : K) :
    dehomogenize i (MvPolynomial.monomial b r) =
      MvPolynomial.monomial (chartExponent i b) r := by
  classical
  rw [dehomogenize, MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype, Finsupp.prod_fintype]
  · rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp
    apply Finset.prod_congr rfl
    intro j _
    simp [j.property]
  · intro j
    simp
  · intro j
    simp

theorem encode_chartExponent (i : σ) (n : ℕ) (b : σ →₀ ℕ) (hb : b.degree = n) :
    ProjectiveLaurentVertex.encode i (n : ℤ) (chartExponent i b) =
      GradedH0.encode n ⟨b, hb⟩ := by
  classical
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    rw [ProjectiveLaurentVertex.encode_self]
    erw [GradedH0.encode_apply]
    have hs : (b i : ℤ) + ∑ j : ChartVariables i, (b j.val : ℤ) = n := by
      rw [← Fintype.sum_eq_add_sum_subtype_ne (fun j => (b j : ℤ)) i,
        ← Nat.cast_sum, ← Finsupp.degree_eq_sum, hb]
    simpa only [chartExponent_apply] using (eq_sub_iff_add_eq.mpr hs).symm
  · change (ProjectiveLaurentVertex.encode i (n : ℤ) (chartExponent i b)).val
      (⟨j, hj⟩ : ChartVariables i) = _
    exact ProjectiveLaurentVertex.encode_other i (n : ℤ) (chartExponent i b) ⟨j, hj⟩

theorem polynomialLaurent_monomial (n : ℕ) (b : σ →₀ ℕ) (hb : b.degree = n) (r : K) :
    GradedH0.polynomialLaurent n ⟨MvPolynomial.monomial b r,
      MvPolynomial.isHomogeneous_monomial r hb⟩ =
      Finsupp.single (GradedH0.encode n ⟨b, hb⟩) r := by
  classical
  simp [GradedH0.polynomialLaurent, GradedH0.homogeneousPolynomialEquiv,
    MvPolynomial.monomial, GradedH0.exponentEquiv,
    AddMonoidAlgebra.supportedEquivFinsupp]
  have hs : (Finsupp.supportedEquivFinsupp (R := K) {b : σ →₀ ℕ | b.degree = n})
      ⟨Finsupp.single b r, Finsupp.single_mem_supported K r hb⟩ =
      Finsupp.single ⟨b, hb⟩ r := by
    apply (Finsupp.supportedEquivFinsupp (R := K) {b : σ →₀ ℕ | b.degree = n}).symm.injective
    apply Subtype.ext
    simp
  change (Finsupp.domLCongr (GradedH0.exponentEquiv n)
    ((Finsupp.supportedEquivFinsupp (R := K) {b : σ →₀ ℕ | b.degree = n})
      ⟨Finsupp.single b r, Finsupp.single_mem_supported K r hb⟩)).extendDomain = _
  rw [hs]
  change (Finsupp.domLCongr (GradedH0.exponentEquiv n)
    (Finsupp.single (⟨b, hb⟩ : GradedH0.PolynomialExponent (ι := σ) n) r)).extendDomain = _
  erw [Finsupp.domLCongr_single, Finsupp.extendDomain_single]
  rfl

theorem vertexLaurent_dehomogenize (i : σ) (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule σ K n) :
    vertexLaurent i (n : ℤ) (dehomogenize i p.val) = GradedH0.polynomialLaurent n p := by
  rcases p with ⟨p, hp⟩
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    change vertexLaurent i (n : ℤ) (dehomogenize i 0) = GradedH0.polynomialLaurent n 0
    simp only [map_zero]
  | add p q hp hq ihp ihq =>
    change vertexLaurent i (n : ℤ) (dehomogenize i (p + q)) =
      GradedH0.polynomialLaurent n (⟨p, hp⟩ + ⟨q, hq⟩)
    rw [map_add, map_add, map_add, ihp, ihq]
  | monomial b r hb =>
    have hd : b.degree = n := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hb
    rw [dehomogenize_monomial, vertexLaurent_monomial,
      polynomialLaurent_monomial n b hd r, encode_chartExponent i n b hd]

end
end PiExponent.GeometrySupport.ProjectiveGlobalPolynomialAlgebra

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationLocalRing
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

def parameterChartProjection : Spec (.of (parameterChart f hf)) ⟶ Spec (.of F[X]) :=
  letI := parameterPolynomialAlgebra f hf
  Spec.map (CommRingCat.ofHom (algebraMap F[X] (parameterChart f hf)))

instance parameterChartProjection_isFinite [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsFinite (parameterChartProjection f hf) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  rw [parameterChartProjection, IsFinite.SpecMap_iff]
  change (algebraMap F[X] (parameterChart f hf)).Finite
  rw [RingHom.finite_algebraMap]
  infer_instance

theorem parameterChart_localDVR [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : PrimeSpectrum (parameterChart f hf)) (hq : q.asIdeal ≠ ⊥) :
    IsDiscreteValuationRing (Localization.AtPrime q.asIdeal) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (parameterChart f hf) hq (Localization.AtPrime q.asIdeal)

theorem zeroChart_stalkDVR [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : PrimeSpectrum (parameterChart f hf)) (hq : q.asIdeal ≠ ⊥) :
    IsDiscreteValuationRing
      ((parameterCurve f hf).presheaf.stalk (zeroChartInclusion f hf q)) := by
  let := parameterChart_localDVR f hf q hq
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (zeroChartStalkIso f hf q).commRingCatIsoToRingEquiv.symm

theorem infinityChart_stalkDVR [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : PrimeSpectrum (parameterChart f⁻¹ (transcendental_inverse f hf)))
    (hq : q.asIdeal ≠ ⊥) :
    IsDiscreteValuationRing
      ((parameterCurve f hf).presheaf.stalk (infinityChartInclusion f hf q)) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let := parameterChart_localDVR f⁻¹ (transcendental_inverse f hf) q hq
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (infinityChartStalkIso f hf q).commRingCatIsoToRingEquiv.symm

theorem parameterCurve_stalkDVR [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) (hx : x ≠ genericPoint (parameterCurve f hf)) :
    IsDiscreteValuationRing ((parameterCurve f hf).presheaf.stalk x) := by
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · apply zeroChart_stalkDVR f hf q
    intro hq
    have heq : q = genericPoint (Spec (.of (parameterChart f hf))) := by
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hq
    apply hx
    rw [heq]
    exact genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)
  · apply infinityChart_stalkDVR f hf q
    intro hq
    have heq : q = genericPoint
        (Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))) := by
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hq
    apply hx
    rw [heq]
    exact genericPoint_eq_of_isOpenImmersion (infinityChartInclusion f hf)

theorem parameterCurve_stalkIntegrallyClosed [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) :
    IsIntegrallyClosed ((parameterCurve f hf).presheaf.stalk x) := by
  by_cases hx : x = genericPoint (parameterCurve f hf)
  · subst x
    change IsIntegrallyClosed (parameterCurve f hf).functionField
    infer_instance
  · let := parameterCurve_stalkDVR f hf x hx
    infer_instance

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveProperExtension
section
namespace OAI

noncomputable section
universe u
namespace PiExponent.CurveProperExtension
open AlgebraicGeometry CategoryTheory

theorem fractionMap_fromSpecStalk
    (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) := by
  change Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)) ≫
    X.fromSpecStalk x = _
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _

theorem exists_stalk_map
    {X Y S : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (η : Spec X.functionField ⟶ Y)
    (hη : η ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) (x : X) :
    ∃ φ : Spec (X.presheaf.stalk x) ⟶ Y,
      φ ≫ sY = X.fromSpecStalk x ≫ sX ∧
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ φ = η := by
  by_cases hx : x = genericPoint X
  · subst x
    refine ⟨η, hη, ?_⟩
    change Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)) ≫ η = η
    simp
  · let := hDVR x hx
    have hval : ValuativeCriterion sY := by
      have h : IsProper sY := inferInstance
      rw [IsProper.eq_valuativeCriterion] at h
      exact h.1.1.1
    let sq : ValuativeCommSq sY :=
      { R := X.presheaf.stalk x
        commRing := inferInstanceAs (CommRing (X.presheaf.stalk x))
        domain := inferInstanceAs (IsDomain (X.presheaf.stalk x))
        valuationRing := inferInstanceAs (ValuationRing (X.presheaf.stalk x))
        K := X.functionField
        field := inferInstanceAs (Field X.functionField)
        algebra := inferInstanceAs (Algebra (X.presheaf.stalk x) X.functionField)
        isFractionRing := inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)
        i₁ := η
        i₂ := X.fromSpecStalk x ≫ sX
        commSq := ⟨by
          rw [hη]
          exact (congrArg (fun g => g ≫ sX) (fractionMap_fromSpecStalk X x)).symm.trans
            (Category.assoc _ _ _)⟩ }
    obtain ⟨φ, hφ, hbase⟩ := (hval.existence sq).exists_lift
    exact ⟨φ, hbase, hφ⟩

theorem parameterCurve_exists_stalk_map
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    {Y S : Scheme.{u}}
    (sX : CurveNormalizationModel.parameterCurve f hf ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (η : Spec (CurveNormalizationModel.parameterCurve f hf).functionField ⟶ Y)
    (hη : η ≫ sY = (CurveNormalizationModel.parameterCurve f hf).fromSpecStalk
      (genericPoint (CurveNormalizationModel.parameterCurve f hf)) ≫ sX)
    (x : CurveNormalizationModel.parameterCurve f hf) :
    ∃ φ : Spec ((CurveNormalizationModel.parameterCurve f hf).presheaf.stalk x) ⟶ Y,
      φ ≫ sY = (CurveNormalizationModel.parameterCurve f hf).fromSpecStalk x ≫ sX ∧
      Spec.map (CommRingCat.ofHom (algebraMap
        ((CurveNormalizationModel.parameterCurve f hf).presheaf.stalk x)
        (CurveNormalizationModel.parameterCurve f hf).functionField)) ≫ φ = η :=
  exists_stalk_map sX sY (CurveNormalizationModel.parameterCurve_stalkDVR f hf) η hη x

end PiExponent.CurveProperExtension

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationDimension
section
namespace OAI

noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponent.CurveZeroPole
open scoped Polynomial

universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)

def parameterCurveOpenCover : (parameterCurve f hf).OpenCover where
  I₀ := Bool
  X b := if b then Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))
    else Spec (.of (parameterChart f hf))
  f b := by
    cases b
    · exact zeroChartInclusion f hf
    · exact infinityChartInclusion f hf
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨false, q, rfl⟩
      · exact ⟨true, q, rfl⟩
    · intro b
      cases b <;> infer_instance

instance parameterChart_noetherian [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsNoetherianRing (parameterChart f hf) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  infer_instance

instance parameterCurve_noetherian [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsNoetherian (parameterCurve f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  have hlocal : ∀ b, IsLocallyNoetherian ((parameterCurveOpenCover f hf).X b) := by
    intro b
    cases b <;> dsimp [parameterCurveOpenCover] <;> infer_instance
  have : IsLocallyNoetherian (parameterCurve f hf) :=
    (isLocallyNoetherian_iff_openCover (parameterCurveOpenCover f hf)).mpr hlocal
  exact ⟨⟩

attribute [local instance] specializationOrder

theorem parameterCurve_dimension_le_one [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    topologicalKrullDim (parameterCurve f hf) ≤ 1 := by
  have hs (x : parameterCurve f hf) :
      ringKrullDim ((parameterCurve f hf).presheaf.stalk x) ≤ 1 := by
    by_cases hx : x = genericPoint (parameterCurve f hf)
    · subst x
      change ringKrullDim (parameterCurve f hf).functionField ≤ 1
      have h : Ring.KrullDimLE 1 (parameterCurve f hf).functionField := inferInstance
      exact (Ring.krullDimLE_iff.mp h)
    · let := parameterCurve_stalkDVR f hf x hx
      exact (Ring.krullDimLE_iff.mp (inferInstance :
        Ring.KrullDimLE 1 ((parameterCurve f hf).presheaf.stalk x)))
  change Order.krullDim (IrreducibleCloseds (parameterCurve f hf)) ≤ 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := parameterCurve f hf)),
    Order.krullDim_eq_iSup_coheight]
  exact iSup_le fun x => by simpa only [ringKrullDim_stalk_eq_coheight] using hs x

theorem parameterCurve_isClosed_of_ne_generic [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) (hx : x ≠ genericPoint (parameterCurve f hf)) :
    IsClosed ({x} : Set (parameterCurve f hf)) := by
  apply closure_subset_iff_isClosed.mp
  intro y hy
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  by_contra hne
  have hylt : y < x := lt_of_le_of_ne hyx (by simpa using hne)
  have hdim : Order.krullDim (parameterCurve f hf) ≤ 1 := by
    have h := parameterCurve_dimension_le_one f hf
    change Order.krullDim (IrreducibleCloseds (parameterCurve f hf)) ≤ 1 at h
    rwa [Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := parameterCurve f hf))] at h
  have hyco : Order.coheight y ≤ (1 : ℕ∞) := by
    exact_mod_cast (Order.coheight_le_krullDim y).trans hdim
  have hxco : Order.coheight x < (1 : ℕ∞) :=
    Order.coheight_le_coe_iff.mp hyco x hylt
  have hxmax : IsMax x := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hxco)
  exact hx hxmax.eq_top

theorem parameterCurve_exists_nongeneric [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    ∃ x : parameterCurve f hf, x ≠ genericPoint (parameterCurve f hf) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  obtain ⟨q⟩ := (inferInstance : Nonempty ((zeroPrime F).primesOver S))
  let z : PrimeSpectrum S := ⟨q.val, q.property.1⟩
  have hz : z.asIdeal ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot F) q.property
  refine ⟨zeroChartInclusion f hf z, ?_⟩
  intro heq
  have hgen := genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)
  have he : z = genericPoint (Spec (.of S)) :=
    (zeroChartInclusion f hf).isOpenEmbedding.injective (heq.trans hgen.symm)
  apply hz
  rw [he, genericPoint_eq_bot_of_affine]
  rfl

theorem parameterCurve_isClosed_iff_ne_generic [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) :
    IsClosed ({x} : Set (parameterCurve f hf)) ↔
      x ≠ genericPoint (parameterCurve f hf) := by
  constructor
  · intro hclosed heq
    subst x
    obtain ⟨y, hy⟩ := parameterCurve_exists_nongeneric f hf
    have hy' : y ∈ closure ({genericPoint (parameterCurve f hf)} :
        Set (parameterCurve f hf)) := by rw [genericPoint_closure]; trivial
    rw [hclosed.closure_eq] at hy'
    exact hy hy'
  · exact parameterCurve_isClosed_of_ne_generic f hf x

end PiExponent.CurveNormalizationModel

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationOverlap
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

theorem zeroOverlap_range :
    letI := parameterPolynomialAlgebra f hf
    Set.range (zeroOverlap f hf) =
      (PrimeSpectrum.basicOpen (algebraMap F[X] (parameterChart f hf) Polynomial.X) :
        Set (PrimeSpectrum (parameterChart f hf))) := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  let := parameterLaurent_scalarTower f hf
  let : Algebra (parameterChart f hf) (parameterLaurentChart f hf) :=
    (parameterChartOverlapHom f hf).toAlgebra
  have hX : algebraMap F[X] E Polynomial.X = f := by
    rw [parameterPolynomialAlgebra_map]; simp
  have : IsLocalization.Away f E := IsLocalization.of_le_isUnit (by
    rintro x ⟨n, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hf.ne_zero).pow n)
  have : IsLocalization.Away (algebraMap F[X] E Polynomial.X) E := by
    simpa only [hX] using (inferInstance : IsLocalization.Away f E)
  have : IsLocalization.Away (algebraMap F[X] (parameterChart f hf) Polynomial.X)
      (parameterLaurentChart f hf) :=
    integralClosureTower_isLocalizationAway (S := LaurentPolynomial F) (E := E) Polynomial.X
  exact PrimeSpectrum.localization_away_comap_range _ _

theorem infinityOverlap_range :
    letI := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
    Set.range (infinityOverlap f hf) =
      (PrimeSpectrum.basicOpen
        (algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf)) Polynomial.X) :
        Set (PrimeSpectrum (parameterChart f⁻¹ (transcendental_inverse f hf)))) := by
  let e := (reciprocalLaurentChartEquiv f hf).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  let g := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso g :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom)
  have hfac : infinityOverlap f hf =
      g ≫ zeroOverlap f⁻¹ (transcendental_inverse f hf) := by
    unfold infinityOverlap zeroOverlap
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hrange : Set.range (infinityOverlap f hf) =
      Set.range (zeroOverlap f⁻¹ (transcendental_inverse f hf)) := by
    rw [hfac]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := g.surjective z
      exact ⟨w, rfl⟩
  exact hrange.trans (zeroOverlap_range f⁻¹ (transcendental_inverse f hf))

theorem infinityChart_mem_zero_iff
    (x : Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))) :
    infinityChartInclusion f hf x ∈ Set.range (zeroChartInclusion f hf) ↔
      x ∈ Set.range (infinityOverlap f hf) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, fi, fj, z, hzi, hzj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (Limits.span (zeroOverlap f hf) (infinityOverlap f hf))).mp hy
    cases k with
    | none =>
      refine ⟨z, ?_⟩
      have he : fj = Limits.WalkingSpan.Hom.snd := Subsingleton.elim _ _
      simpa only [he, Limits.span_map_snd] using hzj
    | some k =>
      cases k with
      | left =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.left) (some Limits.WalkingPair.right) from fj)
      | right =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.right) (some Limits.WalkingPair.left) from fi)
  · rintro ⟨z, rfl⟩
    refine ⟨zeroOverlap f hf z, ?_⟩
    exact congrArg (fun g => g z) (parameterCurve_overlap_compatibility f hf)

theorem zeroChart_mem_infinity_iff
    (x : Spec (.of (parameterChart f hf))) :
    zeroChartInclusion f hf x ∈ Set.range (infinityChartInclusion f hf) ↔
      x ∈ Set.range (zeroOverlap f hf) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, fi, fj, z, hzi, hzj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (Limits.span (zeroOverlap f hf) (infinityOverlap f hf))).mp hy.symm
    cases k with
    | none =>
      refine ⟨z, ?_⟩
      have he : fi = Limits.WalkingSpan.Hom.fst := Subsingleton.elim _ _
      simpa only [he, Limits.span_map_fst] using hzi
    | some k =>
      cases k with
      | left =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.left) (some Limits.WalkingPair.right) from fj)
      | right =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.right) (some Limits.WalkingPair.left) from fi)
  · rintro ⟨z, rfl⟩
    refine ⟨infinityOverlap f hf z, ?_⟩
    exact congrArg (fun g => g z) (parameterCurve_overlap_compatibility f hf).symm

end PiExponent.CurveNormalizationModel

end

end OAI
end
