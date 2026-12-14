-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import SupportCore
import Mathlib.AlgebraicGeometry.Stalk
import OAI.NumberTheory.PiExponent.Analysis.FormalLogTruncation
import OAI.Cluster.B023
import OAI.NumberTheory.PiExponent.Jets.FormalJetIndices
import OAI.NumberTheory.PiExponent.Jets.JetGeometry
import OAI.NumberTheory.PiExponent.Approximation.WeightedSliceDegree
import OAI.Cluster.B012
import OAI.Cluster.B017
import OAI.NumberTheory.PiExponent.Polynomials.SimplexCounting
import OAI.NumberTheory.PiExponent.Polynomials.SimplexRationalWeights
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Normalization
import OAI.Cluster.B022

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveComponentStalks
section
namespace OAI

namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

theorem generic_iff_no_proper_generalization {T : Type*} [TopologicalSpace T] [QuasiSober T]
    (x : T) : x ∈ genericPoints T ↔ ∀ y : T, y ⤳ x → x ⤳ y := by
  constructor
  · intro hx y hy
    apply specializes_iff_closure_subset.mpr
    exact hx.2 isIrreducible_singleton.closure hy.closure_subset
  · intro hx
    let C : irreducibleComponents T :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    let y := (genericPoints.ofComponent C).val
    have hy : y ⤳ x := (genericPoints.isGenericPoint_ofComponent C).specializes
      mem_irreducibleComponent
    have he : closure ({x} : Set T) = C.val := by
      apply Set.Subset.antisymm
      · exact closure_minimal (Set.singleton_subset_iff.mpr mem_irreducibleComponent)
          (isClosed_of_mem_irreducibleComponents C.val C.property)
      · rw [← (genericPoints.isGenericPoint_ofComponent C).def]
        exact (hx y hy).closure_subset
    change closure ({x} : Set T) ∈ irreducibleComponents T
    rw [he]
    exact C.property

theorem generic_embedding_iff {T S : Type*} [TopologicalSpace T] [QuasiSober T]
    [TopologicalSpace S] [QuasiSober S] {f : S → T} (hf : IsEmbedding f)
    (hstable : ∀ y : S, ∀ x : T, x ⤳ f y → x ∈ Set.range f) (y : S) :
    y ∈ genericPoints S ↔ f y ∈ genericPoints T := by
  rw [generic_iff_no_proper_generalization, generic_iff_no_proper_generalization]
  constructor
  · intro hy x hx
    obtain ⟨z,rfl⟩ := hstable y x hx
    exact (hy z (hf.isInducing.specializes_iff.mp hx)).map hf.continuous
  · intro hy z hz
    exact hf.isInducing.specializes_iff.mp (hy (f z) (hz.map hf.continuous))

def genericPointsEmbeddingEquiv {T S : Type*} [TopologicalSpace T] [QuasiSober T]
    [TopologicalSpace S] [QuasiSober S] {f : S → T} (hf : IsEmbedding f)
    (hstable : ∀ y : S, ∀ x : T, x ⤳ f y → x ∈ Set.range f) :
    genericPoints S ≃ {x : genericPoints T // x.val ∈ Set.range f} := by
  let g : genericPoints S → {x : genericPoints T // x.val ∈ Set.range f} := fun y =>
    ⟨⟨f y.val, (generic_embedding_iff hf hstable y.val).mp y.property⟩, ⟨y.val,rfl⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y h
    exact Subtype.ext (hf.injective (congrArg (fun z => z.val.val) h))
  · intro x
    obtain ⟨y,hy⟩ := x.property
    have hgen : y ∈ genericPoints S :=
      (generic_embedding_iff hf hstable y).mpr (hy ▸ x.val.property)
    exact ⟨⟨y,hgen⟩, Subtype.ext (Subtype.ext hy)⟩

def minimalPrimesGenericEquiv (A : CommRingCat) :
    minimalPrimes A ≃ genericPoints (Spec A) where
  toFun P := ⟨⟨P.val,P.property.1.1⟩, by
    change closure ({⟨P.val,P.property.1.1⟩} : Set (PrimeSpectrum A)) ∈
      irreducibleComponents (PrimeSpectrum A)
    rw [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes,
      PrimeSpectrum.vanishingIdeal_singleton]
    exact P.property⟩
  invFun y := ⟨y.val.asIdeal, by
    rw [← PrimeSpectrum.vanishingIdeal_singleton y.val]
    exact PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr y.property⟩
  left_inv P := rfl
  right_inv y := by rfl

theorem fromSpecStalk_generizing (X : Scheme.{0}) (x : X)
    (y : Spec (X.presheaf.stalk x)) (z : X) (hz : z ⤳ X.fromSpecStalk x y) :
    z ∈ Set.range (X.fromSpecStalk x) := by
  rw [Scheme.range_fromSpecStalk]
  have hy : X.fromSpecStalk x y ⤳ x := by
    have hmem : X.fromSpecStalk x y ∈ Set.range (X.fromSpecStalk x) := ⟨y,rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem
    exact hmem
  exact hz.trans hy

def genericPointsThroughEquiv (X : Scheme.{0}) (x : X) :
    {y : genericPoints X // y.val ∈ Set.range (X.fromSpecStalk x)} ≃
      {C : irreducibleComponents X // x ∈ C.val} where
  toFun y := ⟨genericPoints.component y.val, by
    have hmem : y.val.val ⤳ x :=
      (congrArg (fun S : Set X => y.val.val ∈ S)
        (Scheme.range_fromSpecStalk (X := X) (x := x))).mp y.property
    exact hmem.mem_closure⟩
  invFun C := ⟨genericPoints.ofComponent C.val, by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoints.isGenericPoint_ofComponent C.val).specializes C.property⟩
  left_inv y := by
    apply Subtype.ext
    exact genericPoints.ofComponent_component y.val
  right_inv C := by
    apply Subtype.ext
    exact genericPoints.component_ofComponent C.val

def stalkMinimalPrimesEquivComponentsThrough (X : Scheme.{0}) (x : X) :
    minimalPrimes (X.presheaf.stalk x) ≃
      {C : irreducibleComponents X // x ∈ C.val} :=
  (minimalPrimesGenericEquiv (X.presheaf.stalk x)).trans
    ((genericPointsEmbeddingEquiv (X.fromSpecStalk x).isEmbedding
      (fromSpecStalk_generizing X x)).trans (genericPointsThroughEquiv X x))

theorem stalkMinimalPrimesEquivComponentsThrough_point (X : Scheme.{0}) (x : X)
    (P : minimalPrimes (X.presheaf.stalk x)) :
    X.fromSpecStalk x (⟨P.val,P.property.1.1⟩ : Spec (X.presheaf.stalk x)) =
      (genericPoints.ofComponent
        (stalkMinimalPrimesEquivComponentsThrough X x P).val).val := by
  symm
  exact congrArg Subtype.val (genericPoints.ofComponent_component
    ((genericPointsEmbeddingEquiv (X.fromSpecStalk x).isEmbedding
      (fromSpecStalk_generizing X x))
        (minimalPrimesGenericEquiv (X.presheaf.stalk x) P)).val)

end
end PiExponent.CurveCycle

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.FromSpecStalkLocalIso
section
namespace OAI

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace PiExponent

universe u

theorem specMap_stalkMap_isIso_of_isLocalization
    (R S : CommRingCat.{u}) [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (y : Spec S) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap y) := by
  let e := IsLocalization.algEquiv M (Localization M) S
  have he : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
  have hmap : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := inferInstance
  have hstalk : IsIso ((Spec.map (CommRingCat.ofHom e.toRingHom)).stalkMap y) :=
    inferInstance
  have h : Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization M))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact e.toAlgHom.comp_algebraMap.symm
  rw [h, Scheme.Hom.stalkMap_comp]
  have hloc : IsIso ((Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization M)))).stalkMap
        (Spec.map (CommRingCat.ofHom e.toRingHom) y)) :=
    isIso_SpecMap_stakMap_localization R M _
  exact (asIso ((Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization M)))).stalkMap
        (Spec.map (CommRingCat.ofHom e.toRingHom) y)) ≪≫
    asIso ((Spec.map (CommRingCat.ofHom e.toRingHom)).stalkMap y)).isIso_hom

instance fromSpecStalk_stalkMap_isIso (X : Scheme.{u}) (x : X)
    (y : Spec (X.presheaf.stalk x)) :
    IsIso ((X.fromSpecStalk x).stalkMap y) := by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top x)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU, IsAffineOpen.fromSpecStalk,
    Scheme.Hom.stalkMap_comp]
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have : IsIso ((Spec.map (X.presheaf.germ U x hxU)).stalkMap y) :=
    specMap_stalkMap_isIso_of_isLocalization Γ(X, U) (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl y
  exact (asIso (hU.fromSpec.stalkMap ((Spec.map (X.presheaf.germ U x hxU)) y)) ≪≫
    asIso ((Spec.map (X.presheaf.germ U x hxU)).stalkMap y)).isIso_hom

def fromSpecStalkStalkIso (X : Scheme.{u}) (x : X)
    (y : Spec (X.presheaf.stalk x)) :
    X.presheaf.stalk (X.fromSpecStalk x y) ≅
      (Spec (X.presheaf.stalk x)).presheaf.stalk y :=
  asIso ((X.fromSpecStalk x).stalkMap y)

end PiExponent

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.MixedSlopePolynomial
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open Polynomial Finset

def mixedSlopePolynomial (d : ℕ) (c : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ range (d+1), C ((d.choose k : ℝ) * c k) * X^k

lemma mixedSlopePolynomial_eval (d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (mixedSlopePolynomial d c).eval t =
      ∑ k ∈ range (d+1), (d.choose k : ℝ) * c k * t^k := by
  simp only [mixedSlopePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

lemma mixedSlopePolynomial_eval_zero (d : ℕ) (c : ℕ → ℝ) :
    (mixedSlopePolynomial d c).eval 0 = c 0 := by
  rw [mixedSlopePolynomial_eval, Finset.sum_range_succ']
  simp

theorem mixedSlopePolynomial_derivative (d : ℕ) (c : ℕ → ℝ) :
    (mixedSlopePolynomial (d+1) c).derivative =
      C ((d+1 : ℕ) : ℝ) * mixedSlopePolynomial d (fun k => c (k+1)) := by
  unfold mixedSlopePolynomial
  rw [Polynomial.derivative_sum, Finset.sum_range_succ']
  simp only [Polynomial.derivative_C_mul_X_pow, Nat.cast_zero, mul_zero,
    C_0, zero_mul, add_zero, Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h : (((d+1).choose (k+1) : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ) =
      ((d+1 : ℕ) : ℝ) * (d.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq d k).symm
  rw [← mul_assoc, ← C_mul]
  congr 2
  calc
    _ = (((d+1).choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ)) * c (k+1) := by ring
    _ = _ := by rw [h]; ring

lemma mixedSlopePolynomial_derivative_eval (d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (mixedSlopePolynomial (d+1) c).derivative.eval t =
      (d+1 : ℕ) * (mixedSlopePolynomial d (fun k => c (k+1))).eval t := by
  rw [mixedSlopePolynomial_derivative]
  simp

theorem mixedSlopePolynomial_eval_div (d : ℕ) (c : ℕ → ℝ)
    (a b : ℝ) (hb : b ≠ 0) :
    b^d * (mixedSlopePolynomial d c).eval (a/b) =
      ∑ k ∈ range (d+1), (d.choose k : ℝ) * c k * b^(d-k) * a^k := by
  rw [mixedSlopePolynomial_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp : b^d = b^(d-k) * b^k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [div_pow, hp]
  field_simp

lemma mixedSlopePolynomial_natDegree_le (d : ℕ) (c : ℕ → ℝ) :
    (mixedSlopePolynomial d c).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Analysis.FormalLogTailOrder
section
namespace OAI

noncomputable section

namespace PiExponent.FormalBranchContact

open FormalLogTruncation

theorem logTail_order_ge (T : ℕ) : (T : ℕ∞) ≤ (logTail T).order :=
  PowerSeries.nat_le_order (logTail T) T (coeff_logTail_eq_zero T)

theorem composed_logTail_order_ge (T : ℕ) (t : PowerSeries ℂ)
    (ht : PowerSeries.constantCoeff t = 0) :
    (T : ℕ∞) * t.order ≤ PowerSeries.order (PowerSeries.subst t (logTail T)) := by
  calc
    (T : ℕ∞) * t.order = MvPowerSeries.order t * T := by
      rw [PowerSeries.order_eq_order, mul_comm]
    _ ≤ MvPowerSeries.order t * (logTail T).order :=
      mul_le_mul_right (logTail_order_ge T) _
    _ ≤ MvPowerSeries.order (PowerSeries.subst t (logTail T)) :=
      PowerSeries.le_order_subst t (PowerSeries.HasSubst.of_constantCoeff_zero' ht) _
    _ = PowerSeries.order (PowerSeries.subst t (logTail T)) := PowerSeries.order_eq_order.symm

theorem composed_logTail_strict_contact {m : ℕ}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (a : Fin (m+1) → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0)
    (ha : ∀ i, PowerSeries.constantCoeff (a i) = 0)
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ < (T i : ℚ) * v 0)
    (i : Fin m) (k : ℕ)
    (hk : PowerSeries.order (PowerSeries.subst (a 0) (logTail (T i))) = (k : ℕ∞)) :
    BranchContact.contact v a hne * v i.succ < (k : ℚ) := by
  have hTi : 0 < T i := by
    by_contra h
    have hz : T i = 0 := by omega
    have hh := hT i
    rw [hz, Nat.cast_zero, zero_mul] at hh
    exact (not_lt_of_ge (hv i.succ).le) hh
  have hb := composed_logTail_order_ge (T i) (a 0) (ha 0)
  rw [hk] at hb
  have hfinite : (a 0).order ≠ ⊤ := by
    intro htop
    have hTi0 : (T i : ℕ∞) ≠ 0 := by exact_mod_cast hTi.ne'
    simp only [htop, ENat.mul_top hTi0] at hb
    simp at hb
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinite
  rw [← hn] at hb
  have hnat : T i * n ≤ k := by exact_mod_cast hb
  have hcontact := BranchContact.contact_bound v hv a hne 0 n hn.symm
  have hμ := BranchContact.contact_pos v hv a hne ha
  calc
    BranchContact.contact v a hne * v i.succ <
        BranchContact.contact v a hne * ((T i : ℚ) * v 0) :=
      mul_lt_mul_of_pos_left (hT i) hμ
    _ = (T i : ℚ) * (BranchContact.contact v a hne * v 0) := by ring
    _ ≤ (T i : ℚ) * (n : ℚ) := mul_le_mul_of_nonneg_left hcontact (by positivity)
    _ ≤ (k : ℚ) := by exact_mod_cast hnat

end PiExponent.FormalBranchContact

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.FormalBranchCoordinates
section
namespace OAI

noncomputable section

namespace PiExponent.FormalBranchContact

open FormalBranchEvaluation FormalLogTruncation

def composedLogTails {m : ℕ} (a : Fin (m+1) → PowerSeries ℂ) (T : Fin m → ℕ) :
    Fin (m+1) → PowerSeries ℂ :=
  Fin.cases 0 (fun i => PowerSeries.subst (a 0) (logTail (T i)))

def truncatedBranchCoordinates {m : ℕ} (c : Fin m → ℂ) (y : PowerSeries ℂ)
    (x : Fin m → PowerSeries ℂ) (T : Fin m → ℕ) : Fin (m+1) → PowerSeries ℂ :=
  Fin.cases (y-1) (fun i => x i - PowerSeries.C (c i) -
    PowerSeries.subst (y-1)
      (PowerSeries.trunc (T i) (PowerSeries.log ℂ) : PowerSeries ℂ))

theorem branchCoordinates_constantCoeff {m : ℕ} (c : Fin m → ℂ) (y : PowerSeries ℂ)
    (x : Fin m → PowerSeries ℂ) (hy : PowerSeries.constantCoeff y = 1)
    (hx : ∀ i, PowerSeries.constantCoeff (x i) = c i) :
    ∀ i, PowerSeries.constantCoeff (branchCoordinates c y x i) = 0 := by
  intro i
  have hh := (branchCoordinates_hasSubst c y x hy hx).const_coeff i
  have hz := isNilpotent_iff_eq_zero.mp hh
  simpa only [PowerSeries.constantCoeff_eq] using hz

theorem truncatedBranchCoordinates_eq_add_tail {m : ℕ}
    (c : Fin m → ℂ) (y : PowerSeries ℂ) (x : Fin m → PowerSeries ℂ)
    (T : Fin m → ℕ) (hy : PowerSeries.constantCoeff y = 1) :
    truncatedBranchCoordinates c y x T =
      fun i => branchCoordinates c y x i + composedLogTails (branchCoordinates c y x) T i := by
  have ht : PowerSeries.constantCoeff (y-1) = 0 := by simp [hy]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' ht
  funext i
  cases i using Fin.cases with
  | zero => simp [truncatedBranchCoordinates, branchCoordinates, composedLogTails]
  | succ i =>
    simp only [truncatedBranchCoordinates, branchCoordinates, composedLogTails,
      Fin.cases_succ, Fin.cases_zero, logTail, PowerSeries.subst_sub hs]
    ring

theorem branchCoordinates_not_all_zero {m : ℕ}
    (c : Fin m → ℂ) (y : PowerSeries ℂ) (x : Fin m → PowerSeries ℂ)
    (hne : y ≠ 1 ∨ ∃ i, x i ≠ PowerSeries.C (c i)) :
    ∃ i, branchCoordinates c y x i ≠ 0 := by
  by_cases hy : y = 1
  · obtain ⟨i, hi⟩ := hne.resolve_left (not_not.mpr hy)
    refine ⟨i.succ, ?_⟩
    simpa [branchCoordinates, hy, PowerSeries.subst_zero_of_constantCoeff_zero
      PowerSeries.constantCoeff_log, sub_eq_zero] using hi
  · exact ⟨0, by simpa [branchCoordinates, sub_eq_zero] using hy⟩

end PiExponent.FormalBranchContact

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.PolynomialJetPackets
section
namespace OAI

noncomputable section
namespace PiExponent.PolynomialJetPackets
open MvPowerSeries JetGeometry

theorem polynomial_packet_surjective {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Function.Surjective (fun p : MvPolynomial (Fin n) R =>
      rationalCoefficientPacket v H (p : MvPowerSeries (Fin n) R)) := by
  classical
  let I := {d : Fin n →₀ ℕ // Finsupp.weight v d < H}
  let : Fintype I := Fintype.ofEquiv _ (FormalMatrixBridge.rationalJetIndexEquiv v hv H).symm
  intro packet
  change I → R at packet
  let p : MvPolynomial (Fin n) R := ∑ d : I, MvPolynomial.monomial d.val (packet d)
  refine ⟨p, ?_⟩
  funext d
  change coeff d.val (p : MvPowerSeries (Fin n) R) = packet d
  simp only [p, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Subtype.val_inj]
  change (∑ x : I, if x = (d : I) then packet x else 0) = packet d
  exact Fintype.sum_ite_eq' (d : I) packet

theorem polynomial_packets_surjective {R J : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Function.Surjective (fun p : J → MvPolynomial (Fin n) R =>
      fun j => rationalCoefficientPacket v H (p j : MvPowerSeries (Fin n) R)) := by
  intro packets
  choose p hp using fun j => polynomial_packet_surjective v hv H (packets j)
  exact ⟨p, funext hp⟩

end PiExponent.PolynomialJetPackets

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Jets.AlgebraicJetPackets
section
namespace OAI

noncomputable section
namespace PiExponent.AlgebraicJetPackets

open MvPolynomial
variable {R : Type*} [CommRing R] {m : ℕ}

def triangularMap (c : Fin m → R) (G : Fin m → Polynomial R) :
    MvPolynomial (Fin (m+1)) R →ₐ[R] MvPolynomial (Fin (m+1)) R :=
  MvPolynomial.aeval (Fin.cases (1 + X 0)
    (fun i => C (c i) + X i.succ + Polynomial.aeval (X 0) (G i)))

def inverseTriangularMap (c : Fin m → R) (G : Fin m → Polynomial R) :
    MvPolynomial (Fin (m+1)) R →ₐ[R] MvPolynomial (Fin (m+1)) R :=
  MvPolynomial.aeval (Fin.cases (X 0 - 1)
    (fun i => X i.succ - C (c i) - Polynomial.aeval (X 0 - 1) (G i)))

@[simp] theorem triangularMap_X_zero (c : Fin m → R) (G : Fin m → Polynomial R) :
    triangularMap c G (X 0) = 1 + X 0 := by simp [triangularMap]

@[simp] theorem triangularMap_X_succ (c : Fin m → R) (G : Fin m → Polynomial R)
    (i : Fin m) :
    triangularMap c G (X i.succ) = C (c i) + X i.succ + Polynomial.aeval (X 0) (G i) := by
  simp [triangularMap]

@[simp] theorem inverseTriangularMap_X_zero (c : Fin m → R) (G : Fin m → Polynomial R) :
    inverseTriangularMap c G (X 0) = X 0 - 1 := by simp [inverseTriangularMap]

@[simp] theorem inverseTriangularMap_X_succ (c : Fin m → R) (G : Fin m → Polynomial R)
    (i : Fin m) :
    inverseTriangularMap c G (X i.succ) =
      X i.succ - C (c i) - Polynomial.aeval (X 0 - 1) (G i) := by
  simp [inverseTriangularMap]

theorem triangularMap_comp_inverse (c : Fin m → R) (G : Fin m → Polynomial R) :
    (triangularMap c G).comp (inverseTriangularMap c G) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [AlgHom.comp_apply, inverseTriangularMap_X_succ, map_sub,
      triangularMap_X_succ, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      ← Polynomial.aeval_algHom_apply, triangularMap_X_zero, map_one, AlgHom.id_apply]
    rw [show (1 + X (0 : Fin (m+1)) - 1 : MvPolynomial (Fin (m+1)) R) = X 0 by ring]
    ring

theorem inverseTriangularMap_comp (c : Fin m → R) (G : Fin m → Polynomial R) :
    (inverseTriangularMap c G).comp (triangularMap c G) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [AlgHom.comp_apply, triangularMap_X_succ, map_add,
      inverseTriangularMap_X_succ, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      ← Polynomial.aeval_algHom_apply, inverseTriangularMap_X_zero, AlgHom.id_apply]
    ring

def triangularEquiv (c : Fin m → R) (G : Fin m → Polynomial R) :
    MvPolynomial (Fin (m+1)) R ≃ₐ[R] MvPolynomial (Fin (m+1)) R :=
  AlgEquiv.ofAlgHom (triangularMap c G) (inverseTriangularMap c G)
    (triangularMap_comp_inverse c G) (inverseTriangularMap_comp c G)

theorem liftSeries_polynomial (p : Polynomial R) :
    FormalLogJet.liftSeries m (p : PowerSeries R) =
      Polynomial.aeval (MvPowerSeries.X (0 : Fin (m+1))) p := by
  have h : (FormalLogJet.liftSeries (R := R) m).comp Polynomial.coeToPowerSeries.ringHom =
      (Polynomial.aeval (MvPowerSeries.X (0 : Fin (m+1)))).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [MvPowerSeries.algebraMap_apply]
    · simp
  exact RingHom.congr_fun h p

theorem truncatedFormalJet_eq_polynomial (c : Fin m → ℂ) (T : Fin m → ℕ)
    (P : PiExponentApprox.FramePolynomial m) :
    FormalLogTruncation.truncatedFormalJet c T P =
      ((triangularMap c (fun i => PowerSeries.trunc (T i) (PowerSeries.log ℂ)) P) :
        MvPowerSeries (Fin (m+1)) ℂ) := by
  have h : FormalLogTruncation.truncatedFormalJet c T =
      (MvPolynomial.coeToMvPowerSeries.algHom ℂ).comp
        (triangularMap c (fun i => PowerSeries.trunc (T i) (PowerSeries.log ℂ))) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases with
    | zero =>
      simp [FormalLogTruncation.truncatedFormalJet]
    | succ i =>
      simp only [FormalLogTruncation.truncatedFormalJet, MvPolynomial.aeval_X,
        Fin.cases_succ, AlgHom.comp_apply, triangularMap_X_succ, map_add]
      rw [liftSeries_polynomial, ← Polynomial.aeval_algHom_apply]
      simp [MvPowerSeries.algebraMap_apply]
  simpa using AlgHom.congr_fun h P

theorem truncatedFormalJet_inverse (c : Fin m → ℂ) (T : Fin m → ℕ)
    (P : MvPolynomial (Fin (m+1)) ℂ) :
    FormalLogTruncation.truncatedFormalJet c T
      (inverseTriangularMap c (fun i => PowerSeries.trunc (T i) (PowerSeries.log ℂ)) P) =
      (P : MvPowerSeries (Fin (m+1)) ℂ) := by
  rw [truncatedFormalJet_eq_polynomial]
  have h := AlgHom.congr_fun
    (triangularMap_comp_inverse c (fun i => PowerSeries.trunc (T i) (PowerSeries.log ℂ))) P
  simpa using congrArg (fun Q : MvPolynomial (Fin (m+1)) ℂ =>
    (Q : MvPowerSeries (Fin (m+1)) ℂ)) h

theorem quotient_surjective_of_packet {A : Type*} [CommRing A] [Algebra R A]
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i) (H : ℚ)
    (f : A →ₐ[R] MvPowerSeries (Fin (m+1)) R)
    (hf : Function.Surjective (fun p => JetGeometry.rationalCoefficientPacket v H (f p))) :
    Function.Surjective ((Ideal.Quotient.mkₐ R (JetGeometry.rationalWeightedIdeal v hv H)).comp f) := by
  intro q
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨p, hp⟩ := hf (JetGeometry.rationalCoefficientPacket v H F)
  refine ⟨p, ?_⟩
  change Ideal.Quotient.mk _ (f p) = Ideal.Quotient.mk _ F
  apply Ideal.Quotient.eq.mpr
  exact (FormalLogTruncation.rationalCoefficientPacket_eq_iff v hv H _ _).mp hp

def algebraicJetMap (c : Fin m → ℂ) (T : Fin m → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i) (H : ℚ) :
    PiExponentApprox.FramePolynomial m →ₐ[ℂ]
      MvPowerSeries (Fin (m+1)) ℂ ⧸ JetGeometry.rationalWeightedIdeal (R := ℂ) v hv H :=
  (Ideal.Quotient.mkₐ ℂ (JetGeometry.rationalWeightedIdeal (R := ℂ) v hv H)).comp
    (FormalLogTruncation.truncatedFormalJet c T)

def algebraicJetIdeal (c : Fin m → ℂ) (T : Fin m → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i) (H : ℚ) :
    Ideal (PiExponentApprox.FramePolynomial m) :=
  RingHom.ker (algebraicJetMap c T v hv H)

@[simp] theorem mem_algebraicJetIdeal (c : Fin m → ℂ) (T : Fin m → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i) (H : ℚ)
    (P : PiExponentApprox.FramePolynomial m) :
    P ∈ algebraicJetIdeal c T v hv H ↔
      FormalLogTruncation.truncatedFormalJet c T P ∈ JetGeometry.rationalWeightedIdeal (R := ℂ) v hv H := by
  change Ideal.Quotient.mk _ _ = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem

theorem truncatedFormalJet_packet_surjective (c : Fin m → ℂ) (T : Fin m → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Function.Surjective (fun P : PiExponentApprox.FramePolynomial m =>
      JetGeometry.rationalCoefficientPacket v H (FormalLogTruncation.truncatedFormalJet c T P)) := by
  intro packet
  obtain ⟨P, hP⟩ := PolynomialJetPackets.polynomial_packet_surjective v hv H packet
  refine ⟨inverseTriangularMap c (fun i => PowerSeries.trunc (T i) (PowerSeries.log ℂ)) P, ?_⟩
  simpa only [truncatedFormalJet_inverse] using hP

theorem algebraicJetMap_surjective (c : Fin m → ℂ) (T : Fin m → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Function.Surjective (algebraicJetMap c T v (fun i => (hv i).le) H) :=
  quotient_surjective_of_packet v (fun i => (hv i).le) H _
    (truncatedFormalJet_packet_surjective c T v hv H)

def algebraicJetQuotientEquiv (c : Fin m → ℂ) (T : Fin m → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    (PiExponentApprox.FramePolynomial m ⧸ algebraicJetIdeal c T v (fun i => (hv i).le) H) ≃ₐ[ℂ]
      (MvPowerSeries (Fin (m+1)) ℂ ⧸ JetGeometry.rationalWeightedIdeal (R := ℂ) v (fun i => (hv i).le) H) :=
  Ideal.quotientKerAlgEquivOfSurjective (algebraicJetMap_surjective c T v hv H)

@[simp] theorem algebraicJetQuotientEquiv_mk (c : Fin m → ℂ) (T : Fin m → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ)
    (P : PiExponentApprox.FramePolynomial m) :
    algebraicJetQuotientEquiv c T v hv H (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (FormalLogTruncation.truncatedFormalJet c T P) :=
  Ideal.quotientKerAlgEquivOfSurjective_mk _ P

theorem independent_truncatedFormalJet_packets_surjective {J : Type*}
    (c : J → Fin m → ℂ) (T : Fin m → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Function.Surjective (fun P : J → PiExponentApprox.FramePolynomial m => fun j =>
      JetGeometry.rationalCoefficientPacket v H (FormalLogTruncation.truncatedFormalJet (c j) T (P j))) := by
  intro packets
  choose P hP using fun j => truncatedFormalJet_packet_surjective (c j) T v hv H (packets j)
  exact ⟨P, funext hP⟩

theorem formalJet_packet_surjective (c : Fin m → ℂ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Function.Surjective (fun P : PiExponentApprox.FramePolynomial m =>
      JetGeometry.rationalCoefficientPacket v H (FormalLogJet.formalJet c P)) := by
  let T : Fin m → ℕ := fun i => Nat.ceil (v i.succ / v 0)
  have hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0 := by
    intro i
    exact (div_le_iff₀ (hv 0)).mp (Nat.le_ceil _)
  have ht : Function.Surjective (fun P : PiExponentApprox.FramePolynomial m =>
      fun _ : Unit => JetGeometry.rationalCoefficientPacket v H
        (FormalLogTruncation.truncatedFormalJet c T P)) := by
    intro packets
    obtain ⟨P, hP⟩ := truncatedFormalJet_packet_surjective c T v hv H (packets ())
    refine ⟨P, ?_⟩
    funext j
    cases j
    exact hP
  have hs := (FormalLogTruncation.formalLog_packets_surjective_iff_truncated
    v (fun i => (hv i).le) H T hT (fun _ : Unit => c) (fun P => P)).mpr ht
  intro packet
  obtain ⟨P, hP⟩ := hs (fun _ => packet)
  exact ⟨P, congrFun hP ()⟩

end PiExponent.AlgebraicJetPackets

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.WeightedFrameDegree
section
namespace OAI

noncomputable section
namespace PiExponent.WeightedFrameDegree
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Frames
open PiExponent.WeightedSliceDegree
variable {K ι : Type} [Field K]

theorem supportBound_unit_mul (ρ : ι → ℝ) (B : ℝ)
    (u p : MvPolynomial ι K) (hu : IsUnit u) (hp : SupportBound ρ B p) :
    SupportBound ρ B (u * p) := by
  obtain ⟨c, _, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  simpa only [zero_add] using (supportBound_C ρ c).mul hp

theorem coefficient_supportBound (ρ : ι → ℝ) (B : ℝ)
    {M : (Spec (CommRingCat.of (MvPolynomial ι K))).Modules}
    (E F : M ≅ O (Spec (CommRingCat.of (MvPolynomial ι K))))
    (s : O (Spec (CommRingCat.of (MvPolynomial ι K))) ⟶ M)
    (h : SupportBound ρ B
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom (coefficient E s))) :
    SupportBound ρ B
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom (coefficient F s)) := by
  rw [coefficient_change E F, map_mul]
  apply supportBound_unit_mul ρ B _ _ ?_ h
  exact (frameChange E F).isUnit.map
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom.hom

end PiExponent.WeightedFrameDegree
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.SurjectiveGradedMap
section
namespace OAI

noncomputable section

namespace PiExponent

open DirectSum HomogeneousLocalization
open scoped HomogeneousIdeal

variable {A B S T : Type*} [CommRing A] [CommRing B]
  [SetLike S A] [AddSubgroupClass S A] [SetLike T B] [AddSubgroupClass T B]
  {𝒜 : ℕ → S} {ℬ : ℕ → T} [GradedRing 𝒜] [GradedRing ℬ]

theorem gradedMap_homogeneous_lift (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    {n : ℕ} {y : B} (hy : y ∈ ℬ n) : ∃ x, x ∈ 𝒜 n ∧ f x = y := by
  obtain ⟨x, hx⟩ := hf y
  refine ⟨decompose 𝒜 x n, (decompose 𝒜 x n).2, ?_⟩
  rw [f.map_directSumDecompose, hx]
  exact decompose_of_mem_same ℬ hy

theorem gradedMap_irrelevant_le_map (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    ℬ₊ ≤ 𝒜₊.map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn y hy
  obtain ⟨x, hx, rfl⟩ := gradedMap_homogeneous_lift f hf hy
  exact Ideal.mem_map_of_mem f (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn hx)

theorem homogeneousAway_map_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) : Function.Surjective (Away.map f s) := by
  intro x
  obtain ⟨n, y, hy, rfl⟩ := Away.mk_surjective _ (f.map_mem hs) x
  obtain ⟨p, hp, rfl⟩ := gradedMap_homogeneous_lift f hf hy
  exact ⟨Away.mk _ hs n p hp, Away.map_mk f s hs n p hp⟩

end PiExponent

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveRepresentedCoefficient
section
namespace OAI

namespace PiExponentSeshadri.ProjectiveChartSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry ModuleFlasque RestrictionCohomology
open PiExponentSeshadri.FlasqueCohomology FreeOpenUnit Frames


variable {X : Scheme} (U : X.Opens) (M : X.Modules)

theorem freeOpenEquiv_freeTop_comp (b : structureSheaf X ⟶ M) :
    freeOpenEquiv X.ringCatSheaf M ⊤ ((freeTopIso X.ringCatSheaf).hom ≫ b) =
      globalHomEquiv X.ringCatSheaf M b := by
  erw [freeOpenEquiv_comp]
  change b.val.app (op ⊤)
    (freeOpenEquiv X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) ⊤
      ((freeOpenEquiv X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) ⊤).symm
        (globalHomEquiv X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) (𝟙 _)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem framedHomCoefficientsEquiv_globalSection
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) (b : structureSheaf X ⟶ M) :
    framedHomCoefficientsEquiv U M e
      (freeOpenMap X.ringCatSheaf (homOfLE (show U ≤ ⊤ from le_top)) ≫
        (freeTopIso X.ringCatSheaf).hom ≫ b) =
      U.topIso.hom (coefficient e (restrictSection U.ι b)) := by
  change U.topIso.hom (e.hom.app ⊤ ((restrictionSectionsIso U M).inv
    (freeOpenEquiv X.ringCatSheaf M U
      (freeOpenMap X.ringCatSheaf (homOfLE (show U ≤ ⊤ from le_top)) ≫
        (freeTopIso X.ringCatSheaf).hom ≫ b)))) = _
  erw [freeOpenEquiv_naturality X.ringCatSheaf M
    (homOfLE (show U ≤ ⊤ from le_top)) ((freeTopIso X.ringCatSheaf).hom ≫ b),
    freeOpenEquiv_freeTop_comp]
  apply congrArg U.topIso.hom
  change e.hom.app ⊤
      (M.presheaf.map (eqToHom U.ι_image_top).op
        (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (b.app ⊤ (1 : Γ(X, ⊤))))) =
    e.hom.app ⊤ (b.app (U.ι ''ᵁ ⊤) ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme, ⊤))))
  apply congrArg (e.hom.app ⊤)
  rw [show (U.ι.appIso ⊤).inv (1 : Γ(U.toScheme, ⊤)) =
    (1 : Γ(X, U.ι ''ᵁ ⊤)) from map_one _]
  change (M.presheaf.map _ ≫ M.presheaf.map _) (b.app ⊤ (1 : Γ(X, ⊤))) = _
  rw [← Functor.map_comp]
  rw [show (homOfLE (show U ≤ ⊤ from le_top)).op ≫ (eqToHom U.ι_image_top).op =
    (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op from Subsingleton.elim _ _]
  have hb := CategoryTheory.congr_fun (b.mapPresheaf.naturality
    (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op) (1 : Γ(X, ⊤))
  change b.app (U.ι ''ᵁ ⊤)
      (X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op 1) =
    M.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op (b.app ⊤ (1 : Γ(X, ⊤))) at hb
  simpa only [map_one] using hb.symm

end
end PiExponentSeshadri.ProjectiveChartSections

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.WeightedGeometryScale
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.WeightedGeometryScale

theorem exists_power_scale {n : ℕ} (w : Fin n → ℚ) (hw : ∀ i, 0 < w i) :
    ∃ R : ℕ, 0 < R ∧ ∃ e : Fin n → ℕ,
      (∀ i, 0 < e i) ∧ ∀ i, w i * (e i : ℚ) = R := by
  obtain ⟨R,hR,e,he,heq⟩ := positive_rational_weights_common_denominator
    (fun i => (w i)⁻¹) (fun i => inv_pos.mpr (hw i))
  refine ⟨R,hR,e,he,fun i => ?_⟩
  have hi : (w i)⁻¹ = (e i : ℚ) / (R : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_inv, Rat.cast_div, Rat.cast_natCast] using heq i
  have hR' : (R : ℚ) ≠ 0 := by exact_mod_cast hR.ne'
  have hwi : w i ≠ 0 := (hw i).ne'
  have hi' := (eq_div_iff hR').mp hi
  rw [← hi']
  field_simp

theorem exists_common_scale {n : ℕ} (w v : Fin n → ℚ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) :
    ∃ R : ℕ, 0 < R ∧ ∃ e t : Fin n → ℕ,
      (∀ i, 0 < e i) ∧ (∀ i, 0 < t i) ∧
      (∀ i, w i * (e i : ℚ) = R) ∧
      (∀ i, v i * (t i : ℚ) = R) := by
  obtain ⟨A,hA,e,he,heq⟩ := exists_power_scale w hw
  obtain ⟨B,hB,t,ht,htq⟩ := exists_power_scale v hv
  refine ⟨A*B,Nat.mul_pos hA hB,fun i => e i * B,fun i => t i * A,
    fun i => Nat.mul_pos (he i) hB,fun i => Nat.mul_pos (ht i) hA,?_,?_⟩
  · intro i
    push_cast
    rw [← mul_assoc, heq]
  · intro i
    push_cast
    rw [← mul_assoc, htq, mul_comm]

def monomials {n : ℕ} (w : Fin n → ℚ) (R : ℚ) : Finset (Fin n →₀ ℕ) :=
  (realWeightedSimplex (fun i => (w i : ℝ)) (R : ℝ)).image Finsupp.equivFunOnFinite.symm

@[simp] theorem mem_monomials {n : ℕ} (w : Fin n → ℚ) (hw : ∀ i, 0 < w i)
    (R : ℚ) (a : Fin n →₀ ℕ) :
    a ∈ monomials w R ↔ (∑ i, w i * (a i : ℚ)) ≤ R := by
  classical
  rw [monomials, Finset.mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    have h := (mem_realWeightedSimplex (fun i => by exact_mod_cast hw i)).mp hb
    exact_mod_cast h
  · intro ha
    refine ⟨fun i => a i,?_,Finsupp.equivFunOnFinite_symm_coe a⟩
    apply (mem_realWeightedSimplex (fun i => by exact_mod_cast hw i)).mpr
    exact_mod_cast ha

theorem zero_mem_monomials {n : ℕ} (w : Fin n → ℚ) (hw : ∀ i, 0 < w i)
    (R : ℚ) (hR : 0 ≤ R) : (0 : Fin n →₀ ℕ) ∈ monomials w R := by
  rw [mem_monomials w hw]
  simpa using hR

theorem pure_mem_monomials {n : ℕ} (w : Fin n → ℚ) (hw : ∀ i, 0 < w i)
    (R : ℚ) (e : Fin n → ℕ) (he : ∀ i, w i * (e i : ℚ) = R) (i : Fin n) :
    Finsupp.single i (e i) ∈ monomials w R := by
  classical
  rw [mem_monomials w hw]
  simpa [Finsupp.single_apply] using (he i).le

theorem coordinate_mem_monomials {n : ℕ} (w : Fin n → ℚ) (hw : ∀ i, 0 < w i)
    (R : ℚ) (e : Fin n → ℕ) (hepos : ∀ i, 0 < e i)
    (he : ∀ i, w i * (e i : ℚ) = R) (i : Fin n) :
    Finsupp.single i 1 ∈ monomials w R := by
  classical
  rw [mem_monomials w hw]
  have hi : (1 : ℚ) ≤ e i := by exact_mod_cast hepos i
  have h := mul_le_mul_of_nonneg_left hi (hw i).le
  simpa [Finsupp.single_apply, he] using h

theorem exists_log_cutoff {m : ℕ} (v : Fin (m+1) → ℚ) (hv0 : 0 < v 0) :
    ∃ T : Fin m → ℕ, ∀ i, v i.succ < (T i : ℚ) * v 0 := by
  have h (i : Fin m) : ∃ T : ℕ, v i.succ < (T : ℚ) * v 0 := by
    obtain ⟨T,hT⟩ := exists_nat_gt (v i.succ / v 0)
    exact ⟨T,(div_lt_iff₀ hv0).mp hT⟩
  exact Classical.axiom_of_choice h

structure Scale {n : ℕ} (w v : Fin n → ℚ) where
  radius : ℕ
  radius_pos : 0 < radius
  degreePowers : Fin n → ℕ
  jetPowers : Fin n → ℕ
  degreePowers_pos : ∀ i, 0 < degreePowers i
  jetPowers_pos : ∀ i, 0 < jetPowers i
  degreePowers_eq : ∀ i, w i * (degreePowers i : ℚ) = radius
  jetPowers_eq : ∀ i, v i * (jetPowers i : ℚ) = radius

def chooseScale {n : ℕ} (w v : Fin n → ℚ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) : Scale w v := by
  apply Classical.choice
  obtain ⟨R,hR,e,t,he,ht,heq,htq⟩ := exists_common_scale w v hw hv
  exact ⟨⟨R,hR,e,t,he,ht,heq,htq⟩⟩

namespace Scale
variable {n : ℕ} {w v : Fin n → ℚ} (s : Scale w v)

abbrev Index := ↥(monomials w s.radius)

def exponents (i : s.Index) : Fin n →₀ ℕ := i.val

def constantIndex (hw : ∀ i, 0 < w i) : s.Index :=
  ⟨0,zero_mem_monomials w hw s.radius (by exact_mod_cast s.radius_pos.le)⟩

def coordinateIndex (hw : ∀ i, 0 < w i) (i : Fin n) : s.Index :=
  ⟨Finsupp.single i 1,coordinate_mem_monomials w hw s.radius s.degreePowers
    s.degreePowers_pos s.degreePowers_eq i⟩

def pureIndex (hw : ∀ i, 0 < w i) (i : Fin n) : s.Index :=
  ⟨Finsupp.single i (s.degreePowers i),pure_mem_monomials w hw s.radius
    s.degreePowers s.degreePowers_eq i⟩

@[simp] theorem exponents_constant (hw : ∀ i, 0 < w i) :
    s.exponents (s.constantIndex hw) = 0 := rfl

@[simp] theorem exponents_coordinate (hw : ∀ i, 0 < w i) (i : Fin n) :
    s.exponents (s.coordinateIndex hw i) = Finsupp.single i 1 := rfl

@[simp] theorem exponents_pure (hw : ∀ i, 0 < w i) (i : Fin n) :
    s.exponents (s.pureIndex hw i) = Finsupp.single i (s.degreePowers i) := rfl

theorem budget (hw : ∀ i, 0 < w i) (i : s.Index) :
    (∑ j, w j * (s.exponents i j : ℚ)) ≤ s.radius :=
  (mem_monomials w hw s.radius i.val).mp i.property

end Scale

end PiExponent.WeightedGeometryScale

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationModel
section
namespace OAI

noncomputable section

namespace PiExponent.CurveNormalizationModel

open scoped Polynomial
open AlgebraicGeometry CategoryTheory
open PiExponent.CurveZeroPole

def integralClosureTowerHom
    {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E] :
    integralClosure R E →+* integralClosure S E where
  toFun x := ⟨x.1, x.2.tower_top⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem integralClosureTower_isLocalizationAway
    {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    (r : R) [IsLocalization.Away r S]
    [IsLocalization.Away (algebraMap R E r) E] :
    letI : Algebra (integralClosure R E) (integralClosure S E) :=
      integralClosureTowerHom.toAlgebra
    IsLocalization.Away (algebraMap R (integralClosure R E) r) (integralClosure S E) := by
  let : Algebra (integralClosure R E) (integralClosure S E) :=
    integralClosureTowerHom.toAlgebra
  have : IsScalarTower (integralClosure R E) (integralClosure S E) E :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R (integralClosure R E) (integralClosure S E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsLocalization.Away.integralClosure (S := E) (Rf := S) (Sf := E) r

theorem integralClosureTower_SpecMap_isOpenImmersion
    {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    (r : R) [IsLocalization.Away r S]
    [IsLocalization.Away (algebraMap R E r) E] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (integralClosureTowerHom (R := R) (S := S) (E := E)))) := by
  let : Algebra (integralClosure R E) (integralClosure S E) :=
    integralClosureTowerHom.toAlgebra
  have : IsLocalization.Away (algebraMap R (integralClosure R E) r) (integralClosure S E) :=
    integralClosureTower_isLocalizationAway r
  exact IsOpenImmersion.of_isLocalization (algebraMap R (integralClosure R E) r)

def parameterLaurentMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : LaurentPolynomial F →+* E :=
  LaurentPolynomial.eval₂ (algebraMap F E) (Units.mk0 f hf.ne_zero)

abbrev parameterLaurentAlgebra {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Algebra (LaurentPolynomial F) E :=
  (parameterLaurentMap f hf).toAlgebra

@[simp]
theorem parameterLaurentMap_T {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    parameterLaurentMap f hf (LaurentPolynomial.T 1) = f := by
  simp [parameterLaurentMap, LaurentPolynomial.eval₂_T]

@[simp]
theorem parameterLaurentMap_T_inv {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    parameterLaurentMap f hf (LaurentPolynomial.T (-1)) = f⁻¹ := by
  simp [parameterLaurentMap, LaurentPolynomial.eval₂_T]

theorem parameterLaurent_scalarTower {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    letI := parameterPolynomialAlgebra f hf
    letI := parameterLaurentAlgebra f hf
    IsScalarTower F[X] (LaurentPolynomial F) E := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  apply IsScalarTower.of_algebraMap_eq
  intro p
  rw [parameterPolynomialAlgebra_map]
  change Polynomial.aeval f p = parameterLaurentMap f hf (Polynomial.toLaurent p)
  rw [parameterLaurentMap, LaurentPolynomial.eval₂_toLaurent]
  rfl

abbrev parameterLaurentChart {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Type _ :=
  let := parameterLaurentAlgebra f hf
  integralClosure (LaurentPolynomial F) E

def parameterChartOverlapHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    parameterChart f hf →+* parameterLaurentChart f hf := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  let := parameterLaurent_scalarTower f hf
  exact integralClosureTowerHom

theorem parameterChartOverlap_isOpenImmersion
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (parameterChartOverlapHom f hf))) := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  let := parameterLaurent_scalarTower f hf
  have hunit : IsLocalization.Away f E := IsLocalization.of_le_isUnit (by
    rintro x ⟨n, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hf.ne_zero).pow n)
  have hX : algebraMap F[X] E Polynomial.X = f := by
    rw [parameterPolynomialAlgebra_map]
    simp
  have : IsLocalization.Away (algebraMap F[X] E Polynomial.X) E := by
    simpa only [hX] using hunit
  exact integralClosureTower_SpecMap_isOpenImmersion (S := LaurentPolynomial F) (E := E)
    (Polynomial.X : F[X])

theorem parameterLaurentMap_invert
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    (parameterLaurentMap f hf).comp (LaurentPolynomial.invert (R := F)).toRingHom =
      parameterLaurentMap f⁻¹ (transcendental_inverse f hf) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : F[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      parameterLaurentMap, LaurentPolynomial.eval₂_C]
  · simp [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent]

theorem isIntegralElem_comp_equiv
    {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    (g : S →+* E) (e : R ≃+* S) (x : E) :
    (g.comp e.toRingHom).IsIntegralElem x ↔ g.IsIntegralElem x := by
  constructor
  · exact RingHom.isIntegralElem.of_comp e.toRingHom g
  · intro hx
    apply RingHom.isIntegralElem.of_comp e.symm.toRingHom (g.comp e.toRingHom)
    have heq : (g.comp e.toRingHom).comp e.symm.toRingHom = g := by ext; simp
    rwa [heq]

def reciprocalLaurentChartEquiv
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    parameterLaurentChart f hf ≃+*
      parameterLaurentChart f⁻¹ (transcendental_inverse f hf) where
  toFun x := ⟨x.1, by
    have hx := (isIntegralElem_comp_equiv (parameterLaurentMap f hf)
      (LaurentPolynomial.invert (R := F)).toRingEquiv x.1).mpr x.2
    rw [parameterLaurentMap_invert] at hx
    exact hx⟩
  invFun x := ⟨x.1, by
    apply (isIntegralElem_comp_equiv (parameterLaurentMap f hf)
      (LaurentPolynomial.invert (R := F)).toRingEquiv x.1).mp
    rw [parameterLaurentMap_invert]
    exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)

def zeroOverlap : Spec (.of (parameterLaurentChart f hf)) ⟶ Spec (.of (parameterChart f hf)) :=
  Spec.map (CommRingCat.ofHom (parameterChartOverlapHom f hf))

instance zeroOverlap_isOpenImmersion : IsOpenImmersion (zeroOverlap f hf) :=
  parameterChartOverlap_isOpenImmersion f hf

def infinityOverlap : Spec (.of (parameterLaurentChart f hf)) ⟶
    Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf))) :=
  Spec.map (CommRingCat.ofHom ((reciprocalLaurentChartEquiv f hf).symm.toRingHom.comp
    (parameterChartOverlapHom f⁻¹ (transcendental_inverse f hf))))

instance infinityOverlap_isOpenImmersion : IsOpenImmersion (infinityOverlap f hf) := by
  let e := (reciprocalLaurentChartEquiv f hf).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  have : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (parameterChartOverlapHom f⁻¹ (transcendental_inverse f hf)))) :=
    parameterChartOverlap_isOpenImmersion f⁻¹ (transcendental_inverse f hf)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (e.toRingHom.comp (parameterChartOverlapHom f⁻¹ (transcendental_inverse f hf)))))
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  infer_instance

def parameterCurve : Scheme :=
  Limits.pushout (zeroOverlap f hf) (infinityOverlap f hf)

def zeroChartInclusion : Spec (.of (parameterChart f hf)) ⟶ parameterCurve f hf :=
  Limits.pushout.inl (zeroOverlap f hf) (infinityOverlap f hf)

def infinityChartInclusion : Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf))) ⟶
    parameterCurve f hf :=
  Limits.pushout.inr (zeroOverlap f hf) (infinityOverlap f hf)

instance zeroChartInclusion_isOpenImmersion : IsOpenImmersion (zeroChartInclusion f hf) :=
  inferInstanceAs (IsOpenImmersion (Limits.colimit.ι
    (Limits.span (zeroOverlap f hf) (infinityOverlap f hf)) Limits.WalkingSpan.left))

instance infinityChartInclusion_isOpenImmersion : IsOpenImmersion (infinityChartInclusion f hf) :=
  inferInstanceAs (IsOpenImmersion (Limits.colimit.ι
    (Limits.span (zeroOverlap f hf) (infinityOverlap f hf)) Limits.WalkingSpan.right))

theorem parameterCurve_overlap_compatibility :
    zeroOverlap f hf ≫ zeroChartInclusion f hf =
      infinityOverlap f hf ≫ infinityChartInclusion f hf :=
  Limits.pushout.condition

theorem parameterCurve_twoChartCover (x : parameterCurve f hf) :
    (∃ y, zeroChartInclusion f hf y = x) ∨
      ∃ y, infinityChartInclusion f hf y = x := by
  obtain ⟨j, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (Limits.span (zeroOverlap f hf) (infinityOverlap f hf)) x
  cases j with
  | none =>
    left
    refine ⟨zeroOverlap f hf y, ?_⟩
    have hh := congrArg (fun g => g y)
      (Limits.colimit.w (Limits.span (zeroOverlap f hf) (infinityOverlap f hf))
        Limits.WalkingSpan.Hom.fst)
    exact hh.trans hy
  | some j =>
    cases j with
    | left => exact Or.inl ⟨y, hy⟩
    | right => exact Or.inr ⟨y, hy⟩

def zeroChartStalkIso (x : PrimeSpectrum (parameterChart f hf)) :
    (parameterCurve f hf).presheaf.stalk (zeroChartInclusion f hf x) ≅
      CommRingCat.of (Localization.AtPrime x.asIdeal) := by
  have : IsIso ((zeroChartInclusion f hf).stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (zeroChartInclusion_isOpenImmersion f hf)).2 x
  exact asIso ((zeroChartInclusion f hf).stalkMap x) ≪≫
    Spec.stalkIso (.of (parameterChart f hf)) x

def infinityChartStalkIso
    (x : PrimeSpectrum (parameterChart f⁻¹ (transcendental_inverse f hf))) :
    (parameterCurve f hf).presheaf.stalk (infinityChartInclusion f hf x) ≅
      CommRingCat.of (Localization.AtPrime x.asIdeal) := by
  have : IsIso ((infinityChartInclusion f hf).stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (infinityChartInclusion_isOpenImmersion f hf)).2 x
  exact asIso ((infinityChartInclusion f hf).stalkMap x) ≪≫
    Spec.stalkIso (.of (parameterChart f⁻¹ (transcendental_inverse f hf))) x

instance parameterCurve_compactSpace : CompactSpace (parameterCurve f hf) := by
  rw [← isCompact_univ_iff]
  have hcover : Set.range (zeroChartInclusion f hf) ∪
      Set.range (infinityChartInclusion f hf) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    exact parameterCurve_twoChartCover f hf x
  rw [← hcover]
  exact (isCompact_range (zeroChartInclusion f hf).continuous).union
    (isCompact_range (infinityChartInclusion f hf).continuous)

theorem parameterCurve_genericPoint :
    IsGenericPoint
      (zeroChartInclusion f hf (zeroOverlap f hf
        (genericPoint (Spec (.of (parameterLaurentChart f hf)))))) Set.univ := by
  apply isGenericPoint_iff_specializes.mpr
  intro x
  constructor
  · intro _; trivial
  · intro _
    rcases parameterCurve_twoChartCover f hf x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [genericPoint_eq_of_isOpenImmersion (zeroOverlap f hf)]
      exact (genericPoint_specializes y).map (zeroChartInclusion f hf).continuous
    · have he := congrArg
        (fun g => g (genericPoint (Spec (.of (parameterLaurentChart f hf)))))
        (parameterCurve_overlap_compatibility f hf)
      change zeroChartInclusion f hf (zeroOverlap f hf _) =
        infinityChartInclusion f hf (infinityOverlap f hf _) at he
      rw [he, genericPoint_eq_of_isOpenImmersion (infinityOverlap f hf)]
      exact (genericPoint_specializes y).map (infinityChartInclusion f hf).continuous

instance parameterCurve_irreducibleSpace : IrreducibleSpace (parameterCurve f hf) :=
  (irreducibleSpace_def _).mpr (parameterCurve_genericPoint f hf).isIrreducible

instance parameterCurve_isReduced : IsReduced (parameterCurve f hf) := by
  have (x : parameterCurve f hf) : _root_.IsReduced ((parameterCurve f hf).presheaf.stalk x) := by
    rcases parameterCurve_twoChartCover f hf x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact isReduced_of_injective (zeroChartStalkIso f hf y).hom.hom
        (zeroChartStalkIso f hf y).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective (infinityChartStalkIso f hf y).hom.hom
        (infinityChartStalkIso f hf y).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

instance parameterCurve_isIntegral : IsIntegral (parameterCurve f hf) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

def parameterCurveFunctionFieldIso :
    (parameterCurve f hf).functionField ≅ (Spec (.of (parameterChart f hf))).functionField := by
  let x := genericPoint (Spec (.of (parameterChart f hf)))
  have : IsIso ((zeroChartInclusion f hf).stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (zeroChartInclusion_isOpenImmersion f hf)).2 x
  have hx : zeroChartInclusion f hf x = genericPoint (parameterCurve f hf) :=
    genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)
  exact eqToIso (congrArg (fun y => (parameterCurve f hf).presheaf.stalk y) hx.symm) ≪≫
    asIso ((zeroChartInclusion f hf).stalkMap x)

def parameterCurveFunctionFieldEquiv
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    (parameterCurve f hf).functionField ≃+* E := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  letI : Algebra (parameterChart f hf) (Spec (.of (parameterChart f hf))).functionField :=
    AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of (parameterChart f hf))
  letI : IsFractionRing (parameterChart f hf) (Spec (.of (parameterChart f hf))).functionField :=
    functionField_isFractionRing_of_affine (.of (parameterChart f hf))
  exact (parameterCurveFunctionFieldIso f hf).commRingCatIsoToRingEquiv.trans
    (IsLocalization.algEquiv (nonZeroDivisors (parameterChart f hf))
      (Spec (.of (parameterChart f hf))).functionField E).toRingEquiv

end PiExponent.CurveNormalizationModel

end

end OAI
end
