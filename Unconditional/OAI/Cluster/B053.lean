-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B039
import OAI.Cluster.B040
import OAI.Cluster.B052
import OAI.Cluster.B033
import OAI.Cluster.B050
import OAI.Cluster.B051
import OAI.Cluster.B036
import OAI.Cluster.B020
import OAI.Cluster.B014
import OAI.Cluster.B032
import OAI.Cluster.B041
import OAI.Cluster.B034
import OAI.Cluster.B015

-- Begin OAI.NumberTheory.PiExponent.Polynomials.GradedSerreStep
section
namespace OAI

namespace PiExponent.GradedSerreStep
noncomputable section
open PiExponent.GradedCech PiExponent.GradedPolynomialLaurent
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {J R M σM : Type*} [Fintype J] [DecidableEq J] [CommRing R]
  [IsNoetherianRing R] [AddCommGroup M] [Module (MvPolynomial J R) M]
  [Module.Finite (MvPolynomial J R) M] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓜 : ℤ → σM) [DirectSum.Decomposition 𝓜]
  [SetLike.GradedSMul (grading (J := J) (R := R)) 𝓜]

def HasPrimitive (d : ℤ) (q : ℕ) : Prop :=
  ∀ c : Cochain (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d (q + 1),
    differential (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d c = 0 →
    ∃ b : Cochain (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d q,
      differential (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d b = c

def HasRecovery (d : ℤ) : Prop :=
  ∀ c : Cochain (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d 0,
    differential (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d c = 0 →
    ∃ m : 𝓜 d, augmentation (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d m = c

omit [IsNoetherianRing R] in
theorem exists_syzygy_eventual_step :
    ∃ (rank : ℕ) (w : Fin rank → ℤ) (g : (Fin rank → MvPolynomial J R) →ₗ[MvPolynomial J R] M),
      ∃ (hg : ∀ d z, g (DirectSum.decompose (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) z d :
          Fin rank → MvPolynomial J R) = (DirectSum.decompose 𝓜 (g z) d : M)),
        Function.Surjective g ∧
        let hK := GradedSerre.kernel_homogeneous (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) 𝓜 g hg
        let 𝓚 := HomogeneousSubmoduleGrading.piece (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) g.ker hK
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          (HasPrimitive (J := J) (R := R) 𝓚 n 0 → HasRecovery (J := J) (R := R) 𝓜 n) ∧
          ∀ q : ℕ, HasPrimitive (J := J) (R := R) 𝓚 n (q + 1) → HasPrimitive (J := J) (R := R) 𝓜 n q := by
  obtain ⟨rank, w, g, hrange, hg⟩ := GradedSerre.exists_graded_free_map
    (grading (J := J) (R := R)) 𝓜 (⊤ : Submodule (MvPolynomial J R) M)
    (fun _ _ _ => trivial) Module.Finite.fg_top
  have hsurj : Function.Surjective g := LinearMap.range_eq_top.mp hrange
  refine ⟨rank, w, g, hg, hsurj, ?_⟩
  let 𝓕 := ShiftedFreeGrading.piece (grading (J := J) (R := R)) w
  let hK := GradedSerre.kernel_homogeneous 𝓕 𝓜 g hg
  let 𝓚 := HomogeneousSubmoduleGrading.piece 𝓕 g.ker hK
  change ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (HasPrimitive (J := J) (R := R) 𝓚 n 0 → HasRecovery (J := J) (R := R) 𝓜 n) ∧
    ∀ q : ℕ, HasPrimitive (J := J) (R := R) 𝓚 n (q + 1) → HasPrimitive (J := J) (R := R) 𝓜 n q
  refine ⟨∑ b, (w b).toNat, ?_⟩
  intro n hn
  have hdeg (b : Fin rank) : 0 ≤ (n : ℤ) - w b := by
    have hb : (w b).toNat ≤ ∑ b, (w b).toNat :=
      Finset.single_le_sum (fun b _ => Nat.zero_le ((w b).toNat)) (Finset.mem_univ b)
    have hb' : ((w b).toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast hb.trans hn
    omega
  have hf : ∀ d z, g.ker.subtype (DirectSum.decompose 𝓚 z d : g.ker) =
      (DirectSum.decompose 𝓕 (g.ker.subtype z) d : Fin rank → MvPolynomial J R) :=
    HomogeneousSubmoduleGrading.subtype_degree_compatible 𝓕 g.ker hK
  constructor
  · intro hk
    exact GradedCechExactness.augmentation_recovery_of_shortExact
      (grading (J := J) (R := R)) 𝓚 𝓕 𝓜 MvPolynomial.X variable_mem
      g.ker.subtype g hf hg Subtype.val_injective (LinearMap.exact_subtype_ker_map g) hsurj n
      (GradedFreeCech.free_augmentation_recovery w n hdeg) hk
  · intro q hk
    exact GradedCechExactness.primitives_of_shortExact
      (grading (J := J) (R := R)) 𝓚 𝓕 𝓜 MvPolynomial.X variable_mem
      g.ker.subtype g hf hg Subtype.val_injective (LinearMap.exact_subtype_ker_map g) hsurj n q
      (GradedFreeCech.free_cech_exact w n hdeg q) hk

end
end PiExponent.GradedSerreStep

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.GradedSerreVanishing
section
namespace OAI

namespace PiExponent.GradedSerreVanishing
noncomputable section
open PiExponent.GradedCech PiExponent.GradedPolynomialLaurent PiExponent.GradedSerreStep
attribute [local instance] MvPolynomial.weightedGradedAlgebra
universe u
variable {J R : Type u} [Fintype J] [DecidableEq J] [CommRing R] [IsNoetherianRing R]

theorem eventually_hasPrimitive_aux (depth : ℕ) :
    ∀ {M σM : Type u} [AddCommGroup M] [Module (MvPolynomial J R) M]
      [Module.Finite (MvPolynomial J R) M] [SetLike σM M] [AddSubgroupClass σM M]
      (𝓜 : ℤ → σM) [DirectSum.Decomposition 𝓜]
      [SetLike.GradedSMul (grading (J := J) (R := R)) 𝓜]
      (q : ℕ), Fintype.card J ≤ q + 1 + depth →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HasPrimitive (J := J) (R := R) 𝓜 n q := by
  induction depth with
  | zero =>
      intro M σM _ _ _ _ _ 𝓜 _ _ q hq
      refine ⟨0, ?_⟩
      intro n _ c hc
      exact GradedCechBound.primitives (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem
        n (by omega) c hc
  | succ depth ih =>
      intro M σM _ _ _ _ _ 𝓜 _ _ q hq
      obtain ⟨rank, w, g, hg, hsurj, N, hstep⟩ := exists_syzygy_eventual_step (J := J) (R := R) 𝓜
      let 𝓕 := ShiftedFreeGrading.piece (grading (J := J) (R := R)) w
      let hK := GradedSerre.kernel_homogeneous 𝓕 𝓜 g hg
      let 𝓚 := HomogeneousSubmoduleGrading.piece 𝓕 g.ker hK
      obtain ⟨N₁, h₁⟩ := ih 𝓚 (q + 1) (by omega)
      refine ⟨max N N₁, ?_⟩
      intro n hn
      exact (hstep n ((le_max_left _ _).trans hn)).2 q
        (h₁ n ((le_max_right _ _).trans hn))

variable {M σM : Type u} [AddCommGroup M] [Module (MvPolynomial J R) M]
  [Module.Finite (MvPolynomial J R) M] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓜 : ℤ → σM) [DirectSum.Decomposition 𝓜]
  [SetLike.GradedSMul (grading (J := J) (R := R)) 𝓜]

theorem eventually_hasPrimitive (q : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HasPrimitive (J := J) (R := R) 𝓜 n q :=
  eventually_hasPrimitive_aux (Fintype.card J) 𝓜 q (by omega)

theorem eventually_all_positive :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, HasPrimitive (J := J) (R := R) 𝓜 n q := by
  classical
  have hq (q : Fin (Fintype.card J)) := eventually_hasPrimitive (J := J) (R := R) 𝓜 q.val
  choose N hN using hq
  refine ⟨∑ q, N q, ?_⟩
  intro n hn q c hc
  by_cases hbound : Fintype.card J ≤ q + 1
  · exact GradedCechBound.primitives (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem
      n hbound c hc
  · have hq' : q < Fintype.card J := by omega
    have hNq : N ⟨q, hq'⟩ ≤ ∑ q, N q :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) (Finset.mem_univ (⟨q, hq'⟩ : Fin (Fintype.card J)))
    exact hN ⟨q, hq'⟩ n (hNq.trans hn) c hc

theorem eventually_augmentation_recovery :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HasRecovery (J := J) (R := R) 𝓜 n := by
  obtain ⟨rank, w, g, hg, hsurj, N, hstep⟩ := exists_syzygy_eventual_step (J := J) (R := R) 𝓜
  let 𝓕 := ShiftedFreeGrading.piece (grading (J := J) (R := R)) w
  let hK := GradedSerre.kernel_homogeneous 𝓕 𝓜 g hg
  let 𝓚 := HomogeneousSubmoduleGrading.piece 𝓕 g.ker hK
  obtain ⟨N₁, h₁⟩ := eventually_hasPrimitive (J := J) (R := R) 𝓚 0
  refine ⟨max N N₁, ?_⟩
  intro n hn
  exact (hstep n ((le_max_left _ _).trans hn)).1 (h₁ n ((le_max_right _ _).trans hn))

end
end PiExponent.GradedSerreVanishing

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ReesCechRecovery
section
namespace OAI

namespace PiExponent.ReesCechRecovery
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
attribute [local instance] MvPolynomial.weightedGradedAlgebra
universe u
variable {R J : Type u} [CommRing R] [IsNoetherianRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)

theorem eventually_ordinary_power_recovery
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ q : ℕ, GradedSerreStep.HasPrimitive (J := J) (R := R) (integerPiece I) n q) ∧
      (∀ c : Cochain (grading (J := J) (R := R)) (integerPiece I)
          MvPolynomial.X variable_mem n 0,
        differential (grading (J := J) (R := R)) (integerPiece I)
          MvPolynomial.X variable_mem n c = 0 →
        ∃! z : ↥(I ^ n : Ideal R),
          augmentation (grading (J := J) (R := R)) (integerPiece I)
            MvPolynomial.X variable_mem n (ordinaryPowerEquivIntegerPiece I n z) = c) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  let : Module.Finite (MvPolynomial J R) (reesAlgebra I) := finite_presented_module I a ha
  obtain ⟨N₁, h₁⟩ := GradedSerreVanishing.eventually_all_positive (J := J) (R := R)
    (integerPiece I)
  obtain ⟨N₂, h₂⟩ := GradedSerreVanishing.eventually_augmentation_recovery (J := J) (R := R)
    (integerPiece I)
  obtain ⟨N₃, h₃⟩ := ReesCechInjectivity.eventually_augmentation_injective I a ha
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  refine ⟨h₁ n hn₁, ?_⟩
  intro c hc
  obtain ⟨m, hm⟩ := h₂ n hn₂ c hc
  refine ⟨(ordinaryPowerEquivIntegerPiece I n).symm m, ?_, ?_⟩
  · simpa only [AddEquiv.apply_symm_apply] using hm
  · intro z hz
    apply (ordinaryPowerEquivIntegerPiece I n).injective
    rw [AddEquiv.apply_symm_apply]
    exact h₃ n hn₃ (hz.trans hm.symm)

end
end PiExponent.ReesCechRecovery

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesProductRestriction
section
namespace OAI

namespace PiExponent.ReesProductRestriction
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
open PiExponent.ReesLocalizedIntersections PiExponent.ReesProductChart PiExponent.ReesProductPower
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)

omit [Fintype J] in
theorem productGenerator_factor {s t : Finset J} (hst : s ⊆ t) :
    productGenerator I a t = productGenerator I a s * productGenerator I a (t \ s) := by
  simp only [productGenerator_eq_prod]
  exact (Finset.prod_sdiff hst).symm.trans (mul_comm _ _)

omit [Fintype J] in
theorem coefficientProduct_factor {s t : Finset J} (hst : s ⊆ t) :
    coefficientProduct I a t = coefficientProduct I a s * coefficientProduct I a (t \ s) := by
  exact (Finset.prod_sdiff hst).symm.trans (mul_comm _ _)

def chartRestriction {s t : Finset J} (hst : s ⊆ t) : Chart I a s →+* Chart I a t :=
  HomogeneousLocalization.awayMap (piece I) (productGenerator_mem I a (t \ s))
    (productGenerator_factor I a hst)

theorem chartRestriction_base {s t : Finset J} (hst : s ⊆ t) (r : R) :
    chartRestriction I a hst (ReesProductChart.chartBase I a s r) =
      ReesProductChart.chartBase I a t r :=
  HomogeneousLocalization.awayMap_fromZeroRingHom _ _ _ _

omit [Fintype J] [DecidableEq J] in
theorem chartMap_mk_homogeneous (s : Finset J) {d : ℕ}
    (hgen : productGenerator I a s ∈ piece I d) (k : ℕ) (m : reesAlgebra I)
    (hm : m ∈ piece I (k • d)) :
    ReesProductChart.chartMap I a s (HomogeneousLocalization.Away.mk (piece I) hgen k m hm) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a s)) (evaluation I m)
        (powerDenominator (coefficientProduct I a s) k) := by
  simp only [ReesProductChart.chartMap, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  simp only [map_pow, evaluation_productGenerator, powerDenominator_val]

omit [Fintype J] in
theorem coefficientRestriction_fraction {s t : Finset J} (hst : s ⊆ t) (r : R) (k : ℕ) :
    coefficientRestriction I a hst
      (IsLocalization.mk' (Localization.Away (coefficientProduct I a s)) r
        (powerDenominator (coefficientProduct I a s) k)) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a t))
        (r * coefficientProduct I a (t \ s) ^ k)
        (powerDenominator (coefficientProduct I a t) k) := by
  have hu : IsUnit (algebraMap R (Localization.Away (coefficientProduct I a t))
      (coefficientProduct I a s)) :=
    IsLocalization.Away.isUnit_of_dvd (coefficientProduct I a t)
      ⟨coefficientProduct I a (t \ s), coefficientProduct_factor I a hst⟩
  apply (hu.pow k).mul_right_injective
  calc
    _ = algebraMap R (Localization.Away (coefficientProduct I a t)) r := by
      have h := congrArg (coefficientRestriction I a hst)
        (IsLocalization.mk'_spec' (Localization.Away (coefficientProduct I a s)) r
          (powerDenominator (coefficientProduct I a s) k))
      simpa only [map_mul, coefficientRestriction_algebraMap, powerDenominator_val, map_pow] using h
    _ = _ := by
      rw [← map_pow]
      dsimp only
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
      symm
      apply IsLocalization.mk'_eq_iff_eq_mul.mpr
      rw [← map_mul]
      congr 1
      change coefficientProduct I a s ^ k * (r * coefficientProduct I a (t \ s) ^ k) =
        r * coefficientProduct I a t ^ k
      rw [coefficientProduct_factor I a hst, mul_pow]
      ring

theorem chartMap_restriction {s t : Finset J} (hst : s ⊆ t) (q : Chart I a s) :
    ReesProductChart.chartMap I a t (chartRestriction I a hst q) =
      coefficientRestriction I a hst (ReesProductChart.chartMap I a s q) := by
  obtain ⟨k, m, hm, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (productGenerator_mem I a s) q
  rw [chartRestriction, HomogeneousLocalization.awayMap_mk, chartMap_mk_homogeneous,
    ReesProductChart.chartMap_mk, coefficientRestriction_fraction,
    map_mul, (evaluation I).map_pow, evaluation_productGenerator]

theorem chartRestriction_power_mem {s t : Finset J} (hst : s ⊆ t) (n : ℕ)
    (q : ↥((I ^ n).map (ReesProductChart.chartBase I a s))) :
    chartRestriction I a hst q.val ∈ (I ^ n).map (ReesProductChart.chartBase I a t) := by
  have hmap : ((I ^ n).map (ReesProductChart.chartBase I a s)).map (chartRestriction I a hst) =
      (I ^ n).map (ReesProductChart.chartBase I a t) := by
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact chartRestriction_base I a hst r
  rw [← hmap]
  exact Ideal.mem_map_of_mem _ q.property

def chartPowerRestriction {s t : Finset J} (hst : s ⊆ t) (n : ℕ) :
    ↥((I ^ n).map (ReesProductChart.chartBase I a s)) →+
      ↥((I ^ n).map (ReesProductChart.chartBase I a t)) where
  toFun q := ⟨chartRestriction I a hst q.val, chartRestriction_power_mem I a hst n q⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem chartPowerMap_restriction {s t : Finset J} {j k : J}
    (hj : j ∈ s) (hk : k ∈ t) (hst : s ⊆ t) (n : ℕ) (z : Piece I a s n) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    chartPowerMap I a hk n (setRestriction (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem hst n z) =
      chartPowerRestriction I a hst n (chartPowerMap I a hj n z) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply Subtype.ext
  apply ReesProductChart.chartMap_injective I a t
  change ReesProductChart.chartMap I a t _ =
    ReesProductChart.chartMap I a t (chartRestriction I a hst (chartPowerMap I a hj n z).val)
  rw [chartPowerMap_evaluation I a hk, chartMap_restriction, chartPowerMap_evaluation I a hj,
    pieceEvaluation_restriction]

end
end PiExponent.ReesProductRestriction

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.IdealModuleRestriction
section
namespace OAI

namespace PiExponentSeshadri.IdealModule
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {X Y : Scheme.{0}}

lemma restrictedInclusion_structureMap_eq_zero (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    restrictedInclusion I f ≫ structureMap (I.comap f).subschemeι = 0 := by
  apply hom_ext_affine
  intro U
  ext x
  change (I.comap f).subschemeι.app U.1 ((restrictedInclusion I f).app U.1 x) = 0
  apply RingHom.mem_ker.mp
  rw [(I.comap f).ker_subschemeι_app U, ← restricted_image I f U]
  exact ⟨x,rfl⟩

def restrictedToClosed (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f] :
    (closedModule I).restrict f ⟶ closedModule (I.comap f) :=
  kernel.lift (structureMap (I.comap f).subschemeι) (restrictedInclusion I f)
    (restrictedInclusion_structureMap_eq_zero I f)

@[reassoc (attr := simp)] lemma restrictedToClosed_inclusion (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    restrictedToClosed I f ≫ closedInclusion (I.comap f) = restrictedInclusion I f :=
  kernel.lift_ι _ _ _

instance restrictedToClosed_isIso (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f] :
    IsIso (restrictedToClosed I f) := by
  apply isIso_of_affine_app
  intro U
  let : Mono (closedInclusion (I.comap f)).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules X).map (closedInclusion (I.comap f))))
  let : Mono (restrictedInclusion I f).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules X).map (restrictedInclusion I f)))
  have ht : Function.Injective ((closedInclusion (I.comap f)).app U.1) := by
    exact PresheafOfModules.injective_of_mono (closedInclusion (I.comap f)).val (op U.1)
  have hs : Function.Injective ((restrictedInclusion I f).app U.1) := by
    exact PresheafOfModules.injective_of_mono (restrictedInclusion I f).val (op U.1)
  have he (x : Γ((closedModule I).restrict f,U.1)) :
      (closedInclusion (I.comap f)).app U.1 ((restrictedToClosed I f).app U.1 x) =
        (restrictedInclusion I f).app U.1 x :=
    congrArg (fun g => g.app U.1 x) (restrictedToClosed_inclusion I f)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    apply hs
    rw [← he x, ← he y, h]
  · intro x
    have hx : (closedInclusion (I.comap f)).app U.1 x ∈ (I.comap f).ideal U := by
      rw [← closed_image (I.comap f) U]
      exact ⟨x,rfl⟩
    rw [← restricted_image I f U] at hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨y, ht ((he y).trans hy)⟩

def closedModuleRestrictIso (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f] :
    (closedModule I).restrict f ≅ closedModule (I.comap f) := asIso (restrictedToClosed I f)

lemma closedModuleRestrictIso_naturality {I J : Y.IdealSheafData} (h : I ≤ J)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctor f).map (closedMap h) ≫ (closedModuleRestrictIso J f).hom =
      (closedModuleRestrictIso I f).hom ≫ closedMap (Scheme.IdealSheafData.comap_mono f h) := by
  apply (cancel_mono (closedInclusion (J.comap f))).mp
  simp only [Category.assoc, closedMap_inclusion]
  change (Scheme.Modules.restrictFunctor f).map (closedMap h) ≫
    restrictedToClosed J f ≫ closedInclusion (J.comap f) =
    restrictedToClosed I f ≫ closedInclusion (I.comap f)
  rw [restrictedToClosed_inclusion, restrictedToClosed_inclusion]
  unfold restrictedInclusion
  let F : Y.Modules ⥤ X.Modules := Scheme.Modules.restrictFunctor f
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g : F.obj (closedModule I) ⟶ F.obj (unit Y) =>
      g ≫ (Scheme.Modules.restrictUnitIso f).hom)
      (F.map_comp (closedMap h) (closedInclusion J)).symm).trans
      (congrArg (fun g : closedModule I ⟶ unit Y =>
        F.map g ≫ (Scheme.Modules.restrictUnitIso f).hom) (closedMap_inclusion h)))

end
end PiExponentSeshadri.IdealModule

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.IdealSectionRestriction
section
namespace OAI

noncomputable section
namespace PiExponent.IdealSectionRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule
variable {X Y : Scheme.{0}}

def sectionsEquiv (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f]
    (U : X.Opens) :
    Γ(closedModule I, f ''ᵁ U) ≃+ Γ(closedModule (I.comap f), U) :=
  ((closedModule I).restrictAppIso f U).symm.addCommGroupIsoToAddEquiv.trans
    (asIso ((closedModuleRestrictIso I f).hom.app U)).addCommGroupIsoToAddEquiv

theorem sectionsEquiv_inclusion (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (U : X.Opens) (s : Γ(closedModule I, f ''ᵁ U)) :
    (closedInclusion (I.comap f)).app U (sectionsEquiv I f U s) =
      (f.appIso U).hom ((closedInclusion I).app (f ''ᵁ U) s) := by
  have h := congrArg (fun g => g.app U s) (restrictedToClosed_inclusion I f)
  exact h

theorem inclusion_injective (I : Y.IdealSheafData) (U : Y.Opens) :
    Function.Injective ((closedInclusion I).app U) := by
  let : Mono (closedInclusion I).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules Y).map (closedInclusion I)))
  exact PresheafOfModules.injective_of_mono (closedInclusion I).val (op U)

def pullback (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    Γ(closedModule I,U) →+ Γ(closedModule (I.comap f),V) :=
  ((closedModule (I.comap f)).presheaf.map (homOfLE h).op).hom.comp
    ((GeometrySupport.IdealPullbackMap.comap f I).app U).hom

theorem pullback_inclusion (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (s : Γ(closedModule I,U)) :
    (closedInclusion (I.comap f)).app V (pullback f I U V h s) =
      f.appLE U V h ((closedInclusion I).app U s) := by
  have hn := PresheafOfModules.naturality_apply (closedInclusion (I.comap f)).val
    (homOfLE h).op ((GeometrySupport.IdealPullbackMap.comap f I).app U s)
  change (closedInclusion (I.comap f)).app V (pullback f I U V h s) =
    X.presheaf.map (homOfLE h).op
      ((closedInclusion (I.comap f)).app (f ⁻¹ᵁ U)
        ((GeometrySupport.IdealPullbackMap.comap f I).app U s)) at hn
  have he := congrArg (fun g => g.app U s)
    (GeometrySupport.IdealPullbackMap.comap_inclusion f I)
  exact hn.trans (congrArg (X.presheaf.map (homOfLE h).op) he)

theorem pullback_eq_sectionsEquiv (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] [QuasiCompact f] (U : X.Opens) :
    pullback f I (f ''ᵁ U) U (f.preimage_image_eq U).ge =
      (sectionsEquiv I f U).toAddMonoidHom := by
  ext s
  apply inclusion_injective (I.comap f) U
  have he := sectionsEquiv_inclusion I f U s
  rw [Scheme.Hom.appIso_hom'] at he
  exact (pullback_inclusion f I (f ''ᵁ U) U (f.preimage_image_eq U).ge s).trans he.symm

def idealCongr {I J : Y.IdealSheafData} (h : I = J) (U : Y.Opens) :
    Γ(closedModule I,U) ≃+ Γ(closedModule J,U) := by
  subst J
  exact AddEquiv.refl _

theorem idealCongr_inclusion {I J : Y.IdealSheafData} (h : I = J) (U : Y.Opens)
    (s : Γ(closedModule I,U)) :
    (closedInclusion J).app U (idealCongr h U s) = (closedInclusion I).app U s := by
  subst J
  rfl

theorem pullback_comp {Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [QuasiCompact f] [QuasiCompact g] (I : Z.IdealSheafData)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) (hW : W ≤ f ⁻¹ᵁ V) (s : Γ(closedModule I,U)) :
    pullback f (I.comap g) V W hW (pullback g I U V hV s) =
      idealCongr (I.comap_comp f g) W
        (pullback (f ≫ g) I U W
          (hW.trans ((Opens.map f.base).map (homOfLE hV)).le) s) := by
  apply inclusion_injective ((I.comap g).comap f) W
  rw [idealCongr_inclusion]
  have h₁ := pullback_inclusion f (I.comap g) V W hW (pullback g I U V hV s)
  have h₂ := pullback_inclusion g I U V hV s
  have h₃ := pullback_inclusion (f ≫ g) I U W
    (hW.trans ((Opens.map f.base).map (homOfLE hV)).le) s
  exact (h₁.trans (congrArg (f.appLE V W hW) h₂)).trans
    ((congrArg (fun k : Γ(Z,U) ⟶ Γ(X,W) => k ((closedInclusion I).app U s))
      (Scheme.Hom.appLE_comp_appLE f g U V W hV hW)).trans h₃.symm)

theorem pullback_self (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) :
    pullback f I U (f ⁻¹ᵁ U) le_rfl =
      ((GeometrySupport.IdealPullbackMap.comap f I).app U).hom := by
  ext s
  exact congrArg (fun a => a ((GeometrySupport.IdealPullbackMap.comap f I).app U s))
    ((closedModule (I.comap f)).presheaf.map_id (op (f ⁻¹ᵁ U)))

theorem pullback_bijective_iff_comap (f : X ⟶ Y) [QuasiCompact f]
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (he : V = f ⁻¹ᵁ U) :
    Function.Bijective (pullback f I U V h) ↔
      Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f I).app U) := by
  subst V
  rw [pullback_self]
  rfl

end PiExponent.IdealSectionRestriction

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.IdealPullbackOpenSquare
section
namespace OAI

noncomputable section
namespace PiExponent.IdealSectionRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule

private theorem bijective_iff_of_square {A B C D : Type*}
    (p : A → B) (q : C → D) (a : A → C) (b : B → D)
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (h : ∀ x, b (p x) = q (a x)) : Function.Bijective p ↔ Function.Bijective q := by
  have he : b ∘ p = q ∘ a := funext h
  rw [← hb.of_comp_iff' p, he]
  exact Function.Bijective.of_comp_iff q ha

private theorem appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

theorem squareIdeal {X Y X' Y' : Scheme.{0}} (f : Y ⟶ X)
    (j : X' ⟶ X) (k : Y' ⟶ Y) (f' : Y' ⟶ X') (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) :
    (I.comap f).comap k = (I.comap j).comap f' := by
  rw [← I.comap_comp k f, ← I.comap_comp f' j, h]

theorem pullback_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X'.Opens) (V : Y'.Opens)
    (hV : k ''ᵁ V ≤ f ⁻¹ᵁ (j ''ᵁ U)) (hV' : V ≤ f' ⁻¹ᵁ U)
    (s : Γ(closedModule I, j ''ᵁ U)) :
    idealCongr (squareIdeal f j k f' h I) V
      (sectionsEquiv (I.comap f) k V
        (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV s)) =
      pullback f' (I.comap j) U V hV' (sectionsEquiv I j U s) := by
  apply inclusion_injective ((I.comap j).comap f') V
  rw [idealCongr_inclusion]
  have h₁ := sectionsEquiv_inclusion (I.comap f) k V
    (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV s)
  have h₂ := pullback_inclusion f I (j ''ᵁ U) (k ''ᵁ V) hV s
  have h₃ := pullback_inclusion f' (I.comap j) U V hV' (sectionsEquiv I j U s)
  have h₄ := sectionsEquiv_inclusion I j U s
  rw [Scheme.Hom.appIso_hom'] at h₁ h₄
  have hh : f.appLE (j ''ᵁ U) (k ''ᵁ V) hV ≫
      k.appLE (k ''ᵁ V) V (k.preimage_image_eq V).ge =
      j.appLE (j ''ᵁ U) U (j.preimage_image_eq U).ge ≫ f'.appLE U V hV' := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr h _ _ _ _
  exact (h₁.trans (congrArg (k.appLE (k ''ᵁ V) V (k.preimage_image_eq V).ge) h₂)).trans
    ((congrArg (fun a => a ((closedInclusion I).app (j ''ᵁ U) s)) hh).trans
      ((congrArg (f'.appLE U V hV') h₄).symm.trans h₃.symm))

theorem pullback_open_square_bijective_iff {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X'.Opens) (V : Y'.Opens)
    (hV : k ''ᵁ V ≤ f ⁻¹ᵁ (j ''ᵁ U)) (hV' : V ≤ f' ⁻¹ᵁ U) :
    Function.Bijective (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV) ↔
      Function.Bijective (pullback f' (I.comap j) U V hV') := by
  exact bijective_iff_of_square
    (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV)
    (pullback f' (I.comap j) U V hV')
    (sectionsEquiv I j U)
    (fun z => idealCongr (squareIdeal f j k f' h I) V
      (sectionsEquiv (I.comap f) k V z))
    (sectionsEquiv I j U).bijective
    ((idealCongr (squareIdeal f j k f' h I) V).bijective.comp
      (sectionsEquiv (I.comap f) k V).bijective)
    (pullback_open_square f j k f' h I U V hV hV')

theorem comap_app_bijective_iff_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hj : j ''ᵁ U' = U) (hk : k ''ᵁ V' = f ⁻¹ᵁ U)
    (hv : V' = f' ⁻¹ᵁ U') :
    Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f I).app U) ↔
      Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f' (I.comap j)).app U') := by
  subst U
  exact (pullback_bijective_iff_comap f I (j ''ᵁ U') (k ''ᵁ V') hk.le hk).symm.trans
    ((pullback_open_square_bijective_iff f j k f' h I U' V' hk.le hv.le).trans
      (pullback_bijective_iff_comap f' (I.comap j) U' V' hv.le hv))

end PiExponent.IdealSectionRestriction

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.BlowupPresentationRestriction
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames
variable {X B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}

lemma presents_post_toSpec [IsAffine X] (J : LineBundle B)
    (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    PresentsPullbackIdeal (IdealPullback.specIdeal (I.ideal ⟨⊤,isAffineOpen_top X⟩))
      (π ≫ X.isoSpec.hom) J ι := by
  refine ⟨hJ.1,?_⟩
  intro U V e
  rw [InvertibleLocal.image_eq_comap I π J ι hJ U,
    ← IdealPullback.comap_ideal _ (π ≫ X.isoSpec.hom) U V e,
      Scheme.IdealSheafData.comap_comp]
  rw [show (IdealPullback.specIdeal (I.ideal ⟨⊤,isAffineOpen_top X⟩)).comap
    X.isoSpec.hom = I from IdealPullback.specIdeal_comap_toSpec I]

lemma presents_morphismRestrict (J : LineBundle B) (ι : J.sheaf ⟶ O B)
    (hJ : PresentsPullbackIdeal I π J ι) (U : X.affineOpens) :
    PresentsPullbackIdeal (I.comap U.1.ι) (π ∣_ U.1)
      (J.restrict (π ⁻¹ᵁ U.1).ι) (InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι) := by
  refine ⟨@InvertibleLocal.restrictedInclusion_mono _ _ J ι
    (π ⁻¹ᵁ U.1).ι inferInstance hJ.1, ?_⟩
  intro V W hVW
  change ((InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι).val.app
    (Opposite.op V.1)).hom.range = _
  rw [InvertibleLocal.restricted_image_on_chart J ι hJ (π ⁻¹ᵁ U.1).ι V U (by
    rintro _ ⟨x,hx,rfl⟩; exact x.property),
    ← Scheme.IdealSheafData.comap_comp,← morphismRestrict_ι π U.1,
      Scheme.IdealSheafData.comap_comp]
  exact IdealPullback.comap_ideal _ (π ∣_ U.1) V W hVW

end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.AmpleFromCover
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.Projective PiExponentSeshadri.TensorPure
variable {X : Scheme.{0}}

theorem LineBundle.section_basicOpen [IsIntegral X] [CompactSpace X]
    (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (hne : (sectionOpen X s : Set X).Nonempty) (f : Γ(X,sectionOpen X s)) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : O X ⟶ (L.pow n).sheaf,
      sectionOpen X t = X.basicOpen f := by
  let U := sectionOpen X s
  obtain ⟨N,hN⟩ := L.power_extension_ratio s hne (U.topIso.inv f)
  let n := max N 1
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0<1) (le_max_right N 1)
  obtain ⟨t,ht⟩ := hN n (le_max_left N 1)
  let q := tensorSection s t
  have hsub : SectionOpens.isoOpen q ≤ U := by
    exact (section_open L (L.pow n) s t).le.trans inf_le_left
  have hi : IsIso (restrictSection U.ι (powerSection s n)) :=
    isIso_restricted_section _ _ (L.sectionOpen_power s hn)
  let e : (L.pow n).sheaf.restrict U.ι ≅ O U.toScheme :=
    (asIso (restrictSection U.ι (powerSection s n))).symm
  have hcoef : coefficient e (restrictSection U.ι t) = U.topIso.inv f := by
    apply coefficient_ratio e (powerSection s n) t
    · exact coefficient_frame e
    · exact ht
  have hnorm : coefficient (sectionFrame s) (restrictSection U.ι s) = 1 :=
    sectionFrame_normalized s
  have hpre : U.ι ⁻¹ᵁ SectionOpens.isoOpen q = U.toScheme.basicOpen (U.topIso.inv f) := by
    refine (preimage_isoOpen q U.ι (tensorFrame L (L.pow n) U (sectionFrame s) e)).trans ?_
    apply congrArg U.toScheme.basicOpen
    exact (local_section_coefficient L (L.pow n) U (sectionFrame s) e s t).trans
      ((congrArg₂ (fun (a b : Γ(U.toScheme, ⊤)) => a * b) hnorm hcoef).trans
        (one_mul _))
  refine ⟨n+1,by omega,q,?_⟩
  change SectionOpens.isoOpen q = _
  calc
    _ = U.ι ''ᵁ (U.ι ⁻¹ᵁ SectionOpens.isoOpen q) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_eq_right.mpr hsub]
    _ = _ := by rw [hpre,U.ι_image_basicOpen_topIso_inv]

theorem LineBundle.ample_of_affine_section_cover [IsIntegral X] [CompactSpace X]
    (L : LineBundle X) {ι : Type*} (s : ι → (O X ⟶ L.sheaf))
    (hc : (⨆ i, sectionOpen X (s i)) = ⊤)
    (ha : ∀ i, IsAffineOpen (sectionOpen X (s i))) : L.IsAmple := by
  intro x V hx
  have hc' : x ∈ ⨆ i, sectionOpen X (s i) := by rw [hc]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hc'
  obtain ⟨f,hf,hxf⟩ := (ha i).exists_basicOpen_le ⟨x,hx⟩ hi
  obtain ⟨n,hn,t,ht⟩ := L.section_basicOpen (s i) ⟨x,hi⟩ f
  exact ⟨n,hn,t,ht.symm ▸ hxf,ht.le.trans hf,ht.symm ▸ (ha i).basicOpen f⟩

end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesRelativeSections
section
namespace OAI

noncomputable section

namespace PiExponentSeshadri.InvertibleLocal
open CategoryTheory AlgebraicGeometry Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y Z : Scheme.{0}}

lemma frame_ideal [IsAffine X] {I : X.IdealSheafData} {f : Y ⟶ X}
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (h : PresentsPullbackIdeal I f J ι)
    (j : Z ⟶ Y) [IsOpenImmersion j] [IsAffine Z]
    (e : J.sheaf.restrict j ≅ O Z) :
    ((I.comap f).comap j).ideal ⟨⊤,isAffineOpen_top Z⟩ =
      Ideal.span {endValue (e.inv ≫ restrictedInclusion J ι j)} := by
  change _ = Ideal.span {UnitEndomorphism.equation (e.inv ≫ restrictedInclusion J ι j) ⊤}
  rw [← UnitEndomorphism.image_principal _ ⊤, ← restricted_image J ι h j ⟨⊤, isAffineOpen_top Z⟩]
  ext r
  change (∃ s, (restrictedInclusion J ι j).val.app (op ⊤) s = r) ↔
    ∃ s, (restrictedInclusion J ι j).val.app (op ⊤) (e.inv.val.app (op ⊤) s) = r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e.hom.val.app (op ⊤) s, ?_⟩
    have ht : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) s) = s :=
      congrArg (fun k : J.sheaf.restrict j ⟶ J.sheaf.restrict j => k.val.app (op ⊤) s) e.hom_inv_id
    rw [ht]; exact hs
  · rintro ⟨s, hs⟩
    exact ⟨e.inv.val.app (op ⊤) s, hs⟩
end PiExponentSeshadri.InvertibleLocal

namespace PiExponentSeshadri.ReesGrading
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SpecMaps

private theorem mono_inv_comp {D : Type*} [Category D] {A B C : D}
    (e : A ≅ B) (f : A ⟶ C) (hf : Mono f) : Mono (e.inv ≫ f) := by
  let := hf
  infer_instance

private theorem map_comp_through {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B T : C} {U V : D}
    (u : U ⟶ F.obj A) (s : A ⟶ B) (t : B ⟶ T) (v : F.obj T ⟶ V) :
    (u ≫ F.map s) ≫ F.map t ≫ v = (u ≫ F.map (s ≫ t)) ≫ v := by
  simp only [Functor.map_comp, Category.assoc]

variable {R : Type} [CommRing R] (I : Ideal R)
variable {B : Scheme.{0}} (f : B ⟶ Spec (.of R))
  (J : LineBundle B) (ι : J.sheaf ⟶ O B)
  (hJ : PresentsPullbackIdeal (IdealPullback.specIdeal I) f J ι)
include hJ

theorem relative_generator_section (a : I) :
    ∃ s : O B ⟶ J.sheaf,
      s ≫ ι = scalarEnd ((coordinate f) a.val) := by
  let : Mono ι := hJ.1
  obtain ⟨s,hs,-⟩ := global_division_of_local_lifts ι
      (scalarEnd ((coordinate f) a.val)) (by
    intro x
    obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
    let r := endValue (e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι)
    have hI : I.map (coordinate (U.1.ι ≫ f)).hom = Ideal.span {r} := by
      rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
      exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
    have hmem : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
        (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) ∈ Ideal.span {r} := by
      rw [← hI]
      have he : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
          (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) =
          coordinate (U.1.ι ≫ f) a.val := by
        erw [coefficient, endValue_restrict, endValue_scalarEnd]
        rw [coordinate_comp]
        rfl
      rw [he]
      exact Ideal.mem_map_of_mem _ a.property
    obtain ⟨t,ht⟩ := framed_local_division e (Scheme.Modules.restrictUnitIso U.1.ι)
      ((Scheme.Modules.restrictFunctor U.1.ι).map ι)
      (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) hmem
    exact ⟨U.1,hx,t,ht⟩)
  exact ⟨s,hs⟩

theorem relative_generator_section_open (β : B ⟶ affineBlowup I) (hβ : β ≫ projection I = f) (a : I)
    (s : O B ⟶ J.sheaf)
    (hs : s ≫ ι = scalarEnd ((coordinate f) a.val)) :
    SectionOpens.isoOpen s = β ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
  let : Mono ι := hJ.1
  ext x
  obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
  let g := e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι
  have hg : Mono g := mono_inv_comp e (InvertibleLocal.restrictedInclusion J ι U.1.ι)
    (@InvertibleLocal.restrictedInclusion_mono _ _ J ι U.1.ι inferInstance hJ.1)
  let r := endValue g
  have hr : IsRegular r := @UnitEndomorphism.equation_regular U.1.toScheme g hg ⊤
  have hI : I.map (coordinate (U.1.ι ≫ f)).hom = Ideal.span {r} := by
    rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
    exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
  let h := principalScheme I U.1.toScheme (coordinate (U.1.ι ≫ f)).hom r hI hr
  have hh : h = U.1.ι ≫ β := by
    apply invertible_unique I h (U.1.ι ≫ β) (U.1.ι ≫ f)
    · exact (principalScheme_projection I U.1.toScheme _ r hI hr).trans (factor _)
    · rw [Category.assoc,hβ]
    · exact InvertibleLocal.invertible_restrict _ _ ⟨J,ι,hJ⟩ U.1.ι
  have hscalar : coefficient e (restrictSection U.1.ι s) * r =
      coordinate (U.1.ι ≫ f) a.val := by
    have hcomp : (restrictSection U.1.ι s ≫ e.hom) ≫ g =
        restrictSection U.1.ι (scalarEnd ((coordinate f) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom := by
      dsimp [g,InvertibleLocal.restrictedInclusion]
      simp only [Category.assoc,Iso.hom_inv_id_assoc]
      rw [← hs]
      simp only [restrictSection]
      exact map_comp_through (Scheme.Modules.restrictFunctor U.1.ι)
        (Scheme.Modules.restrictUnitIso U.1.ι).inv s ι
        (Scheme.Modules.restrictUnitIso U.1.ι).hom
    have H := congrArg (endValue (X := U.1.toScheme)) hcomp
    rw [coordinate_comp]
    exact ((endValue_comp (restrictSection U.1.ι s ≫ e.hom) g).symm.trans H).trans
      ((endValue_restrict U.1.ι (scalarEnd ((coordinate f) a.val))).trans
        (congrArg U.1.ι.appTop (endValue_scalarEnd ((coordinate f) a.val))))
  have hc : coefficient e (restrictSection U.1.ι s) =
      BlowupLift.coefficient I (coordinate (U.1.ι ≫ f)).hom r hI a := by
    apply hr.left
    exact (mul_comm _ _).trans (hscalar.trans
      (BlowupLift.mul_coefficient I _ r hI a).symm)
  have hloc : U.1.ι ⁻¹ᵁ SectionOpens.isoOpen s =
      U.1.ι ⁻¹ᵁ β ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
    rw [preimage_isoOpen s U.1.ι e,hc]
    have H := principalScheme_preimage I U.1.toScheme _ r hI hr a
    change h ⁻¹ᵁ _ = _ at H
    rw [hh] at H
    exact H.symm
  exact SetLike.ext_iff.mp hloc ⟨x,hx⟩

end

open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SpecMaps
variable {R : Type} [CommRing R] (I : Ideal R)
variable {B : Scheme.{0}} (f : B ⟶ Spec (.of R))
  (J : LineBundle B) (ι : J.sheaf ⟶ O B)
  (hJ : PresentsPullbackIdeal (IdealPullback.specIdeal I) f J ι)
include hJ

theorem relative_affine_section_cover (hf : IsBlowup (IdealPullback.specIdeal I) f) :
    ∃ s : I → (O B ⟶ J.sheaf),
      (⨆ a, SectionOpens.isoOpen (s a)) = ⊤ ∧
      ∀ a, IsAffineOpen (SectionOpens.isoOpen (s a)) := by
  classical
  let e : B ≅ affineBlowup I := hf.iso (rees_isBlowup I)
  let : IsIso e.hom := ⟨⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩
  choose s hs using relative_generator_section I f J ι hJ
  have ho a := relative_generator_section_open I f J ι hJ e.hom
    (hf.iso_hom_comp (rees_isBlowup I)) a (s a) (hs a)
  refine ⟨s,?_,fun a => ?_⟩
  · simp only [ho]
    exact e.hom.iSup_preimage_eq_top (iSup_generator_basicOpen I)
  · rw [ho]
    exact @IsAffineOpen.preimage_of_isIso B (affineBlowup I) _
      (Proj.isAffineOpen_basicOpen (piece I) (generator I a) (generator_mem I a)
        (by decide : 0 < (1:ℕ))) e.hom e.isIso_hom
end PiExponentSeshadri.ReesGrading

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.MixedFrameExtension
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure
variable {X : Scheme.{0}}

theorem LineBundle.divisible_mixed_extension [IsIntegral X] [CompactSpace X] (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (w : Γ(M.sheaf,sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow (n+1)).tensor M).sheaf,
      sectionOpen X t ≤ sectionOpen X s ∧
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        pure (L.pow (n+1)).sheaf M.sheaf (sectionOpen X s)
          ((powerSection s (n+1)).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s))) w := by
  obtain ⟨N,hN⟩ := L.mixed_extension M s hD w
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht⟩ := hN n hn
  let q := tensorSection s t ≫ (lineTensorAssoc L (L.pow n) M).inv
  refine ⟨q,?_,?_⟩
  · change SectionOpens.isoOpen (tensorSection s t ≫ (lineTensorAssoc L (L.pow n) M).symm.hom) ≤ _
    erw [SectionOpens.isoOpen_postcomp,section_open L ((L.pow n).tensor M)]
    exact inf_le_left
  · let D := sectionOpen X s
    change (lineTensorAssoc L (L.pow n) M).inv.app D ((tensorSection s t).app D (1 : Γ(X,D))) = _
    have h := (section_apply s t D).trans
      (congrArg (pure L.sheaf ((L.pow n).tensor M).sheaf D (s.app D (1 : Γ(X,D)))) ht)
    exact (congrArg ((lineTensorAssoc L (L.pow n) M).inv.app D) h).trans
      ((assoc_inv_pure L (L.pow n) M D _ _ w).trans
       (congrArg (fun z => pure (L.pow (n+1)).sheaf M.sheaf D z w) (power_succ_apply s n D).symm))

theorem LineBundle.mixed_frame_extension [IsIntegral X] [CompactSpace X] (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (e : M.sheaf.restrict (sectionOpen X s).ι ≅ O (sectionOpen X s).toScheme) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow (n+1)).tensor M).sheaf,
      sectionOpen X t = sectionOpen X s ∧
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        pure (L.pow (n+1)).sheaf M.sheaf (sectionOpen X s)
          ((powerSection s (n+1)).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)))
          (openSectionEquiv M.sheaf (sectionOpen X s) e.inv) := by
  obtain ⟨N,hN⟩ := L.divisible_mixed_extension M s hD
    (openSectionEquiv M.sheaf (sectionOpen X s) e.inv)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht,hv⟩ := hN n hn
  refine ⟨t,le_antisymm ht ?_,hv⟩
  have hi : IsIso (restrictSection (sectionOpen X s).ι (powerSection s (n+1))) := by
    have hs := L.sectionOpen_power s (by omega : 0 < n+1)
    exact isIso_restricted_section _ _ hs
  exact mixed_value_open (sectionOpen X s) (powerSection s (n+1)) e.inv t hv

end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.MixedSectionOpenExtension
section
namespace OAI


namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}

theorem LineBundle.mixed_section_open_extension [IsIntegral X] [CompactSpace X]
    (L M : LineBundle X) (s : O X ⟶ L.sheaf)
    (hne : (sectionOpen X s : Set X).Nonempty)
    (w : O (sectionOpen X s).toScheme ⟶ M.sheaf.restrict (sectionOpen X s).ι) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow (n+1)).tensor M).sheaf,
      sectionOpen X t = (sectionOpen X s).ι ''ᵁ isoOpen w := by
  let U := sectionOpen X s
  obtain ⟨N,hN⟩ := L.divisible_mixed_extension M s hne (openSectionEquiv M.sheaf U w)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht,hv⟩ := hN n hn
  have hi : IsIso (restrictSection U.ι (powerSection s (n+1))) :=
    isIso_restricted_section _ _ (L.sectionOpen_power s (by omega))
  have hpre : U.ι ⁻¹ᵁ isoOpen t = isoOpen w := by
    rw [← isoOpen_restrictSection]
    have hval := mixed_value_restrict U (powerSection s (n+1)) w t hv
    have hpost := isoOpen_postcomp (tensorSection (restrictSection U.ι (powerSection s (n+1))) w)
      (moduleTensorRestrict U (L.pow (n+1)).sheaf M.sheaf).symm
    have hopen := section_open ((L.pow (n+1)).restrict U.ι) (M.restrict U.ι)
      (restrictSection U.ι (powerSection s (n+1))) w
    refine (congrArg isoOpen hval).trans (hpost.trans (hopen.trans ?_))
    have he : isoOpen (restrictSection U.ι (powerSection s (n+1))) = ⊤ := by
      apply top_unique
      intro x _
      apply (mem_isoOpen_iff _ x).mpr
      exact ⟨⊤, trivial, by infer_instance⟩
    exact (congrArg (fun V : U.toScheme.Opens => V ⊓ isoOpen w) he).trans (top_inf_eq _)
  refine ⟨t,?_⟩
  change isoOpen t = _
  rw [← hpre,Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
  exact (inf_eq_right.mpr ht).symm
end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.RelativeAffineSectionAmple
section
namespace OAI


namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens PiExponentSeshadri.Projective
variable {X : Scheme.{0}}

theorem LineBundle.eventual_twist_affine_cover [IsIntegral X] [CompactSpace X]
    (P J : LineBundle X) {κ : Type} (t : κ → (O X ⟶ P.sheaf))
    (ht : (⨆ i,isoOpen (t i)) = ⊤)
    (hlocal : ∀ i, ∃ (α : Type)
      (w : α → (O (isoOpen (t i)).toScheme ⟶ J.sheaf.restrict (isoOpen (t i)).ι)),
        (⨆ a,isoOpen (w a)) = ⊤ ∧ ∀ a, IsAffineOpen (isoOpen (w a))) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (σ : Type) (_ : Fintype σ)
      (s : σ → (O X ⟶ ((P.pow (n+1)).tensor J).sheaf)),
        (⨆ a,isoOpen (s a)) = ⊤ ∧
        (∀ a, IsAffineOpen (isoOpen (s a))) ∧
        (∀ a, (isoOpen (s a) : Set X).Nonempty) := by
  classical
  choose α w hw hwa using hlocal
  have hex (x : X) : ∃ i, x ∈ isoOpen (t i) := by
    apply Opens.mem_iSup.mp
    rw [ht]; trivial
  choose i hi using hex
  have hex' (x : X) : ∃ a, (⟨x,hi x⟩ : (isoOpen (t (i x))).toScheme) ∈
      isoOpen (w (i x) a) := by
    apply Opens.mem_iSup.mp
    erw [hw]; trivial
  choose a ha using hex'
  let V (x : X) : X.Opens := (isoOpen (t (i x))).ι ''ᵁ isoOpen (w (i x) (a x))
  have hxV (x : X) : x ∈ V x := ⟨⟨x,hi x⟩,ha x,rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hxV x⟩)
  choose N hN using fun x : F => P.mixed_section_open_extension J (t (i x.val))
    ⟨x.val,hi x.val⟩ (w (i x.val) (a x.val))
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  choose s hs using fun x : F => hN x n ((Finset.le_sup (Finset.mem_univ x)).trans hn)
  refine ⟨F,inferInstance,s,?_,?_,?_⟩
  · apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF (show x ∈ Set.univ from trivial))
    obtain ⟨hyF,hxy⟩ := Set.mem_iUnion.mp hy
    apply Opens.mem_iSup.mpr
    refine ⟨⟨y,hyF⟩,?_⟩
    rw [show isoOpen (s ⟨y,hyF⟩) = V y from hs ⟨y,hyF⟩]
    exact hxy
  · intro x
    rw [show isoOpen (s x) = V x.val from hs x]
    exact (hwa (i x.val) (a x.val)).image_of_isOpenImmersion _
  · intro x
    rw [show isoOpen (s x) = V x.val from hs x]
    exact ⟨x.val,hxV x.val⟩

end
end PiExponentSeshadri.Geometry

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.SectionZeroIdeal
section
namespace OAI

namespace PiExponent.SectionZeroIdeal
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionImageIdeal PiExponent.InverseFrames
variable {X : Scheme.{0}}

def zeroIdeal (L : LineBundle X) (s : GlobalSections X L.sheaf) : X.IdealSheafData := by
  letI := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L.inverse
  letI : L.inverse.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.inverse.sheaf).choose.isQuasicoherent
  exact imageIdealSheaf (L.dualSection s)

theorem zeroIdeal_on_frame (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme) :
    (zeroIdeal L s).ideal U =
      Ideal.span {U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))} := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L.inverse
  let : L.inverse.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.inverse.sheaf).choose.isQuasicoherent
  change (imageIdealSheaf (L.dualSection s)).ideal U = _
  rw [imageIdealSheaf_on_frame (L.dualSection s) U
    (inverseOpenFrame (lineTensorInverseIso L) U.1 e), dualSection_restrict_coefficient]

theorem zeroIdeal_ne_bot [IsIntegral X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) : zeroIdeal L s ≠ ⊥ := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨V,hxV,⟨eV⟩⟩ := L.locallyRankOne x
  obtain ⟨U,hU,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let e := restrictOpenFrame hUV eV
  let : Nonempty U := ⟨⟨x,hxU⟩⟩
  intro h
  have hi := zeroIdeal_on_frame L s ⟨U,hU⟩ e
  rw [h] at hi
  have hz : U.topIso.hom (coefficient e (restrictSection U.ι s)) = 0 := by
    have hm := Ideal.subset_span (Set.mem_singleton
      (U.topIso.hom (coefficient e (restrictSection U.ι s))))
    rw [← hi] at hm
    exact hm
  have hc : coefficient e (restrictSection U.ι s) = 0 := by
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso U.topIso.hom).injective).mp hz
  apply hs
  apply L.restricted_coefficient_injective U.ι e
  exact hc.trans ((congrArg (coefficient e) (restrictSection_zero U.ι)).trans
    (coefficient_zero e)).symm

theorem zeroIdeal_not_surjective [IsIntegral X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    ¬ Function.Surjective (zeroIdeal L s).subschemeι := by
  intro h
  apply zeroIdeal_ne_bot L s hs
  apply Scheme.IdealSheafData.support_eq_top_iff.mp
  apply TopologicalSpace.Closeds.ext
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact Set.range_eq_univ.mpr h

end
end PiExponent.SectionZeroIdeal

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Approximation.SectionZeroSupport
section
namespace OAI

namespace PiExponent.SectionZeroIdeal
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.InverseFrames PiExponent.SectionImageSupport
variable {X : Scheme.{0}}

theorem dualSection_isoOpen (L : LineBundle X) (s : GlobalSections X L.sheaf) :
    PiExponentSeshadri.SectionOpens.isoOpen (L.dualSection s) = sectionOpen X s := by
  ext x
  obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
  change (⟨x,hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ PiExponentSeshadri.SectionOpens.isoOpen (L.dualSection s) ↔
    (⟨x,hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ PiExponentSeshadri.SectionOpens.isoOpen s
  erw [isoOpen_preimage_on_frame (L.dualSection s) U
    (inverseOpenFrame (lineTensorInverseIso L) U e), dualSection_restrict_coefficient,
    preimage_isoOpen s U.ι e]

theorem zeroIdeal_support (L : LineBundle X) (s : GlobalSections X L.sheaf) :
    ((zeroIdeal L s).support : Set X) = (sectionOpen X s : Set X)ᶜ := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L.inverse
  let : SheafOfModules.IsQuasicoherent L.inverse.sheaf :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.inverse.sheaf).choose.isQuasicoherent
  change ((PiExponent.SectionImageIdeal.imageIdealSheaf (L.dualSection s)).support : Set X) = _
  rw [imageIdealSheaf_support, dualSection_isoOpen]

end
end PiExponent.SectionZeroIdeal

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeFrames
section
namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.InverseFrames
variable {X : Scheme} {M N : X.Modules}

def negativeCoordinateFrame (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si : O X ⟶ M) :
    N.restrict (SectionOpens.isoOpen si).ι ≅ O (SectionOpens.isoOpen si).toScheme :=
  inverseOpenFrame E _ (coordinatePowerFrame si n)

lemma negativeCoordinateFrame_frameChange (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si sj : O X ⟶ M)
    {W : X.Opens} (hi : W ≤ SectionOpens.isoOpen si) (hj : W ≤ SectionOpens.isoOpen sj) :
    W.topIso.hom
      (frameChange (restrictOpenFrame hi (negativeCoordinateFrame n E si))
        (restrictOpenFrame hj (negativeCoordinateFrame n E sj)) : Γ(W.toScheme,⊤)) =
      coordinateRatioOn si sj hi ^ n := by
  have h := (congrArg₂
    (fun e f : N.restrict W.ι ≅ O W.toScheme => frameChange e f)
    (inverseOpenFrame_restrict E hi (coordinatePowerFrame si n))
    (inverseOpenFrame_restrict E hj (coordinatePowerFrame sj n))).trans
      (inverseOpenFrame_frameChange E W _ _)
  have hv := congrArg
    (fun z : Γ(W.toScheme,⊤)ˣ => W.topIso.hom (z : Γ(W.toScheme,⊤))) h
  refine hv.trans ?_
  erw [coordinatePowerFrame_frameChange, map_pow, topIso_hom_restrict]
  rfl

lemma negativeCoordinateFrame_hom_change_restrict (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si sj : O X ⟶ M)
    {U W : X.Opens} (hi : U ≤ SectionOpens.isoOpen si)
    (hj : W ≤ SectionOpens.isoOpen sj) (h : W ≤ U)
    (b : freeOpen X.ringCatSheaf U ⟶ N) :
    framedHomCoefficientsEquiv W N (restrictOpenFrame hj (negativeCoordinateFrame n E sj))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
      coordinateRatioOn si sj (h.trans hi) ^ n * X.presheaf.map (homOfLE h).op
        (framedHomCoefficientsEquiv U N (restrictOpenFrame hi (negativeCoordinateFrame n E si)) b) := by
  erw [framedHomCoefficientsEquiv_change W N
    (restrictOpenFrame (h.trans hi) (negativeCoordinateFrame n E si)),
    negativeCoordinateFrame_frameChange]
  congr 1
  have hr := framedHomCoefficientsEquiv_restrict N h
    (restrictOpenFrame hi (negativeCoordinateFrame n E si)) b
  rw [restrictOpenFrame_trans] at hr
  exact hr

end
end PiExponentSeshadri.Projective

end OAI
end
