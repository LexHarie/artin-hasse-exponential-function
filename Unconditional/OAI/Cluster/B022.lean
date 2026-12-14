-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B015
import OAI.Cluster.B012
import OAI.Cluster.B021
import OAI.Cluster.B014
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import SupportCore
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.FunctionField

-- Begin OAI.NumberTheory.PiExponent.Ampleness.NumericalAmpleness
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open scoped AlgebraicGeometry

theorem open_eq_top_of_subsingleton {X : Scheme} [Subsingleton X]
    (U : X.Opens) (x : X) (hx : x ∈ U) : U = ⊤ := by
  apply top_unique
  intro y _
  simpa only [Subsingleton.elim y x] using hx

theorem exists_global_frame_of_top_frame {X : Scheme} (M : X.Modules)
    (e : M.restrict (⊤ : X.Opens).ι ≅ O (⊤ : X.Opens).toScheme) :
    ∃ s : GlobalSections X M, sectionOpen X s = ⊤ := by
  let s := (moduleSectionEquiv M).symm (openSectionEquiv M ⊤ e.inv)
  have hs : restrictSection (⊤ : X.Opens).ι s = e.inv := by
    apply (openSectionEquiv M ⊤).injective
    rw [openSectionEquiv_restrict]
    exact (moduleSectionEquiv M).apply_symm_apply _
  have hi : IsIso (restrictSection (⊤ : X.Opens).ι s) := by rw [hs]; infer_instance
  let := (Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι).isIso_inv
  have hi' : IsIso ((Scheme.Modules.restrictFunctor (⊤ : X.Opens).ι).map s) := by
    exact (isIso_comp_left_iff (Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι).inv _).mp hi
  refine ⟨s, top_unique ?_⟩
  exact le_iSup_of_le ⊤ (le_iSup_of_le hi' le_rfl)

theorem isAmple_of_subsingleton {X : Scheme} [Subsingleton X]
    (L : LineBundle X) : L.IsAmple := by
  intro x V hx
  have hV : V = ⊤ := open_eq_top_of_subsingleton V x hx
  obtain ⟨U, hxU, ⟨e⟩⟩ := (L.pow 1).locallyRankOne x
  have hU : U = ⊤ := open_eq_top_of_subsingleton U x hxU
  subst U
  obtain ⟨s, hs⟩ := exists_global_frame_of_top_frame (L.pow 1).sheaf e
  change GlobalSections X (modulePow X L.sheaf 1) at s
  change sectionOpen X s = ⊤ at hs
  obtain ⟨W, hWa, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hW : W = ⊤ := open_eq_top_of_subsingleton W x hxW
  refine ⟨1, by decide, s, ?_, ?_, ?_⟩
  · rw [hs]; trivial
  · rw [hs, hV]
  · rw [hs, ← hW]; exact hWa

theorem isAmple_of_integral_dimension_zero {X : Scheme}
    [IsIntegral X] [IsLocallyNoetherian X] (hdim : topologicalKrullDim X ≤ 0)
    (L : LineBundle X) : L.IsAmple := by
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  let : Subsingleton X := ⟨fun x y =>
    (PreirreducibleSpace.isPreirreducible_univ (X := X)).subsingleton
      (Set.mem_univ x) (Set.mem_univ y)⟩
  exact isAmple_of_subsingleton L

structure IntegralCurve (X : Scheme) where
  scheme : Scheme
  embedding : scheme ⟶ X
  closedImmersion : IsClosedImmersion embedding
  integral : IsIntegral scheme
  dimension : topologicalKrullDim scheme = 1

attribute [instance] IntegralCurve.closedImmersion IntegralCurve.integral

theorem no_integralCurve_of_dimension_zero {X : Scheme}
    (hdim : topologicalKrullDim X ≤ 0) : IsEmpty (IntegralCurve X) := by
  refine ⟨fun C => ?_⟩
  have hh := C.embedding.isClosedEmbedding.isEmbedding.topologicalKrullDim_le
  rw [C.dimension] at hh
  have : (1 : WithBot ℕ∞) ≤ 0 := hh.trans hdim
  norm_num at this

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.NakaiCohomology
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

def cohomologyMap (p : X ⟶ Spec (CommRingCat.of ℂ)) {M N : X.Modules}
    (f : M ⟶ N) (n : ℕ) :
    let _ := Module.compHom (cohomology M n) (baseScalars p)
    let _ := Module.compHom (cohomology N n) (baseScalars p)
    cohomology M n →ₗ[ℂ] cohomology N n := by
  dsimp only
  letI := Module.compHom (cohomology M n) (baseScalars p)
  letI := Module.compHom (cohomology N n) (baseScalars p)
  let g := (Ext.mk₀ f).postcompOfLinear Γ(X,⊤) (structureSheaf X) (add_zero n)
  exact { g.toAddHom with map_smul' := fun r x => g.map_smul (baseScalars p r) x }

theorem globalSections_surjective_of_h1_stationary
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hfinite₁ : let _ := Module.compHom (cohomology S.X₁ 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology S.X₁ 1))
    (hfinite₂ : let _ := Module.compHom (cohomology S.X₂ 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology S.X₂ 1))
    (hrank : cohomologyDimension p S.X₁ 1 = cohomologyDimension p S.X₂ 1)
    (hzero : ∀ z : cohomology S.X₃ 1, z = 0) :
    Function.Surjective (fun s : GlobalSections X S.X₂ => s ≫ S.g) := by
  let := Module.compHom (cohomology S.X₁ 1) (baseScalars p)
  let := Module.compHom (cohomology S.X₂ 1) (baseScalars p)
  have : FiniteDimensional ℂ (cohomology S.X₁ 1) := hfinite₁
  have : FiniteDimensional ℂ (cohomology S.X₂ 1) := hfinite₂
  let f := cohomologyMap p S.f 1
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₂ (structureSheaf X) hS b (hzero _)
    exact ⟨a,ha⟩
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  intro s
  have hboundary : (Ext.mk₀ s).comp hS.extClass rfl = 0 := by
    apply hinj
    change ((Ext.mk₀ s).comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero 1) = f 0
    rw [map_zero]
    rw [Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]
  obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ (structureSheaf X) hS (Ext.mk₀ s) rfl hboundary
  refine ⟨Ext.homEquiv₀ a, ?_⟩
  apply (Ext.mk₀_bijective (structureSheaf X) S.X₃).injective
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  exact ha

theorem eventually_constant_of_antitone_nat (a : ℕ → ℕ) (ha : Antitone a) :
    ∃ N, ∀ n, N ≤ n → a n = a N := by
  classical
  have he : ∃ k : ℕ, ∃ n, a n = k := ⟨a 0,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec he
  refine ⟨N,fun n hn => le_antisymm (ha hn) ?_⟩
  rw [hN]
  exact Nat.find_min' he ⟨n,rfl⟩

theorem eventual_globalSections_surjective
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (F Q : ℕ → X.Modules)
    (f : ∀ n, F n ⟶ F (n+1)) (g : ∀ n, F (n+1) ⟶ Q n)
    (hcomp : ∀ n, f n ≫ g n = 0)
    (hshort : ∀ n, (ShortComplex.mk (f n) (g n) (hcomp n)).ShortExact)
    (hfinite : ∀ n, let _ := Module.compHom (cohomology (F n) 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology (F n) 1))
    (hzero : ∃ N, ∀ n, N ≤ n → ∀ z : cohomology (Q n) 1, z = 0) :
    ∃ N, ∀ n, N ≤ n →
      Function.Surjective (fun s : GlobalSections X (F (n+1)) => s ≫ g n) := by
  obtain ⟨N₀,hN₀⟩ := hzero
  have hdim (n : ℕ) (hn : N₀ ≤ n) :
      cohomologyDimension p (F (n+1)) 1 ≤ cohomologyDimension p (F n) 1 := by
    let := Module.compHom (cohomology (F n) 1) (baseScalars p)
    let := Module.compHom (cohomology (F (n+1)) 1) (baseScalars p)
    have : FiniteDimensional ℂ (cohomology (F n) 1) := hfinite n
    have hsurj : Function.Surjective (cohomologyMap p (f n) 1) := by
      intro b
      exact Ext.covariant_sequence_exact₂ (structureSheaf X) (hshort n) b (hN₀ n hn _)
    exact LinearMap.finrank_le_finrank_of_surjective hsurj
  let a : ℕ → ℕ := fun n => cohomologyDimension p (F (N₀+n)) 1
  have ha : Antitone a := antitone_nat_of_succ_le (fun n => by
    simpa only [a, Nat.add_assoc] using hdim (N₀+n) (Nat.le_add_right _ _))
  obtain ⟨N,hN⟩ := eventually_constant_of_antitone_nat a ha
  refine ⟨N₀+N,fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn₀
  have hk : N ≤ k := by omega
  have he : cohomologyDimension p (F (N₀+k)) 1 =
      cohomologyDimension p (F (N₀+k+1)) 1 := by
    exact (hN k hk).trans (by simpa only [a, Nat.add_assoc] using (hN (k+1) (by omega)).symm)
  exact globalSections_surjective_of_h1_stationary p
    (ShortComplex.mk (f (N₀+k)) (g (N₀+k)) (hcomp (N₀+k)))
    (hshort (N₀+k)) (hfinite _) (hfinite _) he (hN₀ _ (by omega))

theorem cohomologyMap_bijective_of_quotient_vanishing
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (n : ℕ) (hprev : ∀ z : cohomology S.X₃ n, z = 0)
    (hnext : ∀ z : cohomology S.X₃ (n+1), z = 0) :
    Function.Bijective (cohomologyMap p S.f (n+1)) := by
  let := Module.compHom (cohomology S.X₁ (n+1)) (baseScalars p)
  let := Module.compHom (cohomology S.X₂ (n+1)) (baseScalars p)
  constructor
  · apply (injective_iff_map_eq_zero (cohomologyMap p S.f (n+1))).mpr
    intro a ha
    obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₁ (structureSheaf X) hS a ha rfl
    rw [hprev b, Ext.zero_comp] at hb
    exact hb.symm
  · intro b
    exact Ext.covariant_sequence_exact₂ (structureSheaf X) hS b (hnext _)

theorem cohomologyDimension_eq_of_quotient_vanishing
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (n : ℕ) (hprev : ∀ z : cohomology S.X₃ n, z = 0)
    (hnext : ∀ z : cohomology S.X₃ (n+1), z = 0) :
    cohomologyDimension p S.X₁ (n+1) = cohomologyDimension p S.X₂ (n+1) := by
  let := Module.compHom (cohomology S.X₁ (n+1)) (baseScalars p)
  let := Module.compHom (cohomology S.X₂ (n+1)) (baseScalars p)
  exact (LinearEquiv.ofBijective (cohomologyMap p S.f (n+1))
    (cohomologyMap_bijective_of_quotient_vanishing p S hS n hprev hnext)).finrank_eq

theorem eventual_cohomologyDimension_constant_of_two_sequences
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (F B Q R : ℕ → X.Modules)
    (f : ∀ n, F n ⟶ B n) (g : ∀ n, B n ⟶ Q n)
    (f' : ∀ n, F (n+1) ⟶ B n) (g' : ∀ n, B n ⟶ R n)
    (hcomp : ∀ n, f n ≫ g n = 0) (hcomp' : ∀ n, f' n ≫ g' n = 0)
    (hshort : ∀ n, (ShortComplex.mk (f n) (g n) (hcomp n)).ShortExact)
    (hshort' : ∀ n, (ShortComplex.mk (f' n) (g' n) (hcomp' n)).ShortExact)
    (q : ℕ)
    (hzero : ∃ N, ∀ n, N ≤ n →
      (∀ z : cohomology (Q n) q, z = 0) ∧
      (∀ z : cohomology (Q n) (q+1), z = 0) ∧
      (∀ z : cohomology (R n) q, z = 0) ∧
      (∀ z : cohomology (R n) (q+1), z = 0)) :
    ∃ N, ∀ n, N ≤ n → cohomologyDimension p (F n) (q+1) =
      cohomologyDimension p (F N) (q+1) := by
  obtain ⟨N,hN⟩ := hzero
  have hstep (n : ℕ) (hn : N ≤ n) :
      cohomologyDimension p (F n) (q+1) = cohomologyDimension p (F (n+1)) (q+1) := by
    obtain ⟨hQ₀,hQ₁,hR₀,hR₁⟩ := hN n hn
    exact (cohomologyDimension_eq_of_quotient_vanishing p _ (hshort n) q hQ₀ hQ₁).trans
      (cohomologyDimension_eq_of_quotient_vanishing p _ (hshort' n) q hR₀ hR₁).symm
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    exact (hstep (N+k) (by omega)).symm.trans (ih (by omega))

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.NakaiEulerGrowth
section
namespace OAI

namespace PiExponent.NumericalAmpleness

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Filter
open PiExponentSeshadri.Geometry
open scoped BigOperators

variable {X : Scheme.{0}}

theorem exists_nonzero_globalSection_of_cohomologyDimension_pos
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules)
    (hpos : 0 < cohomologyDimension p M 0) :
    ∃ s : GlobalSections X M, s ≠ 0 := by
  let := Module.compHom (cohomology M 0) (baseScalars p)
  have : Nontrivial (cohomology M 0) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨z,hz⟩ := exists_ne (0 : cohomology M 0)
  refine ⟨Ext.homEquiv₀ z, ?_⟩
  intro hs
  apply hz
  have hzero := congrArg (fun s : GlobalSections X M => Ext.mk₀ s) hs
  simpa only [Ext.mk₀_homEquiv₀_apply, Ext.mk₀_zero] using hzero

theorem eulerCharacteristic_eq_zero_sub_one_add_tail
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (d : ℕ) (hd : 1 ≤ d) :
    eulerCharacteristic p d M =
      (cohomologyDimension p M 0 : ℤ) - (cohomologyDimension p M 1 : ℤ) +
        ∑ i ∈ Finset.range (d - 1),
          (-1 : ℤ) ^ (i + 2) * (cohomologyDimension p M (i + 2) : ℤ) := by
  unfold eulerCharacteristic
  rw [show d + 1 = 2 + (d - 1) by omega, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
  simp only [Nat.add_comm 2, sub_eq_add_neg]

theorem eventually_nonzero_globalSection_of_euler_growth
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (F : ℕ → X.Modules)
    (d : ℕ) (hd : 1 ≤ d)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p d (F n)) atTop atTop)
    (hconstant : ∀ i, 2 ≤ i → i ≤ d →
      ∃ c : ℕ, ∀ᶠ n in atTop, cohomologyDimension p (F n) i = c) :
    ∀ᶠ n in atTop, ∃ s : GlobalSections X (F n), s ≠ 0 := by
  classical
  have hh (i : Fin (d - 1)) :
      ∃ c : ℕ, ∀ᶠ n in atTop, cohomologyDimension p (F n) (i.val + 2) = c := by
    apply hconstant (i.val + 2) (by omega) (by have := i.isLt; omega)
  choose c hc using hh
  let C : ℤ := ∑ i : Fin (d - 1), (-1 : ℤ) ^ (i.val + 2) * (c i : ℤ)
  have hall : ∀ᶠ n in atTop,
      ∀ i : Fin (d - 1), cohomologyDimension p (F n) (i.val + 2) = c i :=
    Filter.eventually_all.mpr hc
  have hlarge : ∀ᶠ n in atTop, C < eulerCharacteristic p d (F n) :=
    hgrowth.eventually (eventually_gt_atTop C)
  filter_upwards [hall, hlarge] with n hn hχ
  apply exists_nonzero_globalSection_of_cohomologyDimension_pos p (F n)
  have htail : (∑ i ∈ Finset.range (d - 1),
      (-1 : ℤ) ^ (i + 2) * (cohomologyDimension p (F n) (i + 2) : ℤ)) = C := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn i]
  rw [eulerCharacteristic_eq_zero_sub_one_add_tail p (F n) d hd, htail] at hχ
  have hnonneg : (0 : ℤ) ≤ (cohomologyDimension p (F n) 1 : ℤ) := Int.natCast_nonneg _
  omega

theorem eventually_nonzero_globalSection_of_eventually_stationary
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (F : ℕ → X.Modules)
    (d : ℕ) (hd : 1 ≤ d)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p d (F n)) atTop atTop)
    (hstationary : ∀ i, 2 ≤ i → i ≤ d →
      ∃ N, ∀ n, N ≤ n → cohomologyDimension p (F n) i =
        cohomologyDimension p (F N) i) :
    ∀ᶠ n in atTop, ∃ s : GlobalSections X (F n), s ≠ 0 := by
  apply eventually_nonzero_globalSection_of_euler_growth p F d hd hgrowth
  intro i hi hid
  obtain ⟨N,hN⟩ := hstationary i hi hid
  refine ⟨cohomologyDimension p (F N) i, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN n hn

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveMorphismFinite
section
namespace OAI

noncomputable section
namespace PiExponent.CurveMorphismFinite
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
universe u

attribute [local instance] specializationOrder

theorem isClosed_singleton_of_ne_genericPoint (X : Scheme.{u}) [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (x : X) (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  apply closure_subset_iff_isClosed.mp
  intro y hy
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  by_contra hne
  have hylt : y < x := lt_of_le_of_ne hyx (by simpa using hne)
  have hdim' : Order.krullDim X ≤ 1 := by
    change Order.krullDim (IrreducibleCloseds X) ≤ 1 at hdim
    rwa [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at hdim
  have hyco : Order.coheight y ≤ (1 : ℕ∞) := by
    exact_mod_cast (Order.coheight_le_krullDim y).trans hdim'
  have hxco : Order.coheight x < (1 : ℕ∞) :=
    Order.coheight_le_coe_iff.mp hyco x hylt
  have hxmax : IsMax x := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hxco)
  exact hx hxmax.eq_top

theorem finite_closed_avoiding_genericPoint (X : Scheme.{u}) [IsIntegral X]
    [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hZ : IsClosed Z) (hη : genericPoint X ∉ Z) : Z.Finite := by
  obtain ⟨S, hS, hclosed, hirr, hcover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  rw [hcover]
  apply hS.sUnion
  intro C hC
  obtain ⟨x, hx⟩ := QuasiSober.sober (hirr C hC) (hclosed C hC)
  have hxne : x ≠ genericPoint X := by
    intro heq
    apply hη
    rw [hcover, ← heq]
    exact mem_sUnion.mpr ⟨C, hC, hx.mem⟩
  have hxc := isClosed_singleton_of_ne_genericPoint X hdim x hxne
  have heq : C = {x} := hx.def.symm.trans hxc.closure_eq
  rw [heq]
  exact finite_singleton x

theorem finite_fibers {X Y : Scheme.{u}} [IsIntegral X] [NoetherianSpace X]
    [Nontrivial Y] (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim X ≤ 1) (y : Y) : (f ⁻¹' {y}).Finite := by
  by_cases hy : IsClosed ({y} : Set Y)
  · have hZ : IsClosed (f ⁻¹' {y}) := hy.preimage f.continuous
    apply finite_closed_avoiding_genericPoint X hdim hZ
    intro hη
    have hall : (Set.univ : Set X) ⊆ f ⁻¹' {y} :=
      ((genericPoint_spec X).mem_closed_set_iff hZ).mp hη
    obtain ⟨z, hz⟩ := exists_ne y
    obtain ⟨x, hx⟩ := f.surjective z
    apply hz
    have hh := hall (show x ∈ (Set.univ : Set X) from trivial)
    change f x = y at hh
    exact hx.symm.trans hh
  · apply (finite_singleton (genericPoint X)).subset
    intro x hx
    change f x = y at hx
    by_cases hxe : x = genericPoint X
    · exact hxe
    · exfalso
      apply hy
      have hclosed := f.isClosedMap {x} (isClosed_singleton_of_ne_genericPoint X hdim x hxe)
      simpa only [Set.image_singleton, hx] using hclosed

theorem isFinite_of_proper_dominant {X Y : Scheme.{u}} [IsIntegral X] [NoetherianSpace X]
    [Nontrivial Y] (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim X ≤ 1) : IsFinite f := by
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f (finite_fibers f hdim)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end PiExponent.CurveMorphismFinite

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.NefAmple
section
namespace OAI

open Set
open scoped Pointwise

namespace PiExponent.NefAmple

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

def nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) : ConvexCone ℝ E where
  carrier := {x | ∀ i, 0 ≤ degree i x}
  smul_mem' := by
    intro c hc x hx i
    simpa only [map_smul, smul_eq_mul] using mul_nonneg hc.le (hx i)
  add_mem' := by
    intro x hx y hy i
    simpa only [map_add] using add_nonneg (hx i) (hy i)

omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
@[simp] theorem mem_nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) (x : E) :
    x ∈ nonnegativeCone degree ↔ ∀ i, 0 ≤ degree i x := Iff.rfl

omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
theorem isClosed_nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) :
    IsClosed (nonnegativeCone degree : Set E) := by
  have heq : (nonnegativeCone degree : Set E) = ⋂ i, {x | 0 ≤ degree i x} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (degree i).continuous)

omit [IsTopologicalAddGroup E] in

theorem pos_smul_mem_interior (C : ConvexCone ℝ E) {x : E}
    (hx : x ∈ interior (C : Set E)) {c : ℝ} (hc : 0 < c) :
    c • x ∈ interior (C : Set E) := by
  have hs : c • (C : Set E) ⊆ (C : Set E) := by
    rintro _ ⟨y, hy, rfl⟩
    exact C.smul_mem hc hy
  apply interior_mono hs
  rw [interior_smul₀ hc.ne']
  exact smul_mem_smul_set hx

omit [ContinuousConstSMul ℝ E] in

theorem add_mem_interior (C : ConvexCone ℝ E) {x y : E}
    (hx : x ∈ C) (hy : y ∈ interior (C : Set E)) :
    x + y ∈ interior (C : Set E) := by
  have hm : x + y ∈ (C : Set E) + interior (C : Set E) := add_mem_add hx hy
  have hi : x + y ∈ interior ((C : Set E) + (C : Set E)) :=
    subset_interior_add_right hm
  apply interior_mono (s := (C : Set E) + (C : Set E)) ?_ hi
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact C.add_mem ha hb

theorem positive_combination_mem_interior (C : ConvexCone ℝ E) {x y : E}
    (hx : x ∈ C) (hy : y ∈ interior (C : Set E)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    a • x + b • y ∈ interior (C : Set E) :=
  add_mem_interior C (C.smul_mem ha hx) (pos_smul_mem_interior C hy hb)

theorem combination_denominator_pos {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ) :
    0 < a * (1 + σ) - 1 := by
  have hp : 0 < a * σ := mul_pos (zero_lt_one.trans ha) hσ
  nlinarith

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in

theorem interpolation_divisor_identity (A F : E) {a σ : ℝ}
    (ha : 1 < a) (hσ : 0 < σ) :
    ((a - 1) / (a * (1 + σ) - 1)) • (A - (1 + σ) • F) +
      (σ / (a * (1 + σ) - 1)) • (a • A - F) = A - F := by
  have hd : a * (1 + σ) - 1 ≠ 0 := (combination_denominator_pos ha hσ).ne'
  have hA : (a - 1) / (a * (1 + σ) - 1) +
      σ / (a * (1 + σ) - 1) * a = 1 := by field_simp; ring
  have hF : ((a - 1) / (a * (1 + σ) - 1)) * (1 + σ) +
      σ / (a * (1 + σ) - 1) = 1 := by field_simp; ring
  calc
    _ = ((a - 1) / (a * (1 + σ) - 1) + σ / (a * (1 + σ) - 1) * a) • A -
        (((a - 1) / (a * (1 + σ) - 1)) * (1 + σ) + σ / (a * (1 + σ) - 1)) • F := by
          simp only [smul_sub, smul_smul]
          rw [add_smul, add_smul]
          abel
    _ = A - F := by rw [hA, hF, one_smul, one_smul]

theorem interpolation_divisor_mem_interior (C : ConvexCone ℝ E) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : A - (1 + σ) • F ∈ C)
    (hin : a • A - F ∈ interior (C : Set E)) :
    A - F ∈ interior (C : Set E) := by
  have hd := combination_denominator_pos ha hσ
  rw [← interpolation_divisor_identity A F ha hσ]
  exact positive_combination_mem_interior C hne hin
    (div_pos (sub_pos.mpr ha) hd) (div_pos hσ hd)

omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in

theorem interpolation_degree_margin (degree : E →L[ℝ] ℝ) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : 0 ≤ degree (A - (1 + σ) • F)) :
    (σ / (a * (1 + σ) - 1)) * degree (a • A - F) ≤ degree (A - F) := by
  have hcoef : 0 < (a - 1) / (a * (1 + σ) - 1) :=
    div_pos (sub_pos.mpr ha) (combination_denominator_pos ha hσ)
  have he := congrArg degree (interpolation_divisor_identity A F ha hσ)
  simp only [map_add, map_smul, smul_eq_mul] at he
  have hn := mul_nonneg hcoef.le hne
  linarith

omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in

theorem interpolation_degree_pos (degree : E →L[ℝ] ℝ) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : 0 ≤ degree (A - (1 + σ) • F))
    (hpos : 0 < degree (a • A - F)) : 0 < degree (A - F) :=
  (mul_pos (div_pos hσ (combination_denominator_pos ha hσ)) hpos).trans_le
    (interpolation_degree_margin degree A F ha hσ hne)

end PiExponent.NefAmple

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveParameterFinite
section
namespace OAI

namespace PiExponent.CurveParameterFinite

theorem finiteDimensional_adjoin_singleton
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.EssFiniteType F E] (htrdeg : Algebra.trdeg F E ≤ 1)
    {g : E} (hg : Transcendental F g) :
    FiniteDimensional (IntermediateField.adjoin F {g}) E := by
  have hind : AlgebraicIndependent F (fun z : ({g} : Set E) => (z : E)) := by
    rw [algebraicIndependent_singleton_iff ⟨g, rfl⟩]
    exact hg
  have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using htrdeg)
  have hrange : Set.range (fun z : ({g} : Set E) => (z : E)) = {g} :=
    Subtype.range_coe
  let : Algebra.IsAlgebraic (IntermediateField.adjoin F {g}) E := by
    have ha := hb.isAlgebraic_field
    rw [hrange] at ha
    exact ha
  let : Algebra.EssFiniteType (IntermediateField.adjoin F {g}) E :=
    Algebra.EssFiniteType.of_comp F (IntermediateField.adjoin F {g}) E
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem finite_over_every_parameter
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.EssFiniteType F E] (htrdeg : Algebra.trdeg F E = 1) :
    ∀ g : E, Transcendental F g →
      FiniteDimensional (IntermediateField.adjoin F {g}) E :=
  fun _ hg => finiteDimensional_adjoin_singleton F E htrdeg.le hg

end PiExponent.CurveParameterFinite

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveZeroPole
section
namespace OAI

noncomputable section
open scoped BigOperators Polynomial nonZeroDivisors

namespace PiExponent.CurveZeroPole

def fiberDegree {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Algebra.QuasiFinite R S] (p : Ideal R) : ℕ :=
  let := (Algebra.QuasiFinite.finite_primesOver (R := R) (S := S) p).fintype
  ∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R

theorem fiberDegree_eq_rank {R : Type*} [CommRing R] [IsDomain R]
    (S : Type*) [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] :
    fiberDegree S p = Module.finrank R S := by
  let := (Algebra.QuasiFinite.finite_primesOver (R := R) (S := S) p).fintype
  exact Ideal.sum_ramification_inertia_eq_finrank p S

theorem fiberDegree_eq_fractionField_rank
    (R K S L : Type*) [CommRing R] [IsDomain R] [Field K]
    [CommRing S] [Field L] [Algebra R S] [Algebra K L]
    [Algebra R K] [Algebra S L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    [IsFractionRing R K] [IsFractionRing S L]
    [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] :
    fiberDegree S p = Module.finrank K L := by
  rw [fiberDegree_eq_rank, IsFractionRing.finrank_eq R K S L]

theorem functionField_fiberDegree
    (F E : Type*) [Field F] [Field E]
    [Algebra F[X] E] [Algebra (RatFunc F) E]
    [IsScalarTower F[X] (RatFunc F) E]
    [FunctionField F E] [Algebra.IsSeparable (RatFunc F) E]
    (p : Ideal F[X]) [p.IsPrime] :
    fiberDegree (FunctionField.ringOfIntegers F E) p =
      Module.finrank (RatFunc F) E := by
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  exact fiberDegree_eq_fractionField_rank F[X] (RatFunc F)
    (FunctionField.ringOfIntegers F E) E p

theorem adjoin_inverse_eq {F E : Type*} [Field F] [Field E] [Algebra F E] (f : E) :
    IntermediateField.adjoin F {f⁻¹} = IntermediateField.adjoin F {f} := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.subset_adjoin F {f} (by simp)))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa using IntermediateField.inv_mem (IntermediateField.adjoin F {f⁻¹})
      (show f⁻¹ ∈ IntermediateField.adjoin F {f⁻¹} from
        IntermediateField.subset_adjoin F {f⁻¹} (Set.mem_singleton _))

theorem parameter_inverse_degree_eq
    {F E : Type*} [Field F] [Field E] [Algebra F E] (f : E) :
    Module.finrank (IntermediateField.adjoin F {f⁻¹}) E =
      Module.finrank (IntermediateField.adjoin F {f}) E := by
  rw [adjoin_inverse_eq]

def parameterEmbedding {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : RatFunc F →ₐ[F] E :=
  (IntermediateField.val (IntermediateField.adjoin F {f})).comp
    (RatFunc.algEquivOfTranscendental f hf).toAlgHom

@[simp] theorem parameterEmbedding_X {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : parameterEmbedding f hf RatFunc.X = f := by
  simp [parameterEmbedding]

abbrev parameterAlgebra {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Algebra (RatFunc F) E :=
  (parameterEmbedding f hf).toRingHom.toAlgebra

theorem parameter_finrank {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    let := parameterAlgebra f hf
    Module.finrank (RatFunc F) E = Module.finrank (IntermediateField.adjoin F {f}) E := by
  let := parameterAlgebra f hf
  apply Algebra.finrank_eq_of_equiv_equiv
    (RatFunc.algEquivOfTranscendental f hf).toRingEquiv (RingEquiv.refl E)
  rfl

theorem parameter_finite {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    let := parameterAlgebra f hf
    FiniteDimensional (RatFunc F) E := by
  let := parameterAlgebra f hf
  let e := RatFunc.algEquivOfTranscendental f hf
  let b := Module.finBasis (IntermediateField.adjoin F {f}) E
  apply (b.mapCoeffs e.symm.toRingEquiv ?_).finiteDimensional_of_finite
  intro c x
  change (↑(e (e.symm c)) : E) * x = (c : E) * x
  rw [e.apply_symm_apply]

abbrev parameterPolynomialAlgebra {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Algebra F[X] E :=
  ((parameterEmbedding f hf).toRingHom.comp (algebraMap F[X] (RatFunc F))).toAlgebra

theorem parameter_scalarTower {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    let := parameterAlgebra f hf
    let := parameterPolynomialAlgebra f hf
    IsScalarTower F[X] (RatFunc F) E := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rfl

def zeroPrime (F : Type*) [Field F] : Ideal F[X] :=
  RingHom.ker Polynomial.constantCoeff

instance zeroPrime_isPrime (F : Type*) [Field F] : (zeroPrime F).IsPrime :=
  RingHom.ker_isPrime Polynomial.constantCoeff

theorem zeroPrime_eq_span_X (F : Type*) [Field F] :
    zeroPrime F = Ideal.span {Polynomial.X} := Polynomial.ker_constantCoeff

def parameterFiberDegree {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] : ℕ :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  fiberDegree (FunctionField.ringOfIntegers F E) (zeroPrime F)

theorem parameterFiberDegree_eq {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    parameterFiberDegree f hf = Module.finrank (IntermediateField.adjoin F {f}) E := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  change fiberDegree (FunctionField.ringOfIntegers F E) (zeroPrime F) = _
  rw [functionField_fiberDegree]
  exact parameter_finrank f hf

theorem transcendental_inverse {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Transcendental F f⁻¹ := by
  simpa only [Transcendental, IsAlgebraic.inv_iff] using hf

theorem zero_infinity_fiberDegree_eq
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    parameterFiberDegree f hf = parameterFiberDegree f⁻¹ (transcendental_inverse f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  rw [parameterFiberDegree_eq, parameterFiberDegree_eq, parameter_inverse_degree_eq]

theorem constantCoeff_surjective (F : Type*) [Field F] :
    Function.Surjective (Polynomial.constantCoeff : F[X] →+* F) := by
  intro x
  exact ⟨Polynomial.C x, by simp⟩

instance zeroPrime_isMaximal (F : Type*) [Field F] : (zeroPrime F).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective Polynomial.constantCoeff (constantCoeff_surjective F)

def zeroPrimeQuotientEquiv (F : Type*) [Field F] : (F[X] ⧸ zeroPrime F) ≃+* F :=
  RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective F)

theorem zeroFiber_inertiaDeg_eq_one (F S : Type*) [Field F] [IsAlgClosed F]
    [CommRing S] [Algebra F[X] S] [Module.Finite F[X] S]
    (q : Ideal S) [q.IsPrime] [q.LiesOver (zeroPrime F)] :
    q.inertiaDeg F[X] = 1 := by
  have : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q (zeroPrime F)
  let : Field (F[X] ⧸ zeroPrime F) := Ideal.Quotient.field _
  let : Field (S ⧸ q) := Ideal.Quotient.field _
  let : IsAlgClosed (F[X] ⧸ zeroPrime F) :=
    IsAlgClosed.of_ringEquiv F _ (zeroPrimeQuotientEquiv F).symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal (zeroPrime F) q]
  apply Module.finrank_of_bijective_algebraMap
  apply IsAlgClosed.algebraMap_bijective_of_isIntegral

def zeroFiberLength (F S : Type*) [Field F] [CommRing S]
    [Algebra F[X] S] [Module.Finite F[X] S] : ℕ :=
  let := (Algebra.QuasiFinite.finite_primesOver (R := F[X]) (S := S) (zeroPrime F)).fintype
  ∑ q : (zeroPrime F).primesOver S,
    (Module.length (Localization.AtPrime q.1)
      ((Localization.AtPrime q.1) ⧸
        Ideal.span {algebraMap F[X] (Localization.AtPrime q.1) Polynomial.X})).toNat

theorem zeroFiberLength_eq_fiberDegree (F S : Type*) [Field F] [IsAlgClosed F]
    [CommRing S] [Algebra F[X] S] [Module.Finite F[X] S] :
    zeroFiberLength F S = fiberDegree S (zeroPrime F) := by
  unfold zeroFiberLength fiberDegree
  apply Finset.sum_congr rfl
  intro q _
  rw [zeroFiber_inertiaDeg_eq_one F S q.1, mul_one,
    Ideal.ramificationIdx_eq (zeroPrime F) q.1]
  have hm : (zeroPrime F).map (algebraMap F[X] (Localization.AtPrime q.1)) =
      Ideal.span {algebraMap F[X] (Localization.AtPrime q.1) Polynomial.X} := by
    calc
      _ = (Ideal.span {Polynomial.X}).map
          (algebraMap F[X] (Localization.AtPrime q.1)) :=
        congrArg (Ideal.map (algebraMap F[X] (Localization.AtPrime q.1))) (zeroPrime_eq_span_X F)
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun I : Ideal (Localization.AtPrime q.1) =>
    (Module.length (Localization.AtPrime q.1) ((Localization.AtPrime q.1) ⧸ I)).toNat) hm.symm

def parameterZeroLength {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] : ℕ :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  zeroFiberLength F (FunctionField.ringOfIntegers F E)

theorem parameterZeroLength_eq_degree
    {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    parameterZeroLength f hf = Module.finrank (IntermediateField.adjoin F {f}) E := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  change zeroFiberLength F (FunctionField.ringOfIntegers F E) = _
  rw [zeroFiberLength_eq_fiberDegree]
  exact parameterFiberDegree_eq f hf

theorem zero_pole_length_eq
    {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    parameterZeroLength f hf = parameterZeroLength f⁻¹ (transcendental_inverse f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  rw [parameterZeroLength_eq_degree, parameterZeroLength_eq_degree, parameter_inverse_degree_eq]

def primeFieldValuation (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) : AddValuation E (WithTop ℤ) :=
  let A := Localization.AtPrime q.asIdeal
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.asIdeal.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
  CurveLocalOrder.fractionAddValuation A E

theorem primeFieldValuation_algebraMap
    (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) (a : S) (ha : a ≠ 0) :
    primeFieldValuation S E q (algebraMap S E a) =
      CurveLocalOrder.enatToIntegerOrder
        (Module.length (Localization.AtPrime q.asIdeal)
          ((Localization.AtPrime q.asIdeal) ⧸
            Ideal.span {algebraMap S (Localization.AtPrime q.asIdeal) a})) := by
  let A := Localization.AtPrime q.asIdeal
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.asIdeal.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
  change CurveLocalOrder.fractionAddValuation A E (algebraMap S E a) = _
  rw [IsScalarTower.algebraMap_apply S A E]
  apply CurveLocalOrder.fraction_order_eq_principal_colength
  exact (map_ne_zero_iff _ (IsLocalization.injective A
    q.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha

theorem primeField_integerOrder_algebraMap
    (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) (a : S) (ha : a ≠ 0) :
    WeightedCurveDegree.integerOrder (primeFieldValuation S E q)
      (Units.mk0 (algebraMap S E a) ((map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr ha)) =
      ((Module.length (Localization.AtPrime q.asIdeal)
        ((Localization.AtPrime q.asIdeal) ⧸
          Ideal.span {algebraMap S (Localization.AtPrime q.asIdeal) a})).toNat : ℤ) := by
  let A := Localization.AtPrime q.asIdeal
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
  have ha' : algebraMap S A a ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective A
      q.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha
  apply WithTop.coe_injective
  rw [WeightedCurveDegree.coe_integerOrder]
  change primeFieldValuation S E q (algebraMap S E a) = _
  rw [primeFieldValuation_algebraMap S E q a ha]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (CurveLocalOrder.principal_colength_ne_top ha')
  change CurveLocalOrder.enatToIntegerOrder
    (Module.length A (A ⧸ Ideal.span {algebraMap S A a})) = _
  rw [← hn]
  simp

theorem zeroPrime_ne_bot (F : Type*) [Field F] : zeroPrime F ≠ ⊥ := by
  intro h
  have hx : Polynomial.X ∈ zeroPrime F := by
    change Polynomial.constantCoeff Polynomial.X = (0 : F)
    simp
  rw [h, Ideal.mem_bot] at hx
  exact Polynomial.X_ne_zero hx

def zeroFiberHeightOne (F S : Type*) [Field F] [CommRing S] [IsDomain S]
    [Algebra F[X] S] [FaithfulSMul F[X] S]
    (q : (zeroPrime F).primesOver S) : IsDedekindDomain.HeightOneSpectrum S :=
  ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot F) q.2⟩

theorem baseParameter_nonzero (F S E : Type*) [Field F] [CommRing S] [IsDomain S]
    [Field E] [Algebra F[X] S] [FaithfulSMul F[X] S]
    [Algebra S E] [IsFractionRing S E] [Algebra F[X] E] [IsScalarTower F[X] S E] :
    algebraMap F[X] E Polynomial.X ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply F[X] S E]
  exact (map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] S)).mpr Polynomial.X_ne_zero)

def zeroFiberIntegerOrderSum (F S E : Type*) [Field F] [CommRing S]
    [IsDedekindDomain S] [Field E] [Algebra F[X] S] [FaithfulSMul F[X] S]
    [Module.Finite F[X] S] [Algebra S E] [IsFractionRing S E]
    [Algebra F[X] E] [IsScalarTower F[X] S E] : ℤ :=
  let := (Algebra.QuasiFinite.finite_primesOver (R := F[X]) (S := S) (zeroPrime F)).fintype
  ∑ q : (zeroPrime F).primesOver S,
    WeightedCurveDegree.integerOrder (primeFieldValuation S E (zeroFiberHeightOne F S q))
      (Units.mk0 (algebraMap F[X] E Polynomial.X) (baseParameter_nonzero F S E))

theorem zeroFiberIntegerOrderSum_eq_length (F S E : Type*) [Field F] [CommRing S]
    [IsDedekindDomain S] [Field E] [Algebra F[X] S] [FaithfulSMul F[X] S]
    [Module.Finite F[X] S] [Algebra S E] [IsFractionRing S E]
    [Algebra F[X] E] [IsScalarTower F[X] S E] :
    zeroFiberIntegerOrderSum F S E = (zeroFiberLength F S : ℤ) := by
  unfold zeroFiberIntegerOrderSum zeroFiberLength
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hx : algebraMap F[X] S Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] S)).mpr Polynomial.X_ne_zero
  have he := primeField_integerOrder_algebraMap S E
    (zeroFiberHeightOne F S q) (algebraMap F[X] S Polynomial.X) hx
  calc
    _ = WeightedCurveDegree.integerOrder
        (primeFieldValuation S E (zeroFiberHeightOne F S q))
        (Units.mk0 (algebraMap S E (algebraMap F[X] S Polynomial.X))
          ((map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr hx)) := by
      congr 1
      ext
      exact IsScalarTower.algebraMap_apply F[X] S E Polynomial.X
    _ = _ := he
    _ = _ := by
      let A := Localization.AtPrime q.1
      have hi : Ideal.span {algebraMap S A (algebraMap F[X] S Polynomial.X)} =
          Ideal.span {algebraMap F[X] A Polynomial.X} :=
        congrArg (fun z : A => Ideal.span {z})
          (IsScalarTower.algebraMap_apply F[X] S A Polynomial.X).symm
      exact congrArg (fun I : Ideal A => ((Module.length A (A ⧸ I)).toNat : ℤ)) hi

def parameterZeroOrder {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] : ℤ :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  zeroFiberIntegerOrderSum F (FunctionField.ringOfIntegers F E) E

theorem parameterZeroOrder_eq_length
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    parameterZeroOrder f hf = (parameterZeroLength f hf : ℤ) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  exact zeroFiberIntegerOrderSum_eq_length F (FunctionField.ringOfIntegers F E) E

theorem zero_pole_order_eq
    {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    parameterZeroOrder f hf = parameterZeroOrder f⁻¹ (transcendental_inverse f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  rw [parameterZeroOrder_eq_length, parameterZeroOrder_eq_length, zero_pole_length_eq]

abbrev parameterChart {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Type _ :=
  let := parameterPolynomialAlgebra f hf
  FunctionField.ringOfIntegers F E

abbrev parameterZeroPlaces {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Type _ :=
  let := parameterPolynomialAlgebra f hf
  (zeroPrime F).primesOver (parameterChart f hf)

abbrev parameterZeroPlacesFintype
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    Fintype (parameterZeroPlaces f hf) :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  (Algebra.QuasiFinite.finite_primesOver
    (R := F[X]) (S := FunctionField.ringOfIntegers F E) (zeroPrime F)).fintype

def parameterPlaceValuation
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : parameterZeroPlaces f hf) : AddValuation E (WithTop ℤ) :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  primeFieldValuation (parameterChart f hf) E
    (zeroFiberHeightOne F (parameterChart f hf) q)

theorem parameterPolynomialAlgebra_map
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : F[X]) :
    letI := parameterPolynomialAlgebra f hf
    algebraMap F[X] E p = Polynomial.aeval f p := by
  let := parameterPolynomialAlgebra f hf
  change parameterEmbedding f hf (algebraMap F[X] (RatFunc F) p) = Polynomial.aeval f p
  change (↑(RatFunc.algEquivOfTranscendental f hf (algebraMap F[X] (RatFunc F) p)) : E) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  exact IntermediateField.AdjoinSimple.coe_aeval_gen_apply F f p

theorem parameterZeroOrder_eq_sum
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI := parameterZeroPlacesFintype f hf
    parameterZeroOrder f hf =
      ∑ q : parameterZeroPlaces f hf,
        WeightedCurveDegree.integerOrder (parameterPlaceValuation f hf q)
          (Units.mk0 f hf.ne_zero) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  dsimp only [parameterZeroOrder, zeroFiberIntegerOrderSum, parameterPlaceValuation]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  ext
  change parameterEmbedding f hf RatFunc.X = f
  exact parameterEmbedding_X f hf

theorem sum_zero_and_pole_orders_eq_zero
    {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    letI := parameterZeroPlacesFintype f hf
    letI := parameterZeroPlacesFintype f⁻¹ (transcendental_inverse f hf)
    (∑ q : parameterZeroPlaces f hf,
      WeightedCurveDegree.integerOrder (parameterPlaceValuation f hf q)
        (Units.mk0 f hf.ne_zero)) +
    (∑ q : parameterZeroPlaces f⁻¹ (transcendental_inverse f hf),
      WeightedCurveDegree.integerOrder
        (parameterPlaceValuation f⁻¹ (transcendental_inverse f hf) q)
        (Units.mk0 f hf.ne_zero)) = 0 := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let := parameterZeroPlacesFintype f hf
  let := parameterZeroPlacesFintype f⁻¹ (transcendental_inverse f hf)
  have hinv : (Units.mk0 f hf.ne_zero : Eˣ) =
      (Units.mk0 f⁻¹ (transcendental_inverse f hf).ne_zero)⁻¹ := by
    ext
    simp
  have hi : (∑ q : parameterZeroPlaces f⁻¹ (transcendental_inverse f hf),
      WeightedCurveDegree.integerOrder
        (parameterPlaceValuation f⁻¹ (transcendental_inverse f hf) q)
        (Units.mk0 f hf.ne_zero)) = -parameterZeroOrder f⁻¹ (transcendental_inverse f hf) := by
    rw [parameterZeroOrder_eq_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [hinv, WeightedCurveDegree.integerOrder_inv]
  rw [← parameterZeroOrder_eq_sum, hi, zero_pole_order_eq]
  exact add_neg_cancel _

end PiExponent.CurveZeroPole

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.DVRValuationUnique
section
namespace OAI

noncomputable section
open scoped nonZeroDivisors
open PiExponent.WeightedCurveDegree PiExponent.CurveLocalOrder

namespace PiExponent.DVRValuationUnique

variable {A E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field E] [Algebra A E] [IsFractionRing A E]

def localFieldUnit (a : A) (ha : a ≠ 0) : Eˣ :=
  Units.mk0 (algebraMap A E a) ((map_ne_zero_iff _ (IsFractionRing.injective A E)).mpr ha)

omit [IsDomain A] [IsDiscreteValuationRing A] in
@[simp] theorem localFieldUnit_val (a : A) (ha : a ≠ 0) :
    ((localFieldUnit (E := E) a ha : Eˣ) : E) = algebraMap A E a := rfl

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A E] in
theorem integerOrder_unit_eq_zero
    (v : AddValuation E (WithTop ℤ))
    (hregular : ∀ a : A, 0 ≤ v (algebraMap A E a)) (u : Aˣ) :
    integerOrder v (Units.map (algebraMap A E) u) = 0 := by
  have hpos : 0 ≤ integerOrder v (Units.map (algebraMap A E) u) := by
    apply WithTop.coe_le_coe.mp
    simpa using hregular (u : A)
  have hneg : 0 ≤ integerOrder v (Units.map (algebraMap A E) u⁻¹) := by
    apply WithTop.coe_le_coe.mp
    simpa using hregular (u⁻¹ : Aˣ)
  simp only [map_inv, integerOrder_inv] at hneg
  omega

theorem exists_order_eq_uniformizer_multiple
    (v : AddValuation E (WithTop ℤ))
    (hregular : ∀ a : A, 0 ≤ v (algebraMap A E a))
    {π : A} (hπ : Irreducible π) (a : A) (ha : a ≠ 0) :
    ∃ n : ℕ, integerOrder v (localFieldUnit (E := E) a ha) =
      (n : ℤ) * integerOrder v (localFieldUnit (E := E) π hπ.ne_zero) ∧
      IsDiscreteValuationRing.addVal A a = n := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  refine ⟨n, ?_, IsDiscreteValuationRing.addVal_def' u hπ n⟩
  have he : localFieldUnit (E := E) ((u : A) * π ^ n) ha =
      Units.map (algebraMap A E) u * localFieldUnit (E := E) π hπ.ne_zero ^ n := by
    ext
    simp [localFieldUnit, map_mul, map_pow]
  rw [he, integerOrder_mul, integerOrder_pow, integerOrder_unit_eq_zero v hregular]
  simp

theorem uniformizer_order_dvd
    (v : AddValuation E (WithTop ℤ))
    (hregular : ∀ a : A, 0 ≤ v (algebraMap A E a))
    {π : A} (hπ : Irreducible π) (z : Eˣ) :
    integerOrder v (localFieldUnit (E := E) π hπ.ne_zero) ∣ integerOrder v z := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A (z : E)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro ha
    apply z.ne_zero
    rw [← hab, ha, map_zero, zero_div]
  have hz : z = localFieldUnit (E := E) a ha0 / localFieldUnit (E := E) b hb0 := by
    ext
    simpa only [Units.val_div_eq_div_val, localFieldUnit_val] using hab.symm
  obtain ⟨m, hm, _⟩ := exists_order_eq_uniformizer_multiple v hregular hπ a ha0
  obtain ⟨n, hn, _⟩ := exists_order_eq_uniformizer_multiple v hregular hπ b hb0
  rw [hz, integerOrder_div, hm, hn]
  exact ⟨(m : ℤ) - n, by ring⟩

theorem eq_fractionAddValuation
    (v : AddValuation E (WithTop ℤ))
    (hregular : ∀ a : A, 0 ≤ v (algebraMap A E a))
    (hcenter : ∀ a ∈ IsLocalRing.maximalIdeal A, a ≠ 0 → 0 < v (algebraMap A E a))
    (hnormalized : ∃ z : Eˣ, integerOrder v z = 1) :
    v = fractionAddValuation A E := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπmem : π ∈ IsLocalRing.maximalIdeal A := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton π)
  have hpos : 0 < integerOrder v (localFieldUnit (E := E) π hπ.ne_zero) := by
    apply WithTop.coe_lt_coe.mp
    simpa using hcenter π hπmem hπ.ne_zero
  have hone : integerOrder v (localFieldUnit (E := E) π hπ.ne_zero) = 1 := by
    obtain ⟨z, hz⟩ := hnormalized
    apply Int.eq_one_of_dvd_one hpos.le
    rw [← hz]
    exact uniformizer_order_dvd v hregular hπ z
  have hlocal (a : A) : v (algebraMap A E a) = localAddValuation A a := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨n, hn, hcanonical⟩ := exists_order_eq_uniformizer_multiple v hregular hπ a ha
    rw [hone, mul_one] at hn
    rw [localAddValuation_apply, hcanonical, enatToIntegerOrder_natCast]
    rw [← localFieldUnit_val a ha, ← coe_integerOrder, hn]
    rfl
  ext x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
  rw [AddValuation.map_div, AddValuation.map_div, hlocal, hlocal,
    fractionAddValuation_algebraMap, fractionAddValuation_algebraMap]

theorem fractionAddValuation_normalized :
    ∃ z : Eˣ, integerOrder (fractionAddValuation A E) z = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  refine ⟨localFieldUnit (E := E) π hπ.ne_zero, ?_⟩
  apply WithTop.coe_injective
  rw [coe_integerOrder, localFieldUnit_val, fractionAddValuation_algebraMap,
    localAddValuation_apply, IsDiscreteValuationRing.addVal_uniformizer hπ]
  rfl

end PiExponent.DVRValuationUnique

end

end OAI
end
