-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import OAI.Cluster.B004
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Data.Nat.Init
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Regular.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Normed.Group.Rat
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Tactic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.Minimal
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.PrincipalIdealDomain

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionLength
section
namespace OAI

namespace PiExponentJets.W28.LocalIntersection

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

theorem finite_length_kernel_eq_cokernel
    (u : M →ₗ[A] M) (hfin : IsFiniteLength A M) :
    Module.length A (LinearMap.ker u) =
      Module.length A (M ⧸ LinearMap.range u) := by
  have hk := Module.length_eq_add_of_exact (LinearMap.ker u).subtype
    (LinearMap.ker u).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [u.quotKerEquivRange.length_eq] at hk
  have hr := Module.length_eq_add_of_exact (LinearMap.range u).subtype
    (LinearMap.range u).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hfiniteRange : Module.length A (LinearMap.range u) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (hfin.of_injective (Submodule.subtype_injective (LinearMap.range u)))
  apply ENat.add_left_injective_of_ne_top hfiniteRange
  calc
    Module.length A (LinearMap.ker u) + Module.length A (LinearMap.range u) =
        Module.length A M := hk.symm
    _ = Module.length A (M ⧸ LinearMap.range u) +
        Module.length A (LinearMap.range u) := hr.trans (add_comm _ _)

def quotientMul (I : Ideal A) (x : A) : (A ⧸ I) →ₗ[A] (A ⧸ I) :=
  x • LinearMap.id

@[simp] theorem quotientMul_apply (I : Ideal A) (x : A) (y : A ⧸ I) :
    quotientMul I x y = x • y := rfl

@[simp] theorem quotientMul_mk (I : Ideal A) (x a : A) :
    quotientMul I x (I.mkQ a) = I.mkQ (a * x) := by
  change x • I.mkQ a = I.mkQ (a * x)
  calc
    x • I.mkQ a = I.mkQ (x • a) := (I.mkQ.map_smul x a).symm
    _ = I.mkQ (a * x) := by rw [smul_eq_mul, mul_comm]

theorem quotientMul_kernel (I : Ideal A) (x : A) :
    LinearMap.ker (quotientMul I x) = Submodule.map I.mkQ (I.colon {x}) := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := I.mkQ_surjective y
    have ha : a * x ∈ I := by
      have hz : quotientMul I x (I.mkQ a) = 0 := hy
      rw [quotientMul_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact hz
    refine ⟨a, ?_, rfl⟩
    change a ∈ I.colon {x}
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using ha
  · rintro ⟨a, ha, rfl⟩
    change a ∈ I.colon {x} at ha
    change quotientMul I x (I.mkQ a) = 0
    rw [quotientMul_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using ha

noncomputable def colonQuotientEquivKernel (I : Ideal A) (x : A) :
    ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≃ₗ[A]
      LinearMap.ker (quotientMul I x) :=
  (W22.subquotientEquivImage I (I.colon {x})).trans
    (LinearEquiv.ofEq _ _ (quotientMul_kernel I x).symm)

theorem quotientMul_range (I : Ideal A) (x : A) :
    LinearMap.range (quotientMul I x) = Submodule.map I.mkQ (Ideal.span {x}) := by
  have hcomp : (quotientMul I x).comp I.mkQ =
      I.mkQ.comp (LinearMap.toSpanSingleton A A x) := by
    apply LinearMap.ext
    intro a
    change quotientMul I x (I.mkQ a) = I.mkQ (a * x)
    exact quotientMul_mk I x a
  have hr := congrArg LinearMap.range hcomp
  simpa only [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top,
    LinearMap.range_toSpanSingleton] using hr

noncomputable def cokernelEquivCut (I : Ideal A) (x : A) :
    ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) ≃ₗ[A]
      A ⧸ (I ⊔ Ideal.span {x}) :=
  (Submodule.quotEquivOfEq _ _ (quotientMul_range I x)).trans
    (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {x}))

theorem kernel_length_eq_colon (I : Ideal A) (x : A) :
    Module.length A (LinearMap.ker (quotientMul I x)) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) :=
  (colonQuotientEquivKernel I x).length_eq.symm

theorem cokernel_length_eq_cut (I : Ideal A) (x : A) :
    Module.length A ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) =
      Module.length A (A ⧸ (I ⊔ Ideal.span {x})) :=
  (cokernelEquivCut I x).length_eq

theorem finite_length_cut_eq_colon (I : Ideal A) (x : A)
    (hfin : IsFiniteLength A (A ⧸ I)) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) := by
  rw [← cokernel_length_eq_cut, ← kernel_length_eq_colon]
  exact (finite_length_kernel_eq_cokernel (quotientMul I x) hfin).symm

theorem regular_colon_length_zero (I : Ideal A) (x : A)
    (hregular : Function.Injective (quotientMul I x)) :
    Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) = 0 := by
  rw [← kernel_length_eq_colon, LinearMap.ker_eq_bot.mpr hregular]
  exact Module.length_bot

end PiExponentJets.W28.LocalIntersection

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.FiniteFreeExtTransfer
section
namespace OAI

noncomputable section
universe w v u

namespace PiExponentSiegelAux.W31
open Module
open CategoryTheory CategoryTheory.Abelian
open scoped BigOperators

section General
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem ext_subsingleton_of_finite_identity_factorization
    {ι : Type*} [Fintype ι] (X F G : C) (n : ℕ)
    (p : ι → (F ⟶ G)) (j : ι → (G ⟶ F))
    (htotal : (∑ i, p i ≫ j i) = 𝟙 F)
    (h : Subsingleton (Ext X G n)) : Subsingleton (Ext X F n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  have he : (∑ i, (e.comp (Ext.mk₀ (p i)) (add_zero n)).comp
      (Ext.mk₀ (j i)) (add_zero n)) = e := by
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      ← Ext.comp_sum, ← Ext.mk₀_sum, htotal, Ext.comp_mk₀_id]
  calc
    e = _ := he.symm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [h.elim (e.comp (Ext.mk₀ (p i)) (add_zero n)) 0, Ext.zero_comp]

end General

variable {R : Type u} [CommRing R]
variable {F : Type u} [AddCommGroup F] [Module R F]

theorem ext_subsingleton_of_finite_basis {ι : Type*} [Fintype ι]
    (b : Basis ι R F) (X : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext X (ModuleCat.of R R) n)) :
    Subsingleton (Ext X (ModuleCat.of R F) n) := by
  apply ext_subsingleton_of_finite_identity_factorization X (ModuleCat.of R F)
    (ModuleCat.of R R) n
    (fun i => ModuleCat.ofHom (b.coord i))
    (fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton R F (b i))) ?_ h
  apply ModuleCat.hom_ext
  ext x
  simpa only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, Basis.coord_apply, LinearMap.id_apply] using
    b.sum_repr x

theorem ext_subsingleton_of_finite_free [Module.Free R F] [Module.Finite R F]
    (X : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext X (ModuleCat.of R R) n)) :
    Subsingleton (Ext X (ModuleCat.of R F) n) :=
  ext_subsingleton_of_finite_basis (Module.Free.chooseBasis R F) X n h

end PiExponentSiegelAux.W31

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.FreeResolutionAssociatedHeight
section
namespace OAI

noncomputable section

universe w v u

namespace PiExponentJets.W18
open CategoryTheory CategoryTheory.Abelian

section ExactDimensionShifting
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem ext_subsingleton_of_shortExact
    (X : C) (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (hmid : Subsingleton (Ext X S.X₂ n))
    (hleft : Subsingleton (Ext X S.X₁ (n + 1))) :
    Subsingleton (Ext X S.X₃ n) := by
  let := hmid
  let := hleft
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ X hS e rfl
    (Subsingleton.elim _ 0)
  rw [Subsingleton.elim a 0, Ext.zero_comp] at ha
  exact ha.symm

theorem ext_zero_of_finite_exact_resolution
    (X : C) (K F : ℕ → C) (r : ℕ)
    (i : ∀ n, K (n + 1) ⟶ F n) (p : ∀ n, F n ⟶ K n)
    (hzero : ∀ n, i n ≫ p n = 0)
    (hexact : ∀ n < r, (ShortComplex.mk (i n) (p n) (hzero n)).ShortExact)
    (hmid : ∀ n < r, Subsingleton (Ext X (F n) n))
    (hend : Subsingleton (Ext X (K r) r)) :
    Subsingleton (Ext X (K 0) 0) := by
  exact Nat.decreasingInduction
    (motive := fun n _ => Subsingleton (Ext X (K n) n))
    (fun n hn ih => ext_subsingleton_of_shortExact X
      (ShortComplex.mk (i n) (p n) (hzero n)) (hexact n hn) n (hmid n hn) ih)
    hend (Nat.zero_le r)

theorem nonzero_ext_forces_resolution_obstruction
    (X : C) (K F : ℕ → C) (r : ℕ)
    (i : ∀ n, K (n + 1) ⟶ F n) (p : ∀ n, F n ⟶ K n)
    (hzero : ∀ n, i n ≫ p n = 0)
    (hexact : ∀ n < r, (ShortComplex.mk (i n) (p n) (hzero n)).ShortExact)
    (e : Ext X (K 0) 0) (he : e ≠ 0) :
    ¬ ((∀ n < r, Subsingleton (Ext X (F n) n)) ∧
      Subsingleton (Ext X (K r) r)) := by
  rintro ⟨hmid, hend⟩
  let := ext_zero_of_finite_exact_resolution X K F r i p hzero hexact hmid hend
  exact he (Subsingleton.elim _ _)

theorem lengthTwo_ext_zero
    (X : C) (S T : ShortComplex C) (hS : S.ShortExact) (hT : T.ShortExact)
    (hlink : T.X₃ = S.X₁)
    (hF₀ : Subsingleton (Ext X S.X₂ 0))
    (hF₁ : Subsingleton (Ext X T.X₂ 1))
    (hF₂ : Subsingleton (Ext X T.X₁ 2)) :
    Subsingleton (Ext X S.X₃ 0) := by
  have hK : Subsingleton (Ext X T.X₃ 1) :=
    ext_subsingleton_of_shortExact X T hT 1 hF₁ hF₂
  rw [hlink] at hK
  exact ext_subsingleton_of_shortExact X S hS 0 hF₀ hK

end ExactDimensionShifting

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]

theorem associatedPrime_nonzero_quotient_hom (P : Ideal R)
    (hP : IsAssociatedPrime P M) :
    ∃ f : R ⧸ P →ₗ[R] M, f ≠ 0 := by
  obtain ⟨hprime, f, hf⟩ :=
    (isAssociatedPrime_iff_exists_injective_linearMap P M).mp hP
  let := hprime
  refine ⟨f, ?_⟩
  intro hz
  have h10 : (1 : R ⧸ P) = 0 := hf (by simp [hz])
  exact one_ne_zero h10

theorem associatedPrime_nonzero_ext_zero (P : Ideal R)
    (hP : IsAssociatedPrime P M) :
    ∃ e : Ext (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R M) 0, e ≠ 0 := by
  obtain ⟨f, hf⟩ := associatedPrime_nonzero_quotient_hom P hP
  refine ⟨Ext.mk₀ (ModuleCat.ofHom f), ?_⟩
  intro he
  have hh := (Ext.mk₀_eq_zero_iff (ModuleCat.ofHom f)).mp he
  exact hf (congrArg (fun g : ModuleCat.of R (R ⧸ P) ⟶ ModuleCat.of R M => g.hom) hh)

theorem not_isAssociatedPrime_of_ext_zero (P : Ideal R)
    (h : Subsingleton (Ext (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R M) 0)) :
    ¬ IsAssociatedPrime P M := by
  intro hP
  obtain ⟨e, he⟩ := associatedPrime_nonzero_ext_zero P hP
  exact he (h.elim e 0)

theorem associatedPrime_local_nonzero_ext_zero (P : Ideal R) [P.IsPrime]
    (hP : IsAssociatedPrime P M) :
    ∃ e : Ext
      (ModuleCat.of (Localization.AtPrime P)
        (IsLocalRing.ResidueField (Localization.AtPrime P)))
      (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M)) 0,
      e ≠ 0 := by
  have hlocal : IsAssociatedPrime (IsLocalRing.maximalIdeal (Localization.AtPrime P))
      (LocalizedModule.AtPrime P M) :=
    Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hP
  exact associatedPrime_nonzero_ext_zero
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)) hlocal

end PiExponentJets.W18

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.PolynomialLocalUnmixedness
section
namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalUnmixedness

section RegularPair
variable {S : Type*} [CommRing S]

def pairRelation (f g : S) : (S × S) →ₗ[S] S where
  toFun z := f * z.1 + g * z.2
  map_add' x y := by dsimp; ring
  map_smul' r x := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring

def pairBoundary (f g : S) : S →ₗ[S] S × S where
  toFun t := (-g * t, f * t)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring

theorem regular_pair_components (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    IsSMulRegular S f ∧ IsSMulRegular (S ⧸ Ideal.span {f}) g := by
  refine ⟨((RingTheory.Sequence.isRegular_cons_iff S f [g]).mp hreg).1, ?_⟩
  have hg := hreg.toIsWeaklyRegular.regular_mod_prev 1 (by simp)
  change IsSMulRegular (S ⧸ (Ideal.ofList [f] • (⊤ : Submodule S S))) g at hg
  have hideal : (Ideal.ofList [f] • (⊤ : Submodule S S)) = Ideal.span {f} := by
    change Ideal.ofList [f] * (⊤ : Ideal S) = Ideal.span {f}
    rw [Ideal.mul_top, Ideal.ofList_singleton]
  exact ((Submodule.quotEquivOfEq _ _ hideal).isSMulRegular_congr g).mp hg

theorem regular_pair_syzygy (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) (a b : S)
    (hab : f * a + g * b = 0) :
    ∃ t : S, a = -g * t ∧ b = f * t := by
  obtain ⟨hf, hg⟩ := regular_pair_components f g hreg
  have hgb : g * b ∈ Ideal.span ({f} : Set S) := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-a, ?_⟩
    linear_combination hab
  have hb : b ∈ Ideal.span ({f} : Set S) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hg hgb
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨t, ?_, rfl⟩
  apply hf
  change f * a = f * (-g * t)
  linear_combination hab

theorem regular_pair_range_boundary_eq_kernel (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairRelation f g) := by
  ext z
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨t, rfl⟩
    change f * (-g * t) + g * (f * t) = 0
    ring
  · intro hz
    obtain ⟨t, ha, hb⟩ := regular_pair_syzygy f g hreg z.1 z.2 hz
    exact ⟨t, Prod.ext ha.symm hb.symm⟩

theorem regular_pair_boundary_injective (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    Function.Injective (pairBoundary f g) := by
  intro x y hxy
  apply (regular_pair_components f g hreg).1
  exact congrArg Prod.snd hxy

theorem pair_relation_range (f g : S) :
    LinearMap.range (pairRelation f g) = Ideal.ofList [f, g] := by
  apply le_antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    have hf : f ∈ Ideal.ofList [f, g] := Ideal.subset_span (by simp)
    have hg : g ∈ Ideal.ofList [f, g] := Ideal.subset_span (by simp)
    change f * a + g * b ∈ Ideal.ofList [f, g]
    exact Ideal.add_mem _ (by simpa [mul_comm] using (Ideal.ofList [f, g]).smul_mem a hf)
      (by simpa [mul_comm] using (Ideal.ofList [f, g]).smul_mem b hg)
  · apply Ideal.span_le.mpr
    intro r hr
    have hr : r = f ∨ r = g := by simpa using hr
    rcases hr with rfl | rfl
    · exact ⟨(1, 0), by simp [pairRelation]⟩
    · exact ⟨(0, 1), by simp [pairRelation]⟩

theorem pair_relation_range_eq_quotient_kernel (f g : S) :
    LinearMap.range (pairRelation f g) = LinearMap.ker (Ideal.ofList [f, g]).mkQ := by
  rw [Submodule.ker_mkQ, pair_relation_range]

def pairToIdeal (f g : S) : (S × S) →ₗ[S] Ideal.ofList [f, g] :=
  (pairRelation f g).codRestrict (Ideal.ofList [f, g]) (fun z => by
    rw [← pair_relation_range]
    exact LinearMap.mem_range_self _ _)

theorem pairToIdeal_surjective (f g : S) : Function.Surjective (pairToIdeal f g) := by
  intro x
  obtain ⟨z, hz⟩ : ∃ z, pairRelation f g z = (x : S) := by
    apply LinearMap.mem_range.mp
    rw [pair_relation_range]
    exact x.property
  exact ⟨z, Subtype.ext hz⟩

theorem regular_pair_range_boundary_eq_kernel_toIdeal (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairToIdeal f g) := by
  simpa only [pairToIdeal, LinearMap.ker_codRestrict] using
    regular_pair_range_boundary_eq_kernel f g hreg

theorem ideal_subtype_range_eq_quotient_kernel (f g : S) :
    LinearMap.range (Ideal.ofList [f, g]).subtype =
      LinearMap.ker (Ideal.ofList [f, g]).mkQ := by
  rw [Submodule.range_subtype, Submodule.ker_mkQ]

end RegularPair

variable (k : Type*) [Field k] (n : ℕ)
variable (Q : Ideal (MvPolynomial (Fin n) k)) [Q.IsPrime]

abbrev PolynomialLocal := Localization.AtPrime Q

theorem polynomial_local_regular_pair_resolution
    (f g : PolynomialLocal k n Q)
    (hreg : RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g]) :
    Function.Injective (pairBoundary f g) ∧
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairRelation f g) ∧
    LinearMap.range (pairRelation f g) = LinearMap.ker (Ideal.ofList [f, g]).mkQ ∧
    Function.Surjective (Ideal.ofList [f, g]).mkQ :=
  ⟨regular_pair_boundary_injective f g hreg,
    regular_pair_range_boundary_eq_kernel f g hreg,
    pair_relation_range_eq_quotient_kernel f g, Submodule.mkQ_surjective _⟩

theorem polynomial_local_regular_pair_dimension_drop
    (f g : PolynomialLocal k n Q)
    (hreg : RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g]) :
    ringKrullDim (PolynomialLocal k n Q ⧸ Ideal.ofList [f, g]) + 2 =
      ringKrullDim (PolynomialLocal k n Q) := by
  simpa using ringKrullDim_add_length_eq_ringKrullDim_of_isRegular [f, g] hreg

def PolynomialLocalPairUnmixednessTarget : Prop :=
  ∀ f g : PolynomialLocal k n Q,
    RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g] →
    ∀ P : Ideal (PolynomialLocal k n Q),
      IsAssociatedPrime P (PolynomialLocal k n Q ⧸ Ideal.ofList [f, g]) →
        P.height = 2

end PiExponentJets.PolynomialLocalUnmixedness

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.PairResolutionShortComplex
section
namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalUnmixedness
open CategoryTheory

variable {S : Type*} [CommRing S]

def pairQuotientShortComplex (f g : S) : ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk (Ideal.ofList [f, g]).subtype (Ideal.ofList [f, g]).mkQ
    (by
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero (Ideal.ofList [f, g])).mpr x.property)

def pairSyzygyShortComplex (f g : S) : ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk (pairBoundary f g) (pairToIdeal f g) (by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    change f * (-g * t) + g * (f * t) = 0
    ring)

theorem pairQuotientShortComplex_shortExact (f g : S) :
    (pairQuotientShortComplex f g).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact ideal_subtype_range_eq_quotient_kernel f g
  · exact (ModuleCat.mono_iff_injective _).mpr (Ideal.ofList [f, g]).injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)

theorem pairSyzygyShortComplex_shortExact (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    (pairSyzygyShortComplex f g).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact regular_pair_range_boundary_eq_kernel_toIdeal f g hreg
  · exact (ModuleCat.mono_iff_injective _).mpr (regular_pair_boundary_injective f g hreg)
  · exact (ModuleCat.epi_iff_surjective _).mpr (pairToIdeal_surjective f g)

theorem pair_resolution_shortComplex_link (f g : S) :
    (pairSyzygyShortComplex f g).X₃ = (pairQuotientShortComplex f g).X₁ := rfl

end PiExponentJets.PolynomialLocalUnmixedness

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.RegularPairExtObstruction
section
namespace OAI

noncomputable section
universe u
namespace PiExponentJets.W18
open CategoryTheory CategoryTheory.Abelian
open PiExponentJets.PolynomialLocalUnmixedness

variable {S : Type u} [CommRing S]

theorem regular_pair_ext_zero (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) (X : ModuleCat.{u} S)
    (h₀ : Subsingleton (Ext X (ModuleCat.of S S) 0))
    (h₁ : Subsingleton (Ext X (ModuleCat.of S S) 1))
    (h₂ : Subsingleton (Ext X (ModuleCat.of S S) 2)) :
    Subsingleton (Ext X (ModuleCat.of S (S ⧸ Ideal.ofList [f, g])) 0) := by
  exact lengthTwo_ext_zero X (pairQuotientShortComplex f g)
    (pairSyzygyShortComplex f g) (pairQuotientShortComplex_shortExact f g)
    (pairSyzygyShortComplex_shortExact f g hreg)
    (pair_resolution_shortComplex_link f g) h₀
    (PiExponentSiegelAux.W31.ext_subsingleton_of_finite_free (F := S × S) X 1 h₁) h₂

theorem regular_pair_associatedPrime_ext_obstruction [IsNoetherianRing S]
    (f g : S) (hreg : RingTheory.Sequence.IsRegular S [f, g])
    (P : Ideal S) (hP : IsAssociatedPrime P (S ⧸ Ideal.ofList [f, g])) :
    ∃ i : ℕ, i ≤ 2 ∧
      ¬ Subsingleton (Ext (ModuleCat.of S (S ⧸ P)) (ModuleCat.of S S) i) := by
  classical
  by_contra h
  have hv (i : ℕ) (hi : i ≤ 2) :
      Subsingleton (Ext (ModuleCat.of S (S ⧸ P)) (ModuleCat.of S S) i) := by
    by_contra hv
    exact h ⟨i, hi, hv⟩
  have he := regular_pair_ext_zero f g hreg (ModuleCat.of S (S ⧸ P))
    (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide))
  exact not_isAssociatedPrime_of_ext_zero P he hP

end PiExponentJets.W18

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.PolynomialAssociatedLocalization
section
namespace OAI

noncomputable section
universe u
open IsLocalRing RingTheory.Sequence
namespace PiExponentSiegel.W58

section Flat
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem weaklyRegular_map_of_flat [Module.Flat R S] (rs : List R)
    (h : IsWeaklyRegular R rs) :
    IsWeaklyRegular S (rs.map (algebraMap R S)) := by
  apply (isWeaklyRegular_map_algebraMap_iff S S rs).mpr
  exact ((TensorProduct.rid R S).isWeaklyRegular_congr rs).mp
    (h.isWeaklyRegular_lTensor (M₂ := S))

theorem regular_map_of_flat_of_mem_maximalIdeal [Module.Flat R S]
    [IsLocalRing S] (rs : List R) (h : IsRegular R rs)
    (hm : ∀ r ∈ rs, algebraMap R S r ∈ maximalIdeal S) :
    IsRegular S (rs.map (algebraMap R S)) := by
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (M := S) (rs := rs.map (algebraMap R S)) ?_).mpr
  · exact weaklyRegular_map_of_flat rs h.toIsWeaklyRegular
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hm r hr

end Flat

section LocalQuotient
variable {R : Type*} [CommRing R]
variable (L : Type*) [CommRing L] [Algebra R L]
variable (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime L P] [IsLocalRing L]

omit [IsLocalRing L] in
theorem localized_ideal_eq_map (I : Ideal R) :
    I.localized' L P.primeCompl (Algebra.linearMap R L) =
      I.map (algebraMap R L) := by
  rw [Submodule.localized'_eq_span]
  rfl

def localizedIdealQuotientEquiv (I : Ideal R) :
    (L ⧸ I.localized' L P.primeCompl (Algebra.linearMap R L)) ≃ₗ[L]
      L ⧸ I.map (algebraMap R L) :=
  Submodule.quotEquivOfEq _ _ (localized_ideal_eq_map L P I)

theorem associatedPrime_quotient_atPrime (I : Ideal R)
    (hP : IsAssociatedPrime P (R ⧸ I)) :
    IsAssociatedPrime (maximalIdeal L) (L ⧸ I.map (algebraMap R L)) := by
  apply (localizedIdealQuotientEquiv L P I).isAssociatedPrime_iff.mp
  apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      P.primeCompl (I.toLocalizedQuotient' L P.primeCompl (Algebra.linearMap R L))
  change IsAssociatedPrime ((maximalIdeal L).under R) (R ⧸ I)
  rwa [IsLocalization.AtPrime.under_maximalIdeal L P]

omit [P.IsPrime] in
theorem ideal_le_of_quotient_associatedPrime (I : Ideal R)
    (hP : IsAssociatedPrime P (R ⧸ I)) : I ≤ P := by
  simpa only [Submodule.annihilator_top, Ideal.annihilator_quotient] using
    hP.annihilator_le

theorem regular_list_at_associatedPrime
    (rs : List R) (hreg : IsRegular R rs)
    (hP : IsAssociatedPrime P (R ⧸ Ideal.ofList rs)) :
    IsRegular L (rs.map (algebraMap R L)) := by
  let : Module.Flat R L := IsLocalization.flat L P.primeCompl
  apply regular_map_of_flat_of_mem_maximalIdeal rs hreg
  intro r hr
  have hmem := ideal_le_of_quotient_associatedPrime P (Ideal.ofList rs) hP
    (Ideal.subset_span hr)
  change r ∈ (maximalIdeal L).under R
  rwa [IsLocalization.AtPrime.under_maximalIdeal L P]

end LocalQuotient

variable {R : Type u} [CommRing R]
variable (L : Type u) [CommRing L] [Algebra R L] [IsNoetherianRing L]
variable (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime L P]
variable [IsLocalRing L]

theorem regular_pair_localized_ext_obstruction (f g : R)
    (hreg : IsRegular R [f, g])
    (hP : IsAssociatedPrime P (R ⧸ Ideal.ofList [f, g])) :
    ∃ i : ℕ, i ≤ 2 ∧ ¬ Subsingleton
      (CategoryTheory.Abelian.Ext
        (ModuleCat.of L (L ⧸ maximalIdeal L)) (ModuleCat.of L L) i) := by
  have hr := regular_list_at_associatedPrime L P [f, g] hreg hP
  have ha := associatedPrime_quotient_atPrime L P (Ideal.ofList [f, g]) hP
  rw [Ideal.map_ofList] at ha
  simp only [List.map_cons, List.map_nil] at hr ha
  exact PiExponentJets.W18.regular_pair_associatedPrime_ext_obstruction
    (algebraMap R L f) (algebraMap R L g) hr (maximalIdeal L) ha

end PiExponentSiegel.W58

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.HomogeneousSections
section
namespace OAI

namespace PiExponentJets.W64

variable {k σ : Type*} [Field k] [Finite σ]

private theorem finite_exponents_of_degree (n : ℕ) :
    {d : σ →₀ ℕ | d.degree = n}.Finite :=
  (Finsupp.finite_of_degree_le n).subset (fun _ h => le_of_eq h)

noncomputable instance homogeneousSection_finite (n : ℕ) :
    Module.Finite k (MvPolynomial.homogeneousSubmodule σ k n) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let : Fintype {d : σ →₀ ℕ | d.degree = n} :=
    (finite_exponents_of_degree n).fintype
  exact Module.Finite.equiv
    (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k)
      {d : σ →₀ ℕ | d.degree = n}).symm

theorem homogeneousSection_finrank (n : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule σ k n) =
      Nat.card {d : σ →₀ ℕ | d.degree = n} := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let : Fintype {d : σ →₀ ℕ | d.degree = n} :=
    (finite_exponents_of_degree n).fintype
  calc
    _ = Module.finrank k ({d : σ →₀ ℕ | d.degree = n} →₀ k) :=
      (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k)
        {d : σ →₀ ℕ | d.degree = n}).finrank_eq
    _ = Nat.card {d : σ →₀ ℕ | d.degree = n} := by
      simp only [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

noncomputable def homogeneousMultiply {d : ℕ} (f : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (n : ℕ) :
    MvPolynomial.homogeneousSubmodule σ k n →ₗ[k]
      MvPolynomial.homogeneousSubmodule σ k (n + d) where
  toFun x := ⟨x.1 * f, x.2.mul hf⟩
  map_add' x y := by apply Subtype.ext; exact add_mul _ _ _
  map_smul' c x := by apply Subtype.ext; exact smul_mul_assoc _ _ _

omit [Finite σ] in
theorem homogeneousMultiply_injective {d : ℕ} (f : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (n : ℕ) :
    Function.Injective (homogeneousMultiply f hf n) := by
  intro x y h
  apply Subtype.ext
  exact mul_right_cancel₀ hf0 (congrArg Subtype.val h)

theorem homogeneousCokernel_finrank_add {d : ℕ} (f : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (n : ℕ) :
    Module.finrank k
        (MvPolynomial.homogeneousSubmodule σ k (n + d) ⧸
          LinearMap.range (homogeneousMultiply f hf n)) +
      Module.finrank k (MvPolynomial.homogeneousSubmodule σ k n) =
      Module.finrank k (MvPolynomial.homogeneousSubmodule σ k (n + d)) := by
  have hi := homogeneousMultiply_injective f hf hf0 n
  simpa only [LinearMap.finrank_range_of_inj hi] using
    (LinearMap.range (homogeneousMultiply f hf n)).finrank_quotient_add_finrank

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientSections
section
namespace OAI

namespace PiExponentJets.W64

variable {k σ : Type*} [Field k] [Finite σ]

noncomputable def quotientSection (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    Submodule k (MvPolynomial σ k ⧸ I) :=
  (MvPolynomial.homogeneousSubmodule σ k n).map (Ideal.Quotient.mkₐ k I).toLinearMap

noncomputable instance quotientSection_finite (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    Module.Finite k (quotientSection I n) := by
  unfold quotientSection
  infer_instance

noncomputable def quotientSectionMultiply (I : Ideal (MvPolynomial σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    quotientSection I n →ₗ[k] quotientSection I (n + d) where
  toFun x := ⟨x.1 * Ideal.Quotient.mk I f, by
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    apply Submodule.mem_map.mpr
    refine ⟨p * f, hp.mul hf, ?_⟩
    change Ideal.Quotient.mk I (p * f) = x.1 * Ideal.Quotient.mk I f
    rw [map_mul]
    exact congrArg (fun y => y * Ideal.Quotient.mk I f) hpx⟩
  map_add' x y := by apply Subtype.ext; exact add_mul _ _ _
  map_smul' c x := by apply Subtype.ext; exact smul_mul_assoc _ _ _

omit [Finite σ] in
theorem quotientSectionMultiply_injective (I : Ideal (MvPolynomial σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f)) (n : ℕ) :
    Function.Injective (quotientSectionMultiply I f hf n) := by
  intro x y h
  apply Subtype.ext
  exact hreg (congrArg Subtype.val h)

theorem quotientSectionCokernel_finrank_add (I : Ideal (MvPolynomial σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f)) (n : ℕ) :
    Module.finrank k
        (quotientSection I (n + d) ⧸
          LinearMap.range (quotientSectionMultiply I f hf n)) +
      Module.finrank k (quotientSection I n) =
      Module.finrank k (quotientSection I (n + d)) := by
  have hi := quotientSectionMultiply_injective I f hf hreg n
  simpa only [LinearMap.finrank_range_of_inj hi] using
    (LinearMap.range (quotientSectionMultiply I f hf n)).finrank_quotient_add_finrank

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertDegree
section
namespace OAI

namespace PiExponentJets.W27

open scoped BigOperators
open Filter Polynomial
open PiExponentJets.W64

variable {k σ : Type*} [Field k] [Fintype σ]

theorem prime_quotientSection_finrank_pos
    (P : Ideal (MvPolynomial σ k)) [hP : P.IsPrime]
    (i : σ) (hi : MvPolynomial.X i ∉ P) (n : ℕ) :
    0 < Module.finrank k (quotientSection P n) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  let x : quotientSection P n :=
    ⟨Ideal.Quotient.mk P (MvPolynomial.X i ^ n),
      Submodule.mem_map.mpr ⟨MvPolynomial.X i ^ n,
        MvPolynomial.isHomogeneous_X_pow i n, rfl⟩⟩
  refine ⟨x, ?_⟩
  intro hx
  have hx' : Ideal.Quotient.mk P (MvPolynomial.X i ^ n) = 0 :=
    congrArg Subtype.val hx
  exact hi (hP.mem_of_pow_mem n (Ideal.Quotient.eq_zero_iff_mem.mp hx'))

theorem polynomial_leadingCoeff_nonneg_of_eventually_nonneg
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → 0 ≤ p.eval (n : ℚ)) :
    0 ≤ p.leadingCoeff := by
  by_cases hd : p.natDegree = 0
  · have he : p = Polynomial.C p.leadingCoeff := by
      simpa [Polynomial.leadingCoeff, hd] using Polynomial.eq_C_of_natDegree_eq_zero hd
    have hconst := hp N le_rfl
    rw [he, Polynomial.eval_C] at hconst
    exact hconst
  · by_contra hneg
    have hneg' : p.leadingCoeff < 0 := lt_of_not_ge hneg
    have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    have ht : Tendsto (fun n : ℕ => p.eval (n : ℚ)) atTop atBot :=
      (p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg'.le).comp
        tendsto_natCast_atTop_atTop
    obtain ⟨n, hnN, hn⟩ := ((eventually_ge_atTop N).and
      (ht.eventually_lt_atBot 0)).exists
    exact (not_lt_of_ge (hp n hnN)) hn

theorem polynomial_leadingCoeff_pos_of_eventually_pos
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → 0 < p.eval (n : ℚ)) :
    0 < p.leadingCoeff := by
  have hn := polynomial_leadingCoeff_nonneg_of_eventually_nonneg p N
    (fun n hn => (hp n hn).le)
  have hp0 : p ≠ 0 := by
    intro h
    simpa [h] using hp N le_rfl
  exact lt_of_le_of_ne hn (Polynomial.leadingCoeff_ne_zero.mpr hp0).symm

theorem factorial_leadingCoeff_is_integer
    (p : Polynomial ℚ) (values : ℕ → ℕ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = (values n : ℚ)) :
    ∃ z : ℤ, (z : ℚ) = p.leadingCoeff * (p.natDegree.factorial : ℚ) := by
  let d := p.natDegree
  let z : ℤ := ∑ j ∈ Finset.range (d + 1),
    ((-1 : ℤ) ^ (d-j) * (d.choose j : ℤ)) * (values (N+j) : ℤ)
  refine ⟨z, ?_⟩
  have hd := congrFun p.fwdDiff_iter_degree_eq_factorial (N : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at hd
  have he (j : ℕ) : p.eval ((N : ℚ) + j • (1 : ℚ)) = (values (N+j) : ℚ) := by
    simpa using hp (N+j) (Nat.le_add_right N j)
  simp only [he] at hd
  simpa [z, d, Int.cast_sum, Int.cast_mul, Int.cast_pow, zsmul_eq_mul,
    Pi.smul_apply, smul_eq_mul] using hd

theorem eventual_hilbert_degree_ge_one
    (p : Polynomial ℚ) (values : ℕ → ℕ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = (values n : ℚ))
    (hv : ∀ n : ℕ, N ≤ n → 0 < values n) :
    1 ≤ p.leadingCoeff * (p.natDegree.factorial : ℚ) := by
  have hl := polynomial_leadingCoeff_pos_of_eventually_pos p N (by
    intro n hn
    rw [hp n hn]
    exact_mod_cast hv n hn)
  have hpos : 0 < p.leadingCoeff * (p.natDegree.factorial : ℚ) :=
    mul_pos hl (by exact_mod_cast Nat.factorial_pos p.natDegree)
  obtain ⟨z, hz⟩ := factorial_leadingCoeff_is_integer p values N hp
  have hzpos : 0 < z := by exact_mod_cast (hz.symm ▸ hpos)
  have hzge : (1 : ℤ) ≤ z := by omega
  rw [← hz]
  exact_mod_cast hzge

theorem prime_eventual_hilbert_degree_ge_one
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (i : σ) (hi : MvPolynomial.X i ∉ P)
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection P n) : ℚ)) :
    1 ≤ p.leadingCoeff * (p.natDegree.factorial : ℚ) :=
  eventual_hilbert_degree_ge_one p _ N hp
    (fun n _ => prime_quotientSection_finrank_pos P i hi n)

theorem prime_eventual_hilbert_coefficient_ge_one
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (i : σ) (hi : MvPolynomial.X i ∉ P)
    (p : Polynomial ℚ) (N d : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection P n) : ℚ))
    (hd : p.natDegree = d) :
    1 ≤ p.coeff d * (d.factorial : ℚ) := by
  simpa [Polynomial.leadingCoeff, hd] using
    prime_eventual_hilbert_degree_ge_one P i hi p N hp

end PiExponentJets.W27

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertGrowthComparison
section
namespace OAI

namespace PiExponentJets.W24

open Polynomial

theorem natDegree_le_of_eventual_polynomial_le (p q : Polynomial ℚ)
    (hp : 0 < p.leadingCoeff) (N : ℕ)
    (hle : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) ≤ q.eval (n : ℚ)) :
    p.natDegree ≤ q.natDegree := by
  by_contra hn
  have hdeg : q.degree < p.degree := degree_lt_degree (Nat.lt_of_not_ge hn)
  have hnonneg := W27.polynomial_leadingCoeff_nonneg_of_eventually_nonneg
    (q - p) N (fun n hn => by simpa only [eval_sub] using sub_nonneg.mpr (hle n hn))
  rw [leadingCoeff_sub_of_degree_lt' hdeg] at hnonneg
  exact (not_le_of_gt hp) (neg_nonneg.mp hnonneg)

theorem natDegree_affine_comp_le (p : Polynomial ℚ) (a b : ℚ) :
    (p.comp (C a * X + C b)).natDegree ≤ p.natDegree := by
  have ha : (C a * X + C b : Polynomial ℚ).natDegree ≤ 1 := by
    rw [natDegree_add_C]
    simpa only [natDegree_X] using natDegree_C_mul_le a (X : Polynomial ℚ)
  exact (natDegree_comp_le).trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_one _))

theorem natDegree_eq_of_polynomial_growth_bounds
    (q lower upper : Polynomial ℚ) (d : ℕ)
    (hql : 0 < q.leadingCoeff) (hll : 0 < lower.leadingCoeff)
    (hld : lower.natDegree = d) (hud : upper.natDegree ≤ d)
    (a b c e : ℚ) (N : ℕ)
    (hlo : ∀ n : ℕ, N ≤ n → lower.eval (n : ℚ) ≤ q.eval (a * n + b))
    (hup : ∀ n : ℕ, N ≤ n → q.eval (n : ℚ) ≤ upper.eval (c * n + e)) :
    q.natDegree = d := by
  have hlow : lower.natDegree ≤ (q.comp (C a * X + C b)).natDegree :=
    natDegree_le_of_eventual_polynomial_le lower _ hll N (by
      simpa only [eval_comp, eval_add, eval_mul, eval_C, eval_X] using hlo)
  have hupp : q.natDegree ≤ (upper.comp (C c * X + C e)).natDegree :=
    natDegree_le_of_eventual_polynomial_le q _ hql N (by
      simpa only [eval_comp, eval_add, eval_mul, eval_C, eval_X] using hup)
  exact le_antisymm
    (hupp.trans ((natDegree_affine_comp_le upper c e).trans hud))
    (hld ▸ hlow.trans (natDegree_affine_comp_le q a b))

end PiExponentJets.W24

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.HomogeneousIdealStep
section
namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k]

theorem homogeneous_mem_step_decomposition
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d n : ℕ} (f p : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (hp : p.IsHomogeneous (n + d))
    (hmem : p ∈ Ideal.span {f} ⊔ I) :
    ∃ a : MvPolynomial σ k, a.IsHomogeneous n ∧ p - a * f ∈ I := by
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hmem
  let aₙ := DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) a n
  refine ⟨aₙ.1, aₙ.2, ?_⟩
  have hproj := congrArg
    (GradedRing.proj (MvPolynomial.homogeneousSubmodule σ k) (n + d)) hab
  rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply,
    GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_add_of_right_mem
      (MvPolynomial.homogeneousSubmodule σ k) hf,
    DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule σ k) hp] at hproj
  have hb' := (Ideal.IsHomogeneous.mem_iff
    (MvPolynomial.homogeneousSubmodule σ k) hI).mp hb (n + d)
  have heq : p - aₙ.1 * f =
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) b (n + d) :
        MvPolynomial σ k) := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [aₙ, add_comm] using hproj.symm
  rw [heq]
  exact hb'

theorem homogeneous_mem_step_of_degree_lt
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d n : ℕ} (f p : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (hp : p.IsHomogeneous n) (hnd : n < d)
    (hmem : p ∈ Ideal.span {f} ⊔ I) : p ∈ I := by
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hmem
  have hproj := congrArg
    (GradedRing.proj (MvPolynomial.homogeneousSubmodule σ k) n) hab
  rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply,
    GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_of_right_mem_of_not_le
      (MvPolynomial.homogeneousSubmodule σ k) hf (Nat.not_le_of_lt hnd),
    zero_add,
    DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule σ k) hp] at hproj
  rw [← hproj]
  exact (Ideal.IsHomogeneous.mem_iff
    (MvPolynomial.homogeneousSubmodule σ k) hI).mp hb n

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.RegularHilbertStep
section
namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k]

noncomputable def quotientSectionFactor (I J : Ideal (MvPolynomial σ k))
    (hIJ : I ≤ J) (n : ℕ) : quotientSection I n →ₗ[k] quotientSection J n where
  toFun x := ⟨Ideal.Quotient.factorₐ k hIJ x.1, by
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    apply Submodule.mem_map.mpr
    refine ⟨p, hp, ?_⟩
    exact congrArg (Ideal.Quotient.factorₐ k hIJ) hpx⟩
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c x := by apply Subtype.ext; exact map_smul _ _ _

theorem quotientSectionFactor_surjective (I J : Ideal (MvPolynomial σ k))
    (hIJ : I ≤ J) (n : ℕ) :
    Function.Surjective (quotientSectionFactor I J hIJ n) := by
  intro y
  obtain ⟨p, hp, hpy⟩ := Submodule.mem_map.mp y.2
  refine ⟨⟨Ideal.Quotient.mk I p, Submodule.mem_map.mpr ⟨p, hp, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  exact hpy

theorem quotientSectionFactor_ker_eq (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    LinearMap.ker (quotientSectionFactor I (Ideal.span {f} ⊔ I) le_sup_right (n+d)) =
      LinearMap.range (quotientSectionMultiply I f hf n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    have hz : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) p = 0 := by
      have hxv := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change (Ideal.Quotient.factorₐ k le_sup_right) x.1 = 0 at hxv
      change (Ideal.Quotient.factorₐ k le_sup_right) (Ideal.Quotient.mk I p) = 0
      rw [hpx]
      exact hxv
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨a, ha, hpa⟩ := homogeneous_mem_step_decomposition I hI f p hf hp hmem
    apply LinearMap.mem_range.mpr
    refine ⟨⟨Ideal.Quotient.mk I a, Submodule.mem_map.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mk I a * Ideal.Quotient.mk I f = x.1
    rw [← map_mul]
    have he : Ideal.Quotient.mk I (p - a * f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hpa
    rw [map_sub, sub_eq_zero] at he
    exact he.symm.trans hpx
  · intro hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (Ideal.Quotient.factorₐ k le_sup_right)
      (y.1 * Ideal.Quotient.mk I f) = 0
    rw [map_mul]
    change (Ideal.Quotient.factorₐ k le_sup_right) y.1 *
      Ideal.Quotient.mk (Ideal.span {f} ⊔ I) f = 0
    have hf0 : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) f = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hinc : Ideal.span {f} ≤ Ideal.span {f} ⊔ I := le_sup_left
      exact hinc (Ideal.subset_span (Set.mem_singleton f))
    rw [hf0, mul_zero]

theorem regular_hilbert_step [Finite σ] (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f)) (n : ℕ) :
    Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) (n+d)) +
      Module.finrank k (quotientSection I n) =
      Module.finrank k (quotientSection I (n+d)) := by
  have hd := quotientSectionCokernel_finrank_add I f hf hreg n
  rw [← quotientSectionFactor_ker_eq I hI f hf n] at hd
  let e := (quotientSectionFactor I (Ideal.span {f} ⊔ I) le_sup_right (n+d)).quotKerEquivOfSurjective
      (quotientSectionFactor_surjective I (Ideal.span {f} ⊔ I) le_sup_right (n+d))
  rw [e.finrank_eq] at hd
  exact hd

theorem hilbert_step_of_degree_lt (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d n : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (hnd : n < d) :
    Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) =
      Module.finrank k (quotientSection I n) := by
  let φ := quotientSectionFactor I (Ideal.span {f} ⊔ I) le_sup_right n
  have hinj : Function.Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    have hz : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) p = 0 := by
      have hxv := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change (Ideal.Quotient.factorₐ k le_sup_right) x.1 = 0 at hxv
      change (Ideal.Quotient.factorₐ k le_sup_right) (Ideal.Quotient.mk I p) = 0
      rw [hpx]
      exact hxv
    have hpI := homogeneous_mem_step_of_degree_lt I hI f p hf hp hnd
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    apply Subtype.ext
    change x.1 = 0
    rw [← hpx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpI
  exact (LinearEquiv.ofBijective φ
    ⟨hinj, quotientSectionFactor_surjective I (Ideal.span {f} ⊔ I) le_sup_right n⟩).finrank_eq.symm

end PiExponentJets.W64

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.HomogeneousPrimeFactor
section
namespace OAI

namespace PiExponentJets.W22

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Finite σ]

omit [Finite σ] in
theorem homogeneous_colon_singleton
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) :
    (I.colon {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  intro n a ha
  apply Submodule.mem_colon_singleton.mpr
  have haf : a * f ∈ I := by simpa only [smul_eq_mul] using
    (Submodule.mem_colon_singleton.mp ha)
  have h := hI (n + d) haf
  rw [DirectSum.coe_decompose_mul_add_of_right_mem
    (MvPolynomial.homogeneousSubmodule σ k) hf] at h
  exact h

theorem exists_homogeneous_prime_colon
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hproper : I ≠ ⊤) :
    ∃ (d : ℕ) (f : MvPolynomial σ k), f.IsHomogeneous d ∧ f ∉ I ∧
      (I.colon {f}).IsPrime := by
  classical
  let candidates : Ideal (MvPolynomial σ k) → Prop := fun P =>
    ∃ d f, f.IsHomogeneous d ∧ f ∉ I ∧ P = I.colon {f}
  have hnonempty : ∃ P, candidates P := by
    refine ⟨I.colon {(1 : MvPolynomial σ k)}, 0, 1, ?_, ?_, rfl⟩
    · exact MvPolynomial.isHomogeneous_one σ k
    · exact fun h => hproper (Ideal.eq_top_of_isUnit_mem I h isUnit_one)
  obtain ⟨P, hP, hmax⟩ := exists_maximal_of_wellFoundedGT candidates hnonempty
  obtain ⟨d, f, hf, hfI, rfl⟩ := hP
  refine ⟨d, f, hf, hfI, ?_⟩
  apply (homogeneous_colon_singleton I hI hf).isPrime_of_homogeneous_mem_or_mem
  · intro htop
    have h : (1 : MvPolynomial σ k) ∈ I.colon {f} := by
      rw [htop]
      trivial
    exact hfI (by simpa only [Submodule.mem_colon_singleton, one_smul] using h)
  · intro a b ha hb hab
    by_cases hbI : b ∈ I.colon {f}
    · exact Or.inr hbI
    · left
      obtain ⟨e, he⟩ := hb
      have hb' : b.IsHomogeneous e := he
      have hbf : (b * f).IsHomogeneous (e + d) := hb'.mul hf
      have hbfI : b * f ∉ I := by
        simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using hbI
      have hle : I.colon {f} ≤ I.colon {b * f} := by
        intro r hr
        apply Submodule.mem_colon_singleton.mpr
        have hrf : r * f ∈ I := by
          simpa only [smul_eq_mul] using (Submodule.mem_colon_singleton.mp hr)
        simpa only [smul_eq_mul, mul_left_comm r b f] using I.mul_mem_left b hrf
      have hback : I.colon {b * f} ≤ I.colon {f} :=
        hmax ⟨e + d, b * f, hbf, hbfI, rfl⟩ hle
      apply hback
      apply Submodule.mem_colon_singleton.mpr
      simpa only [smul_eq_mul, mul_assoc] using (Submodule.mem_colon_singleton.mp hab)

end PiExponentJets.W22

end OAI
end
