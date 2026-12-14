-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B004
import OAI.Cluster.B030
import OAI.Cluster.B065
import OAI.Cluster.B029
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import OAI.Cluster.B049
import OAI.Cluster.B032
import OAI.Cluster.B003
import OAI.Cluster.B007
import OAI.NumberTheory.PiExponent.Polynomials.SimplexRationalWeights
import OAI.Cluster.B060
import OAI.Cluster.B066
import OAI.Cluster.B061
import OAI.Cluster.B020
import OAI.Cluster.B050
import OAI.Cluster.B053
import OAI.Cluster.B055
import OAI.Cluster.B022
import OAI.Cluster.B044
import OAI.Cluster.B034
import OAI.Cluster.B054
import OAI.Cluster.B042
import OAI.Cluster.B056
import OAI.Cluster.B035

-- Begin OAI.NumberTheory.PiExponent.Polynomials.HomogeneousListHistory
section
namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k]

noncomputable def homogeneousListPrefix
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i)) (j : ℕ) :
    HomogeneousPolynomialIdeal k σ :=
  ⟨Ideal.ofList (gs.take j), PiExponentSiegel.W20.prefixIdeal_homogeneous gs degrees hhom j⟩

theorem homogeneousListPrefix_succ
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (j : ℕ) (hj : j < gs.length) :
    (homogeneousListPrefix gs degrees hhom (j+1)).val =
      (homogeneousListPrefix gs degrees hhom j).val ⊔ Ideal.span {gs[j]} := by
  simpa only [homogeneousListPrefix, Fin.getElem_fin, sup_comm] using
    PiExponentSiegel.W20.prefixIdeal_succ gs ⟨j,hj⟩

theorem local_regular_list_avoids_parent
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime]
    (gs : List (MvPolynomial σ k))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (j : ℕ) (hj : j < gs.length)
    (P : Ideal (MvPolynomial σ k))
    (hP : P ∈ (Ideal.ofList (gs.take j)).minimalPrimes) (hPT : P ≤ T) : gs[j] ∉ P := by
  have hregular : IsSMulRegular
      (Localization.AtPrime T ⧸ (Ideal.ofList (gs.take j)).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime T)))
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime T) gs[j]) :=
    W16.regularPrefix_quotientMul_injective T T le_rfl gs hreg j hj
  exact PiExponentSiegel.W17.IsolatedIntersection.local_regular_avoids_retained_minimalPrime
    (Ideal.ofList (gs.take j)) T hP hPT hregular

variable [Fintype σ]

theorem actualHP_zero_natDegree
    (v : σ) (hbot : (⊥ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k)) :
    (actualHP ⊥ hbot).natDegree = Fintype.card σ - 1 := by
  let degrees : Fin ([] : List (MvPolynomial σ k)).length → ℕ := fun i => Fin.elim0 i
  have hhom : ∀ i : Fin ([] : List (MvPolynomial σ k)).length,
      ([] : List (MvPolynomial σ k))[i].IsHomogeneous (degrees i) := fun i => Fin.elim0 i
  have hreg := RingTheory.Sequence.IsRegular.nil (MvPolynomial σ k) (MvPolynomial σ k)
  have hlen : ([] : List (MvPolynomial σ k)).length < Fintype.card σ :=
    Fintype.card_pos_iff.mpr ⟨v⟩
  have hnil : (Ideal.ofList ([] : List (MvPolynomial σ k))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by simpa only [Ideal.ofList_nil] using hbot
  simpa only [Ideal.ofList_nil, List.length_nil, Nat.sub_zero] using
    actualHP_regular_sequence_natDegree [] degrees hhom hreg hlen hnil

theorem homogeneous_prefix_hilbert_degree
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ P : RetainedMinimalPrime (homogeneousListPrefix gs degrees hhom j).val T,
      (actualHP P.val (RetainedMinimalPrime.toComponent
        (homogeneousListPrefix gs degrees hhom j).property v hv P).homogeneous).natDegree =
          Fintype.card σ - j - 1 := by
  induction j with
  | zero =>
    intro P
    have hPbot : P.val ∈ (⊥ : Ideal (MvPolynomial σ k)).minimalPrimes := by
      simpa only [homogeneousListPrefix, List.take_zero, Ideal.ofList_nil] using P.property.1
    have heq : P.val = ⊥ := le_antisymm (hPbot.2 ⟨inferInstance,le_rfl⟩ bot_le) bot_le
    have hbot := Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)
    exact (congrArg Polynomial.natDegree (actualHP_congr _ hbot heq)).trans
      (by simpa only [Nat.sub_zero] using actualHP_zero_natDegree v hbot)
  | succ j ih =>
    intro Q
    have hjlt : j < gs.length := by omega
    have hprev := ih (by omega)
    let S := homogeneousListPrefix gs degrees hhom j
    let C := actualMultiplicityCycle S.val S.property T v hv
    let s := Fintype.card σ - j - 2
    have hparent : ∀ P : RetainedMinimalPrime S.val T,
        (actualHP P.val (C.component P).homogeneous).natDegree = s+1 := by
      intro P
      rw [hprev P]
      dsimp [s]
      omega
    have havoid : ∀ P : RetainedMinimalPrime S.val T, gs[j] ∉ P.val := fun P =>
      local_regular_list_avoids_parent T gs hreg j hjlt P.val P.property.1 P.property.2
    have hQcut : Q.val ∈ (S.val ⊔ Ideal.span {gs[j]}).minimalPrimes := by
      have heq := homogeneousListPrefix_succ gs degrees hhom j hjlt
      simpa only [heq] using Q.property.1
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQcut.1.2)
    let P' : RetainedMinimalPrime S.val T := ⟨P,hP,hPQ.trans Q.property.2⟩
    have hQP : Q.val ∈ (Ideal.span {gs[j]} ⊔ P).minimalPrimes := by
      simpa only [sup_comm] using minimal_cut_of_intermediate_parent S.val P Q.val gs[j]
        hQcut hP.1.2 hPQ
    have hdim := RetainedPrimeCycle.retainedChild_dimension C gs[j] havoid s hparent T P'
      ⟨Q.val,hQP,Q.property.2⟩
    have hdeg := actualHP_natDegree_of_prime_dimension Q.val
      (RetainedMinimalPrime.toComponent
        (homogeneousListPrefix gs degrees hhom (j+1)).property v hv Q).homogeneous
      v (fun hx => hv (Q.property.2 hx)) s hdim
    have hs : s = Fintype.card σ - (j+1) - 1 := by dsimp [s]; omega
    exact hs ▸ hdeg

theorem homogeneous_list_actual_history
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ) (j : ℕ) (hj : j ≤ gs.length) :
    ActualRegularCutHistory T v hv (zeroHomogeneousIdeal (k := k) (σ := σ))
      (homogeneousListPrefix gs degrees hhom j)
      (∏ i ∈ Finset.range j, degreeAt degrees i) := by
  induction j with
  | zero =>
    have hzero : homogeneousListPrefix gs degrees hhom 0 = zeroHomogeneousIdeal := by
      apply Subtype.ext
      simp only [homogeneousListPrefix, zeroHomogeneousIdeal, List.take_zero, Ideal.ofList_nil]
    rw [hzero]
    simpa only [Finset.range_zero, Finset.prod_empty] using
      (ActualRegularCutHistory.nil (T := T) (v := v) (hv := hv)
        (S₀ := zeroHomogeneousIdeal (k := k) (σ := σ)))
  | succ j ih =>
    have hjlt : j < gs.length := by omega
    let S := homogeneousListPrefix gs degrees hhom j
    let F : RegularPrefixCut T v hv S :=
      { polynomial := gs[j]
        polynomialDegree := degrees ⟨j,hjlt⟩
        positiveDegree := homogeneous_degrees_pos_of_local_regular T gs degrees hhom hreg ⟨j,hjlt⟩
        homogeneous := by simpa only [Fin.getElem_fin] using hhom ⟨j,hjlt⟩
        avoidsParent := fun P =>
          local_regular_list_avoids_parent T gs hreg j hjlt P.val P.property.1 P.property.2
        dimensionIndex := Fintype.card σ - j - 2
        parentDegree := by
          intro P
          rw [homogeneous_prefix_hilbert_degree T v hv gs degrees hhom hreg hlen j (by omega) P]
          omega
        localDimension := fun Q => W29.regularPrefix_local_cut_dimension_one T Q.val Q.property.2
          gs hreg j hjlt Q.property.1
        regularAtChild := fun Q => W16.regularPrefix_quotientMul_injective T Q.val Q.property.2
          gs hreg j hjlt }
    have hnext : F.next = homogeneousListPrefix gs degrees hhom (j+1) := by
      apply Subtype.ext
      exact (homogeneousListPrefix_succ gs degrees hhom j hjlt).symm
    have hs := ActualRegularCutHistory.step (ih (by omega)) F
    rw [hnext] at hs
    simpa only [Finset.prod_range_succ, degreeAt, dite_eq_left hjlt] using hs

theorem homogeneous_local_regular_bezout
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ)
    (hT : T ∈ (Ideal.ofList gs).minimalPrimes) :
    Module.length (Localization.AtPrime T)
      (Localization.AtPrime T ⧸ (Ideal.ofList gs).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))) ≤
      ((∏ i ∈ Finset.range gs.length, degreeAt degrees i : ℕ) : ℕ∞) := by
  have hh := homogeneous_list_actual_history T v hv gs degrees hhom hreg hlen gs.length le_rfl
  have hT' : T ∈ (homogeneousListPrefix gs degrees hhom gs.length).val.minimalPrimes := by
    simpa only [homogeneousListPrefix, List.take_length] using hT
  have hbound := hh.local_length_bound (⟨T,hT',le_rfl⟩ :
    RetainedMinimalPrime (homogeneousListPrefix gs degrees hhom gs.length).val T)
  change Module.length (Localization.AtPrime T)
    (Localization.AtPrime T ⧸ (Ideal.ofList (gs.take gs.length)).map
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))) ≤
      ((∏ i ∈ Finset.range gs.length, degreeAt degrees i : ℕ) : ℕ∞) at hbound
  have hlength := congrArg
    (fun js : List (MvPolynomial σ k) =>
      Module.length (Localization.AtPrime T)
        (Localization.AtPrime T ⧸ (Ideal.ofList js).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (List.take_length (l := gs))
  exact hlength.symm.le.trans hbound

end PiExponentJets.W22

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.AffineLocalRegularBezout
section
namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
open PiExponentSiegel.W17.ConeLocalLength
open scoped BigOperators Classical

theorem span_range_list_get {R : Type*} [CommSemiring R] (gs : List R) :
    Ideal.span (Set.range gs.get) = Ideal.ofList gs := by
  congr 1
  ext x
  exact List.mem_iff_get.symm

theorem span_range_map_list_get {R S : Type*} [CommSemiring S]
    (gs : List R) (f : R → S) :
    Ideal.span (Set.range (fun i => f (gs.get i))) = Ideal.ofList (gs.map f) := by
  congr 1
  ext x
  change (∃ i, f (gs.get i) = x) ↔ x ∈ gs.map f
  constructor
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨gs.get i,List.mem_iff_get.mpr ⟨i,rfl⟩,rfl⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i,rfl⟩

theorem finiteLength_localized_minimal_quotient
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I P : Ideal R) [P.IsPrime] (hP : P ∈ I.minimalPrimes) :
    IsFiniteLength (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) := by
  let L := Localization.AtPrime P
  let J := I.map (algebraMap R L)
  have hrad : J.radical = IsLocalRing.maximalIdeal L :=
    localized_radical_eq_maximal_of_mem_minimalPrimes I P hP
  let : J.radical.IsPrime := by rw [hrad]; infer_instance
  have hmin : IsLocalRing.maximalIdeal L ∈ J.minimalPrimes := by
    rw [← hrad]
    exact radical_mem_minimalPrimes J
  let : IsArtinianRing (L ⧸ J) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hmin
  apply Module.length_ne_top_iff.mp
  rw [Module.length_eq_of_surjective (M := L ⧸ J)
    (show Function.Surjective (algebraMap L (L ⧸ J)) from Ideal.Quotient.mk_surjective)]
  exact Module.length_ne_top

theorem affine_local_regular_list_bezout
    {k : Type} [Field k] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (gs : List (MvPolynomial (Fin n) k)) (D : ℕ)
    (hdegree : ∀ g ∈ gs, g.totalDegree ≤ D)
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime P)
      (gs.map (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))))
    (hlen : gs.length ≤ n) (hP : P ∈ (Ideal.ofList gs).minimalPrimes) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (Ideal.ofList gs).map
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))) ≤
      ((D ^ gs.length : ℕ) : ℕ∞) := by
  let hs := gs.map homogenize
  let degrees : Fin hs.length → ℕ := fun i =>
    (gs[i.val]'(by simpa only [hs,List.length_map] using i.isLt)).totalDegree
  have hhom : ∀ i : Fin hs.length, hs[i].IsHomogeneous (degrees i) := by
    intro i
    simpa only [hs, List.getElem_map, Fin.getElem_fin, degrees] using
      homogenize_isHomogeneous (gs[i.val]'(by simpa only [hs,List.length_map] using i.isLt))
  have hconeReg := homogenized_list_regular_at_cone k (Fin n) P gs hreg
  have hget : P ∈ (Ideal.span (Set.range gs.get)).minimalPrimes := by
    simpa only [span_range_list_get] using hP
  have hconeMin := conePrime_minimal_over_homogenized k (Fin n) P gs.get hget
  rw [span_range_map_list_get] at hconeMin
  have hconeLen : hs.length < Fintype.card (Option (Fin n)) := by
    simp only [hs,List.length_map,Fintype.card_option,Fintype.card_fin]
    omega
  have hbound := homogeneous_local_regular_bezout (conePrime k (Fin n) P) none
    (homogenizing_coordinate_not_mem_conePrime k (Fin n) P)
    hs degrees hhom hconeReg hconeLen hconeMin
  have hfinite := finiteLength_localized_minimal_quotient
    (Ideal.span (Set.range gs.get)) P hget
  have hlength := homogenized_cone_local_length_eq k (Fin n) P gs.get hfinite
  rw [span_range_list_get, span_range_map_list_get] at hlength
  have hprod : (∏ i ∈ Finset.range hs.length, degreeAt degrees i) ≤ D ^ gs.length := by
    calc
      _ ≤ ∏ _i ∈ Finset.range hs.length, D := by
        apply Finset.prod_le_prod
        intro i hi
        have hi' : i < hs.length := Finset.mem_range.mp hi
        simp only [degreeAt,dite_eq_left hi',degrees]
        exact hdegree _ (List.getElem_mem _)
      _ = D ^ gs.length := by simp only [Finset.prod_const,Finset.card_range,hs,List.length_map]
  calc
    _ = Module.length (Localization.AtPrime (conePrime k (Fin n) P))
      (Localization.AtPrime (conePrime k (Fin n) P) ⧸ (Ideal.ofList hs).map
        (algebraMap (MvPolynomial (Option (Fin n)) k)
          (Localization.AtPrime (conePrime k (Fin n) P)))) := hlength.symm
    _ ≤ ((∏ i ∈ Finset.range hs.length, degreeAt degrees i : ℕ) : ℕ∞) := hbound
    _ ≤ _ := by exact_mod_cast hprod

end PiExponentJets.W22

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.LocalBezout
section
namespace OAI

namespace PiExponent

open PiExponentJets.W22

theorem localIsolatedBezout
    (k : Type) [Field k] [Infinite k] (n : ℕ)
    {J : Type*} (f : J → MvPolynomial (Fin n) k) (D h : ℕ)
    (hdegree : ∀ j, (f j).totalDegree ≤ D)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (hminimal : P ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hheight : P.height = (h : ℕ∞)) (hbound : h ≤ n) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (Ideal.span (Set.range f)).map
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))) ≤
      ((D ^ h : ℕ) : ℕ∞) := by
  have hrad := localized_radical_eq_maximal_of_mem_minimalPrimes
    (Ideal.span (Set.range f)) P hminimal
  obtain ⟨cs, _hcslength, hgslen, hgsdegree, hgscontained, hgsreg, hgsrad⟩ :=
    PiExponentSiegel.W58.polynomialLocal_exists_degree_bounded_regular_parameters
      k n P f D h hdegree hheight hrad
  let gs := cs.map (Finsupp.linearCombination k f)
  have hlen : gs.length = h := hgslen
  have hgsmin : P ∈ (Ideal.ofList gs).minimalPrimes :=
    mem_minimalPrimes_of_localized_radical (Ideal.ofList gs) P hgsrad
  have hselected := affine_local_regular_list_bezout n P gs D
    hgsdegree hgsreg (hlen.le.trans hbound) hgsmin
  have htransfer := ideal_quotient_length_le_of_bound
    (Ideal.map_mono hgscontained) hselected
  simpa only [hlen] using htransfer

end PiExponent

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.WeightedBezoutBound
section
namespace OAI

open scoped BigOperators
namespace PiExponent.WeightedBezout

noncomputable def pointLength {k : Type*} [Field k] {n : ℕ}
    (a : Fin n → k) (I : Ideal (MvPolynomial (Fin n) k)) : ℕ∞ :=
  Module.length (Localization.AtPrime (pointIdeal a))
    (Localization.AtPrime (pointIdeal a) ⧸ I.map
      (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime (pointIdeal a))))

theorem pointLength_translatedPowerSubstitution {k : Type*} [Field k] {n : ℕ}
    (a : Fin n → k) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (I : Ideal (MvPolynomial (Fin n) k)) :
    pointLength (0 : Fin n → k) (I.map (translatedPowerSubstitution w a).toRingHom) =
      pointLength a I * ((∏ i, w i : ℕ) : ℕ∞) :=
  RamifiedLocalLength.translatedPowerLocal_quotient_length w a hw I

theorem finite_length_of_rank_bound {L : ℕ∞} {r B : ℕ}
    (hr : 0 < r) (h : L * (r : ℕ∞) ≤ (B : ℕ∞)) :
    ∃ l : ℕ, L = (l : ℕ∞) ∧ l * r ≤ B := by
  have hfin : L ≠ ⊤ := by
    intro ht
    have hr0 : (r : ℕ∞) ≠ 0 := by exact_mod_cast hr.ne'
    rw [ht, ENat.top_mul hr0] at h
    exact (ENat.natCast_ne_top B) (top_le_iff.mp h)
  refine ⟨L.toNat, (ENat.natCast_toNat hfin).symm, ?_⟩
  have hn : ((L.toNat * r : ℕ) : ℕ∞) ≤ B := by
    simpa only [Nat.cast_mul, ENat.natCast_toNat hfin] using h
  exact_mod_cast hn

theorem weighted_bound_of_scaled_natural {n M L B : ℕ}
    (ρ : Fin n → ℝ) (w : Fin n → ℕ) (N : ℝ)
    (hM : 0 < M) (hρ : ∀ i, 0 < ρ i)
    (hw : ∀ i, (w i : ℝ) = (M : ℝ) * ρ i)
    (hbound : L * ∏ i, w i ≤ B ^ n)
    (hdegree : (B : ℝ) ≤ (M : ℝ) * N) :
    (L : ℝ) ≤ N ^ n / ∏ i, ρ i := by
  have hp : 0 < ∏ i, ρ i := Finset.prod_pos (fun i _ => hρ i)
  have hscale : 0 < (M : ℝ) ^ n := pow_pos (by exact_mod_cast hM) _
  have hprod : (∏ i, (w i : ℝ)) = (M : ℝ) ^ n * ∏ i, ρ i := by
    simp_rw [hw]
    rw [Finset.prod_mul_distrib]
    simp
  apply (le_div_iff₀ hp).mpr
  apply (mul_le_mul_iff_right₀ hscale).mp
  calc
    (M : ℝ) ^ n * ((L : ℝ) * ∏ i, ρ i) = (L : ℝ) * ∏ i, (w i : ℝ) := by
      rw [hprod]
      ring
    _ ≤ (B : ℝ) ^ n := by exact_mod_cast hbound
    _ ≤ ((M : ℝ) * N) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg B) hdegree n
    _ = (M : ℝ) ^ n * N ^ n := by rw [mul_pow]

theorem weight_product_comparison {n : ℕ} (ρ κ : Fin n → ℝ) (ε N L : ℝ)
    (hρ : ∀ i, 0 < ρ i) (hκ : ∀ i, 0 < κ i) (hε : 0 < ε) (hN : 0 < N)
    (hlower : (ε * N) ^ n / ((n.factorial : ℝ) * ∏ i, κ i) ≤ L)
    (hupper : L ≤ N ^ n / ∏ i, ρ i) :
    (∏ i, ρ i) ≤ (n.factorial : ℝ) * (∏ i, κ i) / ε ^ n := by
  have hA : 0 < ∏ i, ρ i := Finset.prod_pos (fun i _ => hρ i)
  have hB : 0 < (n.factorial : ℝ) * ∏ i, κ i :=
    mul_pos (by exact_mod_cast Nat.factorial_pos n) (Finset.prod_pos (fun i _ => hκ i))
  have h := (div_le_div_iff₀ hB hA).mp (hlower.trans hupper)
  rw [mul_pow] at h
  apply (le_div_iff₀ (pow_pos hε n)).mpr
  apply (mul_le_mul_iff_right₀ (pow_pos hN n)).mp
  calc
    N ^ n * ((∏ i, ρ i) * ε ^ n) = ε ^ n * N ^ n * ∏ i, ρ i := by ring
    _ ≤ N ^ n * ((n.factorial : ℝ) * ∏ i, κ i) := h

theorem pointLength_mul_le_of_substituted_degree
    (k : Type) [Field k] [Infinite k] {n : ℕ} {J : Type*}
    (f : J → MvPolynomial (Fin n) k) (a : Fin n → k)
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ)
    (hdegree : ∀ j, (translatedPowerSubstitution w a (f j)).totalDegree ≤ D)
    (hminimal : pointIdeal a ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    pointLength a (Ideal.span (Set.range f)) * (∏ i, w i : ℕ) ≤ (D ^ n : ℕ) := by
  let I := Ideal.span (Set.range f)
  let g : J → MvPolynomial (Fin n) k := fun j => translatedPowerSubstitution w a (f j)
  have hmap : I.map (translatedPowerSubstitution w a).toRingHom =
      Ideal.span (Set.range g) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hminimal0 := origin_minimalPrimes_map w a hw I hminimal
  rw [hmap] at hminimal0
  have hheight := PiExponentSiegelAux.W09.polynomialMaximal_height k n
    (pointIdeal (0 : Fin n → k))
  have hb := PiExponent.localIsolatedBezout k n g D n hdegree
    (pointIdeal (0 : Fin n → k)) hminimal0 hheight le_rfl
  rw [← hmap] at hb
  rw [RamifiedLocalLength.translatedPowerLocal_quotient_length w a hw I] at hb
  exact hb

theorem pointLength_mul_le
    (k : Type) [Field k] [Infinite k] {n : ℕ} {J : Type*}
    (f : J → MvPolynomial (Fin n) k) (a : Fin n → k)
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ)
    (hdegree : ∀ j, (f j).weightedTotalDegree w ≤ D)
    (hminimal : pointIdeal a ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    pointLength a (Ideal.span (Set.range f)) * (∏ i, w i : ℕ) ≤ (D ^ n : ℕ) :=
  pointLength_mul_le_of_substituted_degree k f a w hw D
    (fun j => (translatedPowerSubstitution_totalDegree w a (f j)).trans (hdegree j))
    hminimal

theorem rational_pointLength_bound
    (k : Type) [Field k] [Infinite k] {n : ℕ} {J : Type*}
    (f : J → MvPolynomial (Fin n) k) (a : Fin n → k)
    (ρ : Fin n → ℚ) (hρ : ∀ i, 0 < ρ i) (N : ℝ) (hN : 0 ≤ N)
    (hdegree : ∀ j, ∀ d ∈ (f j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (ρ i : ℝ)) ≤ N)
    (hminimal : pointIdeal a ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ∃ L : ℕ, pointLength a (Ideal.span (Set.range f)) = (L : ℕ∞) ∧
      (L : ℝ) ≤ N ^ n / ∏ i, (ρ i : ℝ) := by
  classical
  obtain ⟨M, hM, w, hw, hweights⟩ := positive_rational_weights_common_denominator ρ hρ
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hscale : ∀ i, (w i : ℝ) = (M : ℝ) * (ρ i : ℝ) := by
    intro i
    rw [hweights i]
    field_simp
  have hMN : 0 ≤ (M : ℝ) * N := mul_nonneg hMreal.le hN
  let D : ℕ := ⌊(M : ℝ) * N⌋₊
  have hD : ∀ j, (translatedPowerSubstitution w a (f j)).totalDegree ≤ D := by
    intro j
    apply (Nat.le_floor_iff hMN).mpr
    exact translatedPowerSubstitution_totalDegree_real w a
      (fun i => (ρ i : ℝ)) M N hMreal.le hMN hscale (f j) (hdegree j)
  have hbound := pointLength_mul_le_of_substituted_degree k f a w hw D hD hminimal
  have hprod : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hw i)
  obtain ⟨L, hL, hLbound⟩ := finite_length_of_rank_bound hprod hbound
  refine ⟨L, hL, ?_⟩
  exact weighted_bound_of_scaled_natural (fun i => (ρ i : ℝ)) w N hM
    (fun i => by exact_mod_cast hρ i) hscale hLbound (Nat.floor_le hMN)

end PiExponent.WeightedBezout

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.BlowupJetReesReduction
section
namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eventual_blowup_jetRestriction_surjective_of_affine_recovery
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A))
    (hrecover : ∀ U : X.affineOpens, ∃ N, ∀ n, N ≤ n → Function.Bijective
      ((ExceptionalRecoveryMap.ordinaryMap (PiExponentSeshadri.BlowupGluing.projection I)
        I (PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I)
        (PiExponentSeshadri.BlowupGluing.exceptionalInclusion I)
        (PiExponentSeshadri.BlowupGluing.exceptional_presents I) n).app U.1)) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : X.IsSeparated := ⟨by
    have h : IsSeparated (p ≫ terminal.from (Spec (CommRingCat.of R))) := inferInstance
    simpa only [terminal.comp_from] using h⟩
  obtain ⟨k,U,hcover,N,hN⟩ :=
    ExceptionalRecoveryMap.eventual_comparison_of_affine_recovery
      (PiExponentSeshadri.BlowupGluing.projection I) I
      (PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I)
      (PiExponentSeshadri.BlowupGluing.exceptionalInclusion I)
      (PiExponentSeshadri.BlowupGluing.exceptional_presents I) A hrecover
  exact eventual_blowup_jetRestriction_surjective_of_section_comparison
    p I A hample (fun i => (U i).1) (fun i => (U i).2) hcover ⟨N,hN⟩

end
end PiExponent.BlowupJetSurjectivity

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.AffineReesCanonicalRecovery
section
namespace OAI

noncomputable section
namespace PiExponent.AffineReesCanonicalRecovery
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.ReesGrading PiExponentSeshadri.IdealPullback
open CanonicalRecoveryProperties
attribute [local irreducible] affineBlowup projection exceptionalLineBundle exceptionalInclusion
  ReesSheafCechRecovery.ordinaryGlobalSection

theorem eventually_comap_bijective {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ComapBijective (projection I) (specIdeal (I^n)) ⊤ := by
  classical
  obtain ⟨m,a,ha⟩ := IdealFiniteGenerators.exists_generators I
  obtain ⟨N,hN⟩ := ReesSheafCechRecovery.eventually_recovery_and_cohomology I a ha
  refine ⟨N, ?_⟩
  intro n hn
  exact (CanonicalAffineRecovery.power_bijective_iff_comap I (projection I)
    (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I) n
    (ReesSheafCechRecovery.ordinaryGlobalSection I a ha n)
    (ReesSheafCechRecovery.ordinaryGlobalSection_inclusion I a ha n)).mp (hN n hn).1

end PiExponent.AffineReesCanonicalRecovery

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.GlobalReesCanonicalRecovery
section
namespace OAI

noncomputable section
namespace PiExponent.GlobalReesRecoveryComparison
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.BlowupGluing
open CanonicalRecoveryProperties

theorem eventually_ordinaryMap_app_bijective {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      OrdinaryBijective (projection I) I (exceptionalLineBundle I)
        (exceptionalInclusion I) (exceptional_presents I) n U.1 := by
  let : IsAffine U.1.toScheme := U.2
  let : IsNoetherianRing Γ(U.1.toScheme,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U.1.toScheme⟩
  obtain ⟨N,hN⟩ := AffineReesCanonicalRecovery.eventually_comap_bijective (affineCenterIdeal I U)
  exact ⟨N, fun n hn => (ordinary_iff_comap (projection I) I
    (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I) n U.1).mpr
      ((comap_app_bijective_iff_affine I U n).mpr (hN n hn))⟩

end PiExponent.GlobalReesRecoveryComparison

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.BlowupJetSurjectivityComplete
section
namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eventual_blowup_jetRestriction_surjective
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A)) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact eventual_blowup_jetRestriction_surjective_of_affine_recovery p I A hample
    (fun U => GlobalReesRecoveryComparison.eventually_ordinaryMap_app_bijective I U)

end
end PiExponent.BlowupJetSurjectivity

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveFiniteCoordinates
section
namespace OAI

noncomputable section

namespace PiExponent

namespace CohomologyFiniteness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open GeometrySupport.ProjectiveCoordinateFinite
attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} {σ : Type} [Fintype σ] [Nonempty σ]

theorem finiteIndex_coordinateBundle_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : σ → (structureSheaf X ⟶ L.sheaf))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade ℂ σ))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) : CohomologyFinite p M q := by
  let e := Fintype.equivFin σ
  let t : Fin (Fintype.card σ) → (structureSheaf X ⟶ L.sheaf) := fun i => s (e.symm i)
  have ht : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (t i)) = ⊤ :=
    (Equiv.iSup_comp (g := fun j => PiExponentSeshadri.SectionOpens.isoOpen (s j)) e.symm).trans hc
  exact CoherentProjectiveFinite.coherent_cohomology_finite_of_inverse_powers
    p L (Fintype.card σ) Fintype.card_pos t ht
    (fun i => GeometrySupport.ProjectiveTupleCharts.coordinateOpen_isAffine L.sheaf s (baseScalars p) hc f hf (e.symm i))
    (inversePower_cohomology_finite L s (baseScalars p) hc f hf) M q

end CohomologyFiniteness

namespace ProjectiveFiniteCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveO1 CohomologyFiniteness
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] ProjectiveO1.lineBundle ProjectiveO1.coordinateCocycle
  ProjectiveO1.coordinateSection sectionsMorphism CoordinateAtlas.morphism atlasOfFramedSections
  CohomologyFinite
variable {X : Scheme.{0}} {σ : Type} [Finite σ] [Nonempty σ]

theorem projectiveSpace_cohomology_finite
    (M : (projectiveSpace ℂ σ).Modules) [M.IsFinitePresentation] (q : ℕ) :
    CohomologyFinite (polynomialProjectiveProjection ℂ σ) M q := by
  let : Fintype σ := Fintype.ofFinite σ
  have hid : sectionsMorphism
      (X := projectiveSpace ℂ σ) (K := ℂ) (σ := σ)
      (M := (lineBundle (R := ℂ) (σ := σ)).sheaf)
      (baseScalars (polynomialProjectiveProjection ℂ σ))
      (coordinateSection (R := ℂ) (σ := σ))
      (coordinateSection_cover (R := ℂ) (σ := σ)) =
      (Iso.refl (projectiveSpace ℂ σ)).hom :=
    coordinate_sectionsMorphism_identity (R := ℂ) (σ := σ)
  exact finiteIndex_coordinateBundle_finite (X := projectiveSpace ℂ σ)
    (polynomialProjectiveProjection ℂ σ)
    (lineBundle (R := ℂ) (σ := σ)) (coordinateSection (R := ℂ) (σ := σ))
    (coordinateSection_cover (R := ℂ) (σ := σ))
    (Iso.refl (projectiveSpace ℂ σ)) hid M q

theorem projectiveEmbedding_cohomology_finite
    (i : X ⟶ projectiveSpace ℂ σ) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q)
      (baseScalars (i ≫ polynomialProjectiveProjection ℂ σ))
    FiniteDimensional ℂ (cohomology M q) := by
  exact finiteDimensional (i ≫ polynomialProjectiveProjection ℂ σ) M q
    (closedPushforward_finite i (polynomialProjectiveProjection ℂ σ) M q
      (projectiveSpace_cohomology_finite ((Scheme.Modules.pushforward i).obj M) q))

theorem projectiveOver_cohomology_finite (p : X ⟶ Spec (CommRingCat.of ℂ))
    (i : X ⟶ projectiveSpace ℂ σ) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ σ = p)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  subst p
  exact projectiveEmbedding_cohomology_finite i M q

end ProjectiveFiniteCoordinates

end PiExponent

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.AmpleCohomologyFinite
section
namespace OAI

noncomputable section
namespace PiExponent.AmpleCohomologyFinite
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}

theorem projectiveBase_eq_polynomialProjectiveProjection
    {R σ : Type} [CommRing R] :
    projectiveBase (K := R) (σ := σ) = polynomialProjectiveProjection R σ := by
  rfl

theorem cohomology_finite_of_ample [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨d, hd, σ, hσ, s, hs, hclosed⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype σ := hσ
  have : Nonempty σ := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have hx : x ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
      rw [hs]
      trivial
    obtain ⟨i, -⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  let k : ℂ →+* Γ(X, ⊤) := baseScalars p
  let i : X ⟶ ProjectiveO1.projectiveSpace ℂ σ := sectionsMorphism k s hs
  have : IsClosedImmersion i := hclosed
  have hover : i ≫ polynomialProjectiveProjection ℂ σ = p := by
    rw [← projectiveBase_eq_polynomialProjectiveProjection]
    exact (sectionsMorphism_over k s hs).trans (toSpec_scalarMap p)
  exact ProjectiveFiniteCoordinates.projectiveOver_cohomology_finite p i hover M q

end PiExponent.AmpleCohomologyFinite

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.AmpleCurveDegreePositive
section
namespace OAI

noncomputable section
namespace PiExponent.CurveDegree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}

theorem exists_ample_section_with_zero [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : GlobalSections X (L.pow n).sheaf,
      s ≠ 0 ∧ ∃ y : X, y ∉ sectionOpen X s := by
  classical
  have : Nontrivial X := by
    by_contra h
    have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
    have hz := topologicalKrullDim_zero_of_discreteTopology X
    rw [hdim] at hz
    norm_num at hz
  obtain ⟨y, hy⟩ := exists_ne (genericPoint X)
  have hclosed := CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint X hdim.le y hy
  let U : X.Opens := ⟨({y} : Set X)ᶜ, hclosed.isOpen_compl⟩
  have hη : genericPoint X ∈ U := by
    change genericPoint X ≠ y
    exact Ne.symm hy
  obtain ⟨n, hn, s, hsη, hsub, -⟩ := hL (genericPoint X) U hη
  refine ⟨n, hn, s, section_ne_zero_of_mem_isoOpen (L.pow n) s (genericPoint X) hsη,
    y, ?_⟩
  intro hys
  exact hsub hys rfl

theorem finite_nonempty_euler_pos [Finite X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] (d : ℕ) :
    0 < eulerCharacteristic p d (structureSheaf X) := by
  classical
  let : Algebra ℂ Γ(X, ⊤) := (baseScalars p).toAlgebra
  have : FiniteDimensional ℂ Γ(X, ⊤) := proper_finite_functions p
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have : Nontrivial Γ(X, ⊤) := (X.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  rw [proper_finite_euler]
  change (0 : ℤ) < (Module.finrank ℂ Γ(X, ⊤) : ℤ)
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := Γ(X, ⊤)))

theorem section_euler_degree_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (hzero : ∃ y : X, y ∉ sectionOpen X s)
    (hfiniteO : ∀ n ≤ 1,
      letI := Module.compHom (cohomology (structureSheaf X) n) (baseScalars p)
      FiniteDimensional ℂ (cohomology (structureSheaf X) n))
    (hfiniteL : ∀ n ≤ 1,
      letI := Module.compHom (cohomology L.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology L.sheaf n))
    [Subsingleton (cohomology (structureSheaf X) 2)] :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) := by
  classical
  have hsMono : Mono s := L.mono_section s hs
  let I := zeroIdeal L s
  have hI : I ≠ ⊥ := zeroIdeal_ne_bot L s hs
  let : Finite I.subscheme := finite_subscheme_of_curve p hdim I hI
  let : Fintype I.subscheme := Fintype.ofFinite _
  obtain ⟨y, hy⟩ := hzero
  have hyI : y ∈ I.support := by
    change y ∈ ((zeroIdeal L s).support : Set X)
    rw [zeroIdeal_support]
    exact hy
  have hyrange : y ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hyI
  obtain ⟨z, -⟩ := hyrange
  have : Nonempty I.subscheme := ⟨z⟩
  have heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ f : (L.pow 0).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (f.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map s ≫ e.hom))} := by
    intro x
    obtain ⟨U, hx, ⟨e⟩, -⟩ := common_affine_frames L L x
    refine ⟨U, hx, Scheme.Modules.restrictUnitIso U.1.ι, e, ?_⟩
    simpa only [coefficient, restrictSection, Category.assoc] using! zeroIdeal_on_frame L s U e
  have : Subsingleton (cohomology (L.pow 0).sheaf 2) := by
    change Subsingleton (cohomology (structureSheaf X) 2)
    infer_instance
  have hdegree := @CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
    X inferInstance p inferInstance hdim (L.pow 0) L s hsMono I hI heq hfiniteO hfiniteL inferInstance
  change eulerCharacteristic p 1 L.sheaf -
    eulerCharacteristic p 1 (structureSheaf X) = _ at hdegree
  have hsum := proper_finite_euler_eq_sum_stalk_lengths (I.subschemeι ≫ p) 1
  have hpos := finite_nonempty_euler_pos (I.subschemeι ≫ p) 1
  rw [hdegree]
  rwa [hsum] at hpos

theorem ample_euler_degree_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X = 1)
    (L : LineBundle X) (hL : L.IsAmple)
    (hfinite : FiniteLineCohomology p) :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) := by
  have hH2 : LineCohomologyTwoZero X := by
    intro M
    exact ⟨fun a b =>
      (NumericalAmpleness.lineBundle_cohomology_zero_of_dimension_le 1 p L hL M
        hdim.le 2 (by omega) a).trans
      (NumericalAmpleness.lineBundle_cohomology_zero_of_dimension_le 1 p L hL M
        hdim.le 2 (by omega) b).symm⟩
  obtain ⟨n, hn, s, hs, hzero⟩ := exists_ample_section_with_zero hdim L hL
  have : Subsingleton (cohomology (structureSheaf X) 2) := hH2 (L.pow 0)
  have hpos := section_euler_degree_pos p hdim.le (L.pow n) s hs hzero
    (hfinite (L.pow 0)) (hfinite (L.pow n))
  rw [power_euler p hdim.le L hL hfinite hH2 L n] at hpos
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  exact (mul_pos_iff_of_pos_left hnz).mp hpos

theorem finite_line_cohomology_of_ample [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) : FiniteLineCohomology p := by
  intro M q _
  let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation M
  exact AmpleCohomologyFinite.cohomology_finite_of_ample p H hH M.sheaf q

theorem euler_degree_pos_of_ample [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) :=
  ample_euler_degree_pos p hdim L hL (finite_line_cohomology_of_ample p L hL)

end PiExponent.CurveDegree

namespace PiExponent.NumericalAmpleness
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry

theorem curveDegree_pos_of_ample
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (hL : L.IsAmple) (C : IntegralCurve X) :
    0 < curveDegree p L C := by
  exact CurveDegree.euler_degree_pos_of_ample (C.embedding ≫ p) C.dimension
    (L.pullback C.embedding) (LineBundle.IsAmple.pullback_closedImmersion L hL C.embedding)

end PiExponent.NumericalAmpleness

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.AmpleFiniteProjectiveEmbedding
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.ProjectiveO1
variable {X : Scheme.{0}}

theorem ample_finite_projective_embedding [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) :
    ∃ r : ℕ, ∃ i : X ⟶ projectiveSpace ℂ (Fin (r+1)),
      IsClosedImmersion i ∧ i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨n, _, σ, hσ, s, hs, hc⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype σ := hσ
  have hne : Nonempty σ := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have hx : x ∈ ⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i) := by
      rw [hs]
      trivial
    obtain ⟨i, _⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr hne
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  let e : Fin (r+1) ≃ σ := ((Fintype.equivFin σ).trans (finCongr hr)).symm
  let t : Fin (r+1) → GlobalSections X (modulePow X H.sheaf n) := s ∘ e
  have ht : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (t i)) = ⊤ :=
    (e.iSup_comp (g := fun j => PiExponentSeshadri.SectionOpens.isoOpen (s j))).trans hs
  let k := baseScalars p
  let : IsClosedImmersion (sectionsMorphism k s hs) := hc
  let i : X ⟶ projectiveSpace ℂ (Fin (r+1)) := sectionsMorphism k t ht
  have hclosed : IsClosedImmersion i := sectionsMorphism_reindex_closed k s hs e ht
  refine ⟨r, i, hclosed, ?_⟩
  rw [← AmpleCohomologyFinite.projectiveBase_eq_polynomialProjectiveProjection]
  exact (sectionsMorphism_over k t ht).trans (toSpec_scalarMap p)

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.IntegralComponentAmple
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

theorem isAmple_of_integral_closed_restrictions [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L H : LineBundle X) (hH : H.IsAmple)
    (hints : ∀ {Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ X) [IsClosedImmersion j],
      (L.pullback j).IsAmple) : L.IsAmple := by
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds X)
  have hI : I.support = ⊤ := by
    ext x
    simp only [I, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  let : IsNoetherian I.subscheme := {}
  let : IsReduced I.subscheme := isReduced_vanishingIdeal_subscheme ⊤
  apply LineBundle.isAmple_of_fullSupport p I hI L
  apply ReducedComponentAmple.isAmple_of_reduced_components (I.subschemeι ≫ p)
    (L.pullback I.subschemeι) (H.pullback I.subschemeι)
    (hH.pullback_closedImmersion H I.subschemeι)
  intro C
  let j := CurveCycle.reducedComponentι I.subscheme C
  have hc : (L.pullback (j ≫ I.subschemeι)).IsAmple := hints (j ≫ I.subschemeι)
  exact AmpleIso.isAmple_of_sheaf_iso _ _
    ((Scheme.Modules.pullbackComp j I.subschemeι).app L.sheaf).symm hc

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.ProjectiveSpaceFinite
section
namespace OAI

namespace PiExponent.ProjectiveSpaceFinite
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveO1 CohomologyFiniteness
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] ProjectiveO1.lineBundle ProjectiveO1.coordinateCocycle
  ProjectiveO1.coordinateSection sectionsMorphism CoordinateAtlas.morphism atlasOfFramedSections
  CohomologyFinite
variable {X : Scheme.{0}}

theorem projectiveSpace_cohomology_finite (r : ℕ)
    (M : (projectiveSpace ℂ (Fin (r+1))).Modules) [M.IsFinitePresentation] (q : ℕ) :
    CohomologyFinite (polynomialProjectiveProjection ℂ (Fin (r+1))) M q := by
  have hid : sectionsMorphism
      (X := projectiveSpace ℂ (Fin (r+1))) (K := ℂ) (σ := Fin (r+1))
      (M := (lineBundle (R := ℂ) (σ := Fin (r+1))).sheaf)
      (baseScalars (polynomialProjectiveProjection ℂ (Fin (r+1))))
      (coordinateSection (R := ℂ) (σ := Fin (r+1))) coordinateSection_cover =
      (Iso.refl (projectiveSpace ℂ (Fin (r+1)))).hom := by
    change sectionsMorphism
      (M := (lineBundle (R := ℂ) (σ := Fin (r+1))).sheaf)
      (baseScalars (polynomialProjectiveProjection ℂ (Fin (r+1))))
      (coordinateSection (R := ℂ) (σ := Fin (r+1)))
      (coordinateSection_cover (R := ℂ) (σ := Fin (r+1))) =
        𝟙 (projectiveSpace ℂ (Fin (r+1)))
    exact coordinate_sectionsMorphism_identity (R := ℂ) (σ := Fin (r+1))
  exact coordinateBundle_finite (X := projectiveSpace ℂ (Fin (r+1)))
    (polynomialProjectiveProjection ℂ (Fin (r+1)))
    (lineBundle (R := ℂ) (σ := Fin (r+1))) (r+1) (Nat.succ_pos r)
    (coordinateSection (R := ℂ) (σ := Fin (r+1)))
    (coordinateSection_cover (R := ℂ) (σ := Fin (r+1)))
    (Iso.refl (projectiveSpace ℂ (Fin (r+1)))) hid M q

theorem projectiveEmbedding_cohomology_finite (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q)
      (baseScalars (i ≫ polynomialProjectiveProjection ℂ (Fin (r+1))))
    FiniteDimensional ℂ (cohomology M q) := by
  exact finiteDimensional (i ≫ polynomialProjectiveProjection ℂ (Fin (r+1))) M q
    (closedPushforward_finite i (polynomialProjectiveProjection ℂ (Fin (r+1))) M q
      (projectiveSpace_cohomology_finite r ((Scheme.Modules.pushforward i).obj M) q))

theorem projectiveOver_cohomology_finite (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  subst p
  exact projectiveEmbedding_cohomology_finite r i M q

end
end PiExponent.ProjectiveSpaceFinite

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.NakaiEffectivity
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Filter
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}

theorem exists_nonzero_power_section_of_euler_growth
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : ∀ I : X.IdealSheafData, topologicalKrullDim I.subscheme ≤ d →
      (L.pullback I.subschemeι).IsAmple)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p (d+1) (L.pow n).sheaf) atTop atTop) :
    ∃ a : ℕ, 0 < a ∧ ∃ s : GlobalSections X (L.pow a).sheaf, s ≠ 0 := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨b,G,hG,G',hG'⟩ := exists_common_tensor_generators H L hH
  let := hG
  let := hG'
  let B := H.pow b
  obtain ⟨k,u,hu⟩ := GeneratorsSectionCover.exists_fin_section_cover B G
  obtain ⟨k',v,hv⟩ := GeneratorsSectionCover.exists_fin_section_cover (L.tensor B) G'
  obtain ⟨s,hs⟩ := exists_mono_section_of_finite_cover p (L.tensor B) v hv
  obtain ⟨t,ht⟩ := exists_mono_section_of_finite_cover p B u hu
  let := hs
  let := ht
  have hD := hlower (zeroIdeal (L.tensor B) s)
    (regular_sectionZero_dimension_le (L.tensor B) s d hdim)
  have hE := hlower (zeroIdeal B t) (regular_sectionZero_dimension_le B t d hdim)
  have heuler (n : ℕ) : eulerCharacteristic p (d+1) ((L.pow n).tensor (H.pow 0)).sheaf =
      eulerCharacteristic p (d+1) (L.pow n).sheaf :=
    eulerCharacteristic_iso p (moduleTensorRightUnit (L.pow n).sheaf) (d+1)
  have hgrowth' : Tendsto
      (fun n => eulerCharacteristic p (d+1) ((L.pow n).tensor (H.pow 0)).sheaf) atTop atTop := by
    simpa only [heuler] using hgrowth
  have hsections := eventually_nonzero_mixedPower_sections_of_growth p L B (H.pow 0)
    s t hD hE (d+1) (by omega) hgrowth'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsections
  obtain ⟨σ,hσ⟩ := hN (N+1) (by omega)
  let e := moduleTensorRightUnit (L.pow (N+1)).sheaf
  refine ⟨N+1,by omega,σ ≫ e.hom,?_⟩
  intro hz
  apply hσ
  apply (cancel_mono e.hom).mp
  exact hz.trans (zero_comp (C := X.Modules) (f := e.hom)).symm

theorem exists_power_section_cover_of_euler_growth [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ PiExponent.polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : ∀ I : X.IdealSheafData, topologicalKrullDim I.subscheme ≤ d →
      (L.pullback I.subschemeι).IsAmple)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p (d+1) (L.pow n).sheaf) atTop atTop) :
    ∃ a : ℕ, 0 < a ∧ ∃ k : ℕ, ∃ s : Fin k → GlobalSections X (L.pow a).sheaf,
      (⨆ j, sectionOpen X (s j)) = ⊤ := by
  obtain ⟨a,ha,s,hs⟩ := exists_nonzero_power_section_of_euler_growth p H L hH d hdim hlower hgrowth
  let A := L.pow a
  let := A.mono_section s hs
  let j := (zeroIdeal A s).subschemeι
  have hL := hlower (zeroIdeal A s) (regular_sectionZero_dimension_le A s d hdim)
  have hA : (A.pullback j).IsAmple :=
    PiExponent.AmpleIso.isAmple_of_sheaf_iso ((L.pullback j).pow a) (A.pullback j)
      (PiExponentSeshadri.PullbackTensor.powIso j L a).symm (hL.pow a ha)
  have hfinite (n : ℕ) : letI := Module.compHom (cohomology (A.pow n).sheaf 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology (A.pow n).sheaf 1) := by
    let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation (A.pow n)
    exact ProjectiveSpaceFinite.projectiveOver_cohomology_finite p r i hi (A.pow n).sheaf 1
  obtain ⟨N,hN⟩ := eventual_power_section_cover_of_ample_zeroDivisor p A s hfinite hA
  obtain ⟨k,t,ht⟩ := hN N le_rfl
  let e := linePowerMul L a (N+1)
  refine ⟨a*(N+1),Nat.mul_pos ha (by omega),k,fun z => t z ≫ e.hom,?_⟩
  exact (iSup_congr fun j =>
    PiExponent.AmpleIso.sectionOpen_postcomp_iso (t j) e).trans ht

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.NakaiAmpleFromSections
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective PiExponentSeshadri.Frames
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}

theorem curveDegree_eq_zero_of_sectionsMorphism_contracted
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (k : ℕ) (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ z, sectionOpen X (s z)) = ⊤)
    (C : IntegralCurve X)
    (y : ProjectiveO1.projectiveSpace ℂ (Fin k))
    (hconstant : ∀ c : C.scheme, sectionsMorphism (baseScalars p) s hs (C.embedding c) = y) :
    curveDegree p L C = 0 := by
  classical
  obtain ⟨c⟩ : Nonempty C.scheme := inferInstance
  have hc : C.embedding c ∈ ⨆ z, sectionOpen X (s z) := by rw [hs]; trivial
  obtain ⟨z,hz⟩ := Opens.mem_iSup.mp hc
  have hpre : sectionsMorphism (baseScalars p) s hs ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin k) ℂ) (MvPolynomial.X z) =
      sectionOpen X (s z) := sectionsMorphism_preimage (baseScalars p) s hs z
  have hy : y ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin k) ℂ)
      (MvPolynomial.X z) := by
    rw [← hpre] at hz
    change sectionsMorphism (baseScalars p) s hs (C.embedding c) ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin k) ℂ) (MvPolynomial.X z) at hz
    rwa [hconstant c] at hz
  have hrange : Set.range C.embedding ⊆ (sectionOpen X (s z) : Set X) := by
    rintro x ⟨c',rfl⟩
    rw [← hpre]
    change sectionsMorphism (baseScalars p) s hs (C.embedding c') ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin k) ℂ) (MvPolynomial.X z)
    rwa [hconstant c']
  let e := ConstantPullbackDegree.pullbackFrame_of_range_subset L C.embedding
    (sectionOpen X (s z)) hrange (sectionFrame (s z))
  change eulerCharacteristic (C.embedding ≫ p) 1 (L.pullback C.embedding).sheaf -
    eulerCharacteristic (C.embedding ≫ p) 1 (structureSheaf C.scheme) = 0
  rw [eulerCharacteristic_iso (C.embedding ≫ p) e 1]
  exact sub_self _

theorem isAmple_of_section_cover_of_curveDegree_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (d : ℕ) (hdim : topologicalKrullDim X ≤ d)
    (k : ℕ) (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ z, sectionOpen X (s z)) = ⊤)
    (hpositive : ∀ C : IntegralCurve X, 0 < curveDegree p L C) : L.IsAmple := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (baseScalars p))) := by
    change IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)))
    rw [toSpec_scalarMap p]
    infer_instance
  let f : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin k) :=
    sectionsMorphism (baseScalars p) s hs
  let : IsProper f := sectionsMorphism_proper (baseScalars p) s hs
  let : JacobsonSpace (ProjectiveO1.projectiveSpace ℂ (Fin k)) :=
    LocallyOfFiniteType.jacobsonSpace (polynomialProjectiveProjection ℂ (Fin k))
  let : IsFinite f := isFinite_of_no_contracted_integralCurves f d hdim (by
    intro C y hy j hj
    have hconstant (c : C.scheme) : f (C.embedding c) = y := by
      have hc : f.fiberι y (j c) ∈ Set.range (f.fiberι y) := ⟨j c,rfl⟩
      rw [f.range_fiberι] at hc
      change f (f.fiberι y (j c)) = y at hc
      have he := congrArg (fun g : C.scheme ⟶ X => g c) hj
      simpa only [Scheme.Hom.comp_apply] using he ▸ hc
    have hz := curveDegree_eq_zero_of_sectionsMorphism_contracted p L k s hs C y hconstant
    have hp := hpositive C
    omega)
  apply L.ample_of_affine_section_cover s hs
  intro z
  change IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s z))
  exact (sectionsMorphism_preimage (baseScalars p) s hs z) ▸
    (standardChart_isAffineOpen (R := ℂ) z).preimage f

end
end PiExponent.NumericalAmpleness

end OAI
end
