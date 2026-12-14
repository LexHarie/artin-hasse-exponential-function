-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B043
import OAI.Cluster.B071
import OAI.Cluster.B055
import OAI.Cluster.B042
import OAI.Cluster.B022
import OAI.NumberTheory.PiExponent.Jets.FormalAuxiliaryJet
import OAI.Cluster.B024
import OAI.Cluster.B072
import OAI.Cluster.B068
import OAI.Cluster.B062
import OAI.Cluster.B054

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveFieldRigidity
section
namespace OAI

noncomputable section
namespace PiExponent.CurveFieldRigidity

open scoped BigOperators
open PiExponentApprox PersistentWeightComparison CurveCenters CurveValuationCenter

variable {E : Type*} [Field E] [Algebra ℂ E]

def coordinateKernel {n : ℕ} (x : Fin n → E) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.aeval x).toRingHom

instance coordinateKernel_isPrime {n : ℕ} (x : Fin n → E) : (coordinateKernel x).IsPrime :=
  RingHom.ker_isPrime _

@[simp] theorem mem_coordinateKernel {n : ℕ} (x : Fin n → E)
    (p : MvPolynomial (Fin n) ℂ) : p ∈ coordinateKernel x ↔ MvPolynomial.aeval x p = 0 :=
  Iff.rfl

theorem logarithmic_coordinate_eq_one {m : ℕ}
    (x : Fin (m+1) → E) (a : Fin (m+1) → ℂ) (ha : a 0 = 1)
    (p : NormalizedPlace ℂ E) (hp : Centered x a p)
    (hheight : (coordinateKernel x).height ≤ m)
    (rho : Fin (m+1) → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin (m+1) → ℝ) (hcost : ∀ i, 0 < cost i)
    (sigma N : ℝ) (hsigma : 0 < sigma) (hN : 0 < N)
    (hrect : UniformRectangles (m+1) cost (sigma / ((m : ℝ)+2)) N)
    (F : FramePolynomial m) (hF0 : F ≠ 0)
    (hF : HasWeightedDegreeLE (fun i => (rho i : ℝ)) N F)
    (hvanish : ∀ word : List (Fin (m+1)), frameWordCost cost word ≤ sigma*N →
      MvPolynomial.aeval x (polynomialFrameWord m word F) = 0)
    (hseparated : ∀ A B : Finset (Fin (m+1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      comparisonConstant m sigma * (∏ j ∈ B, cost j) < ∏ j ∈ A, (rho j : ℝ)) :
    x 0 = 1 := by
  have hx0 : x 0 ≠ 0 := by
    intro hz
    have hc := hp.constant_coordinate 0 0 (by simpa using hz)
    rw [ha] at hc
    exact zero_ne_one hc
  have hY : MvPolynomial.X (0 : Fin (m+1)) ∉ coordinateKernel x := by
    simpa only [mem_coordinateKernel, MvPolynomial.aeval_X] using hx0
  have hepsilon : 0 < sigma / ((m : ℝ)+2) := by positivity
  have hbound : ((m : ℝ)+2) * ((sigma / ((m : ℝ)+2))*N) = sigma*N := by
    have hm : (m : ℝ)+2 ≠ 0 := by positivity
    field_simp
  obtain ⟨c, hc⟩ := CurveComponentRigidity.coordinate_constant_of_persistent_comparison
    (fun i => (rho i : ℝ)) cost (comparisonConstant m sigma)
    ((sigma / ((m : ℝ)+2))*N) (fun i => (hcost i).le) (by positivity)
    F hF0 (coordinateKernel x) inferInstance hheight hY
    (fun word hword => hvanish word (by simpa only [hbound] using hword))
    (logarithmic_persistent_comparison rho hrho cost hcost sigma N hsigma hN hrect
      F hF (coordinateKernel x) hY) hseparated
  have hxc : x 0 = algebraMap ℂ E c := by
    simpa only [mem_coordinateKernel, map_sub, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, sub_eq_zero] using hc
  have hc1 := hp.constant_coordinate 0 c hxc
  rw [ha] at hc1
  simpa only [hc1, map_one] using hxc

theorem ordinary_coordinate_constant {m n : ℕ} (hn : n ≤ m+2)
    (x : Fin n → E) (d : ℕ) (hd : d ≤ m)
    (hheight : (coordinateKernel x).height ≤ d)
    (rho : Fin n → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin n → ℝ) (hcost : ∀ i, 0 < cost i)
    (sigma N : ℝ) (hsigma : 0 < sigma) (hN : 0 < N)
    (hrect : UniformRectangles n cost (sigma / ((m : ℝ)+2)) N)
    (F : OrdinaryDerivatives.Polynomial n) (hF0 : F ≠ 0)
    (hF : WeightedSliceDegree.SupportBound (fun i => (rho i : ℝ)) N F)
    (hvanish : ∀ word : List (Fin n), DerivativeIdeals.wordCost cost word ≤ sigma*N →
      MvPolynomial.aeval x (OrdinaryDerivatives.word n word F) = 0)
    (hseparated : ∀ A B : Finset (Fin n), A.card = B.card →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      comparisonConstant m sigma * (∏ j ∈ B, cost j) < ∏ j ∈ A, (rho j : ℝ)) :
    ∃ i : Fin n, ∃ c : ℂ, x i = algebraMap ℂ E c := by
  obtain ⟨i,c,hc⟩ := WeightedCurveRigidity.ordinary_coordinate_constant hn
    rho hrho cost hcost sigma N hsigma hN hrect F hF0 hF d hd
    (coordinateKernel x) inferInstance hheight hvanish hseparated
  refine ⟨i,c,?_⟩
  simpa only [mem_coordinateKernel, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, sub_eq_zero] using hc

theorem fibre_generates {m : ℕ} (x : Fin m → E)
    (hx : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases (1 : E) x : Fin (m+1) → E)) = ⊤) :
    IntermediateField.adjoin ℂ (Set.range x) = ⊤ := by
  apply top_unique
  rw [← hx]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  cases i using Fin.cases with
  | zero => exact one_mem _
  | succ i => exact IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩

end PiExponent.CurveFieldRigidity
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.CurveDerivativeVanishing
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.CurveDerivativeVanishing

open PiExponentApprox CurveValuationCenter PlaceValuationRing CurveContactFamily

theorem cast_word_cost {ι : Type*} (v : ι → ℚ) (word : List ι) :
    (((word.map v).sum : ℚ) : ℝ) = (word.map (fun i => (v i : ℝ))).sum := by
  induction word with
  | nil => simp
  | cons i word ih => simp [ih]

theorem logarithmic_words_vanish
    {E : Type*} [Field E] [Algebra ℂ E] {m K : ℕ}
    (hres : ∀ p : NormalizedPlace ℂ E,
      Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (ring p)))
    (hfinite : ∀ f : E, Transcendental ℂ f →
      FiniteDimensional (IntermediateField.adjoin ℂ {f}) E)
    (z : Fin (m+1) → E) (c : Fin K → Fin m → ℂ)
    (hz : ∃ i, Transcendental ℂ (z i))
    (w v : Fin (m+1) → ℚ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (sigma : ℚ) (hsigma : 0 < sigma) (N : ℕ) (hN : 0 < N)
    (F : FramePolynomial m)
    (hF : HasWeightedDegreeLE (fun i => (w i : ℝ)) N F)
    (hjet : ∀ j, FormalLogJet.formalJet (c j) F ∈
      JetGeometry.rationalWeightedIdeal v (fun i => (hv i).le) ((1+3*sigma)*N))
    (hexcess : CurveContactSum.weightedDegree hfinite z w <
      (1+(sigma : ℝ)) * ∑ p ∈ places hfinite z c hz, (contact hres hfinite z c hz v p : ℝ)) :
    ∀ word : List (Fin (m+1)),
      frameWordCost (fun i => (v i : ℝ)) word ≤ (sigma : ℝ)*N →
        MvPolynomial.aeval z (polynomialFrameWord m word F) = 0 := by
  intro word hword
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsigR : (0 : ℝ) < sigma := by exact_mod_cast hsigma
  have hcost : (word.map v).sum ≤ sigma*N := by
    change (word.map (fun i => (v i : ℝ))).sum ≤ (sigma : ℝ)*N at hword
    rw [← cast_word_cost v word] at hword
    exact_mod_cast hword
  have hdegree : ∀ d ∈ (polynomialFrameWord m word F).support,
      Finsupp.weight (fun i => (w i : ℝ)) d ≤ (N : ℝ) := by
    apply (FrameEquationFamily.hasWeightedDegreeLE_iff_supportBound _ _ _).mp
    exact hF.polynomialFrameWord (fun i => by exact_mod_cast (hw i).le) word
  have hsum : 0 ≤ ∑ p ∈ places hfinite z c hz, (contact hres hfinite z c hz v p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    exact_mod_cast contact_nonneg hres hfinite z c hz v hv p
  apply CurveContactSum.polynomial_eq_zero_of_excess_contact hfinite z w hw
    (N : ℝ) ((1+2*(sigma : ℝ))*N) hNR.le (polynomialFrameWord m word F) hdegree
    (places hfinite z c hz) (fun p => (contact hres hfinite z c hz v p : ℝ))
  · intro hne p hp
    have hret : (1+2*sigma)*(N : ℚ) ≤ (1+3*sigma)*N - (word.map v).sum := by
      nlinarith
    have hlocal := logWord_order_lower hres hfinite z c hz v hv ((1+3*sigma)*N)
      F hjet word hne p hp
    have hq := (mul_le_mul_of_nonneg_left hret
      (contact_nonneg hres hfinite z c hz v hv p)).trans hlocal
    have hr : (contact hres hfinite z c hz v p : ℝ) * ((1+2*(sigma : ℝ))*N) ≤
        (WeightedPolynomialPole.coordinateOrder p.valuation
          (MvPolynomial.aeval z (polynomialFrameWord m word F)) : ℝ) := by
      exact_mod_cast hq
    simpa only [mul_comm] using hr
  · calc
      (N : ℝ) * CurveContactSum.weightedDegree hfinite z w <
          N * ((1+(sigma : ℝ)) * ∑ p ∈ places hfinite z c hz,
            (contact hres hfinite z c hz v p : ℝ)) := mul_lt_mul_of_pos_left hexcess hNR
      _ = (1+(sigma : ℝ)) * (N * ∑ p ∈ places hfinite z c hz,
          (contact hres hfinite z c hz v p : ℝ)) := by ring
      _ ≤ (1+2*(sigma : ℝ)) * (N * ∑ p ∈ places hfinite z c hz,
          (contact hres hfinite z c hz v p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hNR.le hsum)
      _ = _ := by ring

theorem ordinary_words_vanish
    {E : Type*} [Field E] [Algebra ℂ E] {m K : ℕ}
    (hres : ∀ p : NormalizedPlace ℂ E,
      Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (ring p)))
    (hfinite : ∀ f : E, Transcendental ℂ f →
      FiniteDimensional (IntermediateField.adjoin ℂ {f}) E)
    (x : Fin m → E) (c : Fin K → Fin m → ℂ)
    (hz : ∃ i, Transcendental ℂ ((fibre x) i))
    (w v : Fin (m+1) → ℚ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (sigma : ℚ) (hsigma : 0 < sigma) (N : ℕ) (hN : 0 < N)
    (F : OrdinaryDerivatives.Polynomial m)
    (hF : WeightedSliceDegree.SupportBound (fun i => (w i.succ : ℝ)) N F)
    (hjet : ∀ j, OrdinaryAuxiliaryJet.formalJet (c j) F ∈
      JetGeometry.rationalWeightedIdeal (fun i => v i.succ) (fun i => (hv i.succ).le) ((1+3*sigma)*N))
    (hexcess : CurveContactSum.weightedDegree hfinite x (fun i => w i.succ) <
      (1+(sigma : ℝ)) * ∑ p ∈ places hfinite (fibre x) c hz, (contact hres hfinite (fibre x) c hz v p : ℝ)) :
    ∀ word : List (Fin m),
      DerivativeIdeals.wordCost (fun i => (v i.succ : ℝ)) word ≤ (sigma : ℝ)*N →
        MvPolynomial.aeval x (OrdinaryDerivatives.word m word F) = 0 := by
  intro word hword
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsigR : (0 : ℝ) < sigma := by exact_mod_cast hsigma
  have hcost : (word.map (fun i => v i.succ)).sum ≤ sigma*N := by
    change (word.map (fun i => (v i.succ : ℝ))).sum ≤ (sigma : ℝ)*N at hword
    rw [← cast_word_cost (fun i => v i.succ) word] at hword
    exact_mod_cast hword
  have hdegree : ∀ d ∈ (OrdinaryDerivatives.word m word F).support,
      Finsupp.weight (fun i => (w i.succ : ℝ)) d ≤ (N : ℝ) := by
    exact OrdinaryDerivatives.supportBound_word _ _ F hF
      (fun i => by exact_mod_cast (hw i.succ).le) word
  have hsum : 0 ≤ ∑ p ∈ places hfinite (fibre x) c hz, (contact hres hfinite (fibre x) c hz v p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    exact_mod_cast contact_nonneg hres hfinite (fibre x) c hz v hv p
  apply CurveContactSum.polynomial_eq_zero_of_excess_contact hfinite x (fun i => w i.succ) (fun i => hw i.succ)
    (N : ℝ) ((1+2*(sigma : ℝ))*N) hNR.le (OrdinaryDerivatives.word m word F) hdegree
    (places hfinite (fibre x) c hz) (fun p => (contact hres hfinite (fibre x) c hz v p : ℝ))
  · intro hne p hp
    have hret : (1+2*sigma)*(N : ℚ) ≤ (1+3*sigma)*N - (word.map (fun i => v i.succ)).sum := by
      nlinarith
    have hlocal := ordinaryWord_order_lower hres hfinite x c hz v hv ((1+3*sigma)*N)
      F hjet word hne p hp
    have hq := (mul_le_mul_of_nonneg_left hret
      (contact_nonneg hres hfinite (fibre x) c hz v hv p)).trans hlocal
    have hr : (contact hres hfinite (fibre x) c hz v p : ℝ) * ((1+2*(sigma : ℝ))*N) ≤
        (WeightedPolynomialPole.coordinateOrder p.valuation
          (MvPolynomial.aeval x (OrdinaryDerivatives.word m word F)) : ℝ) := by
      exact_mod_cast hq
    simpa only [mul_comm] using hr
  · calc
      (N : ℝ) * CurveContactSum.weightedDegree hfinite x (fun i => w i.succ) <
          N * ((1+(sigma : ℝ)) * ∑ p ∈ places hfinite (fibre x) c hz,
            (contact hres hfinite (fibre x) c hz v p : ℝ)) := mul_lt_mul_of_pos_left hexcess hNR
      _ = (1+(sigma : ℝ)) * (N * ∑ p ∈ places hfinite (fibre x) c hz,
          (contact hres hfinite (fibre x) c hz v p : ℝ)) := by ring
      _ ≤ (1+2*(sigma : ℝ)) * (N * ∑ p ∈ places hfinite (fibre x) c hz,
          (contact hres hfinite (fibre x) c hz v p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hNR.le hsum)
      _ = _ := by ring

end PiExponent.CurveDerivativeVanishing
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveInequality
section
namespace OAI

noncomputable section
open scoped BigOperators
open Filter Topology
namespace PiExponent.CurveInequality

open PiExponentApprox CurveValuationCenter PlaceValuationRing CurveContactFamily
open PersistentWeightComparison


theorem excess_implies_zeroth_eq_one
    {E : Type*} [Field E] [Algebra ℂ E] {m K : ℕ}
    (hres : ∀ p : NormalizedPlace ℂ E,
      Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (ring p)))
    (hfinite : ∀ f : E, Transcendental ℂ f →
      FiniteDimensional (IntermediateField.adjoin ℂ {f}) E)
    (z : Fin (m+1) → E) (c : Fin K → Fin m → ℂ)
    (hz : ∃ i, Transcendental ℂ (z i))
    (hheight : (CurveFieldRigidity.coordinateKernel z).height ≤ m)
    (w v : Fin (m+1) → ℚ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (sigma : ℚ) (hsigma : 0 < sigma)
    (hvol : (K : ℝ) * (1+3*(sigma : ℝ))^(m+1) *
      (∏ i, (w i : ℝ)) / (∏ i, (v i : ℝ)) < 1)
    (hseparated : ∀ A B : Finset (Fin (m+1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      comparisonConstant m sigma * (∏ j ∈ B, (v j : ℝ)) < ∏ j ∈ A, (w j : ℝ))
    (hexcess : CurveContactSum.weightedDegree hfinite z w <
      (1+(sigma : ℝ)) * ∑ p ∈ places hfinite z c hz, (contact hres hfinite z c hz v p : ℝ)) :
    z 0 = 1 := by
  have hvR (i : Fin (m+1)) : (0 : ℝ) < v i := by exact_mod_cast hv i
  have hsR : (0 : ℝ) < sigma := by exact_mod_cast hsigma
  have haux := eventually_exists_formalJet_auxiliaryPolynomial_nat w v hw hv K
    (a := 1+3*sigma) (by positivity) (by simpa using hvol) c
  have hrect := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_uniformRectangles (m+1) (fun i => (v i : ℝ)) hvR
      ((sigma : ℝ)/((m : ℝ)+2)) (by positivity))
  obtain ⟨N, hauxN, hrectN, hN⟩ :=
    (haux.and (hrect.and (eventually_gt_atTop (0 : ℕ)))).exists
  obtain ⟨F, hF0, hF, hjet⟩ := hauxN
  have hwords := CurveDerivativeVanishing.logarithmic_words_vanish hres hfinite z c hz
    w v hw hv sigma hsigma N hN F hF hjet hexcess
  have hS : (places hfinite z c hz).Nonempty := by
    by_contra h
    have he : places hfinite z c hz = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, Finset.sum_empty, mul_zero] at hexcess
    exact (not_lt_of_ge (CurveContactSum.weightedDegree_nonneg hfinite z w)) hexcess
  obtain ⟨p,hp⟩ := hS
  exact CurveFieldRigidity.logarithmic_coordinate_eq_one z
    (fullCenter (c (center hfinite z c hz p hp))) rfl p
    (centered hfinite z c hz p hp) hheight w hw (fun i => (v i : ℝ)) hvR
    sigma N hsR (by exact_mod_cast hN) hrectN F hF0 hF hwords hseparated

theorem excess_implies_fibre_coordinate_constant
    {E : Type*} [Field E] [Algebra ℂ E] {m K : ℕ}
    (hres : ∀ p : NormalizedPlace ℂ E,
      Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (ring p)))
    (hfinite : ∀ f : E, Transcendental ℂ f →
      FiniteDimensional (IntermediateField.adjoin ℂ {f}) E)
    (x : Fin m → E) (c : Fin K → Fin m → ℂ)
    (hz : ∃ i, Transcendental ℂ ((fibre x) i))
    (hheight : (CurveFieldRigidity.coordinateKernel x).height ≤ m)
    (w v : Fin (m+1) → ℚ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (sigma : ℚ) (hsigma : 0 < sigma)
    (hvol : (K : ℝ) * (1+3*(sigma : ℝ))^m *
      (∏ i : Fin m, (w i.succ : ℝ)) / (∏ i : Fin m, (v i.succ : ℝ)) < 1)
    (hseparated : ∀ A B : Finset (Fin (m+1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      comparisonConstant m sigma * (∏ j ∈ B, (v j : ℝ)) < ∏ j ∈ A, (w j : ℝ))
    (hexcess : CurveContactSum.weightedDegree hfinite (fibre x) w <
      (1+(sigma : ℝ)) * ∑ p ∈ places hfinite (fibre x) c hz,
        (contact hres hfinite (fibre x) c hz v p : ℝ)) :
    ∃ i : Fin m, ∃ a : ℂ, x i = algebraMap ℂ E a := by
  have hvR (i : Fin m) : (0 : ℝ) < v i.succ := by exact_mod_cast hv i.succ
  have hsR : (0 : ℝ) < sigma := by exact_mod_cast hsigma
  have haux := OrdinaryAuxiliaryJet.eventually_exists_auxiliaryPolynomial_nat
    (fun i => w i.succ) (fun i => v i.succ) (fun i => hw i.succ) (fun i => hv i.succ) K
    (a := 1+3*sigma) (by positivity) (by simpa using hvol) c
  have hrect := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_uniformRectangles m (fun i => (v i.succ : ℝ)) hvR
      ((sigma : ℝ)/((m : ℝ)+2)) (by positivity))
  obtain ⟨N, hauxN, hrectN, hN⟩ :=
    (haux.and (hrect.and (eventually_gt_atTop (0 : ℕ)))).exists
  obtain ⟨F, hF0, hF, hjet⟩ := hauxN
  have hdeg : CurveContactSum.weightedDegree hfinite (fibre x) w =
      CurveContactSum.weightedDegree hfinite x (fun i => w i.succ) := by
    exact FibreContact.weightedDegree_one hfinite w x
  rw [hdeg] at hexcess
  have hwords := CurveDerivativeVanishing.ordinary_words_vanish hres hfinite x c hz
    w v hw hv sigma hsigma N hN F hF hjet hexcess
  exact CurveFieldRigidity.ordinary_coordinate_constant (m := m) (by omega) x m le_rfl
    hheight (fun i => w i.succ) (fun i => hw i.succ) (fun i => (v i.succ : ℝ)) hvR
    sigma N hsR (by exact_mod_cast hN) hrectN F hF0 hF hwords
    (FibreWeightSeparation.positive_indices (fun i => (w i : ℝ)) (fun i => (v i : ℝ))
      (comparisonConstant m sigma) hseparated)

theorem no_fibre_excess_of_constant_coordinate
    {E : Type*} [Field E] [Algebra ℂ E] {m K : ℕ}
    (hres : ∀ p : NormalizedPlace ℂ E,
      Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (ring p)))
    (hfinite : ∀ f : E, Transcendental ℂ f →
      FiniteDimensional (IntermediateField.adjoin ℂ {f}) E)
    (x : Fin m → E) (c : Fin K → Fin m → ℂ)
    (hc : ∀ i, Function.Injective (fun j => c j i))
    (hz : ∃ i, Transcendental ℂ ((fibre x) i))
    (w v : Fin (m+1) → ℚ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (sigma : ℚ) (hsigma : 0 < sigma)
    (hratio : ∀ i : Fin m, (1+(sigma : ℝ)) * (w i.succ : ℝ) < v i.succ)
    (hconst : ∃ i : Fin m, ∃ a : ℂ, x i = algebraMap ℂ E a) :
    ¬ CurveContactSum.weightedDegree hfinite (fibre x) w <
      (1+(sigma : ℝ)) * ∑ p ∈ places hfinite (fibre x) c hz,
        (contact hres hfinite (fibre x) c hz v p : ℝ) := by
  intro hexcess
  let z : Fin (m+1) → E := fibre x
  let S := places hfinite z c hz
  let μ := fun p => (contact hres hfinite z c hz v p : ℝ)
  have hdeg : CurveContactSum.weightedDegree hfinite (fibre x) w =
      CurveContactSum.weightedDegree hfinite x (fun i => w i.succ) :=
    FibreContact.weightedDegree_one hfinite w x
  have hex : CurveContactSum.weightedDegree hfinite x (fun i => w i.succ) <
      (1+(sigma : ℝ)) * ∑ p ∈ S, μ p := by
    rw [hdeg] at hexcess
    exact hexcess
  have hsum : 0 < ∑ p ∈ S, μ p := by
    have hn := CurveContactSum.weightedDegree_nonneg hfinite x (fun i => w i.succ)
    have hs : (0 : ℝ) < 1+sigma := by exact_mod_cast (by linarith : (0 : ℚ)<1+sigma)
    exact (mul_pos_iff_of_pos_left hs).mp (lt_of_le_of_lt hn hex)
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨p0,hp0⟩ := hS
  let j0 := center hfinite z c hz p0 hp0
  obtain ⟨i0,a,ha⟩ := hconst
  have hcenters : ∀ p (hp : p ∈ S), center hfinite z c hz p hp = j0 := by
    intro p hp
    exact CurveCenters.center_index_unique_of_constant x c hc i0 a ha
      _ _ p p0 (fun i => centered hfinite z c hz p hp i.succ)
      (fun i => centered hfinite z c hz p0 hp0 i.succ)
  have hcenter : ∀ p ∈ S, CurveCenters.Centered x (c j0) p := by
    intro p hp i
    simpa only [hcenters p hp, z, fibre_succ, fullCenter_succ] using
      centered hfinite z c hz p hp i.succ
  have hnc : ∃ i, x i ≠ algebraMap ℂ E (c j0 i) :=
    PlaceCenteredBranch.fibre_nonconstant x (c j0) (nonconstant z (c j0) hz)
  obtain ⟨i,hi⟩ := hnc
  have hcoord := CoordinateContactBound.coordinate_contact_sum_le hfinite x (c j0)
    (fun i => w i.succ) (fun i => v i.succ) (fun i => hw i.succ) (fun i => hv i.succ)
    i (sub_ne_zero.mpr hi) S hcenter (fun p _ => hres p) μ (by
      intro p hp
      let := hres p
      have heq := contact_one hres hfinite x c hz v p hp
      have hcongr {a b : Fin m → ℂ} (hab : a = b)
          (ha : CurveCenters.Centered x a p) (hna : ∃ i, x i ≠ algebraMap ℂ E (a i))
          (hb : CurveCenters.Centered x b p) (hnb : ∃ i, x i ≠ algebraMap ℂ E (b i)) :
          PlaceCenteredBranch.ordinaryContact p x a ha hna (fun i => v i.succ) =
            PlaceCenteredBranch.ordinaryContact p x b hb hnb (fun i => v i.succ) := by
        subst b
        rfl
      have hcontact := heq.trans (hcongr (congrArg c (hcenters p hp)) _ _
        (hcenter p hp) ⟨i, hi⟩)
      exact congrArg (fun q : ℚ => (q : ℝ)) hcontact)
  have hwi : (0 : ℝ) < w i.succ := by exact_mod_cast hw i.succ
  have hb := mul_lt_mul_of_pos_left hex hwi
  have hr := mul_lt_mul_of_pos_right (hratio i) hsum
  nlinarith

end PiExponent.CurveInequality
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveInequalityIntrinsic
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.CurveInequality

open CurveValuationCenter PlaceValuationRing CurveContactFamily PersistentWeightComparison


variable {E : Type*} [Field E] [Algebra ℂ E]

theorem nonconstant_coordinates {n : ℕ} (z : Fin n → E)
    (hgen : IntermediateField.adjoin ℂ (Set.range z) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) : ∃ i, Transcendental ℂ (z i) := by
  let : Algebra.Transcendental ℂ E := trdeg_ne_zero_iff.mp (by rw [htrdeg]; exact one_ne_zero)
  exact CurveCenters.exists_transcendental_coordinate z hgen
    (Algebra.Transcendental.transcendental (R := ℂ) (A := E))

variable [Algebra.EssFiniteType ℂ E]

theorem weighted_curve_inequality {m K : ℕ}
    (y : E) (x : Fin m → E) (c : Fin K → Fin m → ℂ)
    (hc : ∀ i, Function.Injective (fun j => c j i))
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1)
    (w v : Fin (m+1) → ℚ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (sigma : ℚ) (hsigma : 0 < sigma)
    (hvol : (K : ℝ) * (1+3*(sigma : ℝ))^(m+1) *
      (∏ i, (w i : ℝ)) / (∏ i, (v i : ℝ)) < 1)
    (hfibrevol : (K : ℝ) * (1+3*(sigma : ℝ))^m *
      (∏ i : Fin m, (w i.succ : ℝ)) / (∏ i : Fin m, (v i.succ : ℝ)) < 1)
    (hseparated : ∀ A B : Finset (Fin (m+1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      comparisonConstant m sigma * (∏ j ∈ B, (v j : ℝ)) < ∏ j ∈ A, (w j : ℝ))
    (hratio : ∀ i : Fin m, (1+(sigma : ℝ)) * (w i.succ : ℝ) < v i.succ) :
    let hres := PlaceLocalRing.residue_integral htrdeg.le
    let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
    let z : Fin (m+1) → E := Fin.cases y x
    let hz := nonconstant_coordinates z hgen htrdeg
    (1+(sigma : ℝ)) * ∑ p ∈ places hfinite z c hz,
      (contact hres hfinite z c hz v p : ℝ) ≤
        CurveContactSum.weightedDegree hfinite z w := by
  dsimp only
  let hres := PlaceLocalRing.residue_integral htrdeg.le
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  let z : Fin (m+1) → E := Fin.cases y x
  have hz := nonconstant_coordinates z hgen htrdeg
  change (1+(sigma : ℝ)) * ∑ p ∈ places hfinite z c hz,
    (contact hres hfinite z c hz v p : ℝ) ≤ CurveContactSum.weightedDegree hfinite z w
  by_contra h
  have hexcess := lt_of_not_ge h
  have hy := excess_implies_zeroth_eq_one hres hfinite z c hz
    (CurvePrimeHeight.kernel_height_succ_le z hgen htrdeg)
    w v hw hv sigma hsigma hvol hseparated hexcess
  change y = 1 at hy
  subst y
  have hgenx := CurveFieldRigidity.fibre_generates x hgen
  have hheight := CurvePrimeHeight.kernel_height_le x hgenx htrdeg
  have hconst := excess_implies_fibre_coordinate_constant hres hfinite x c hz hheight
    w v hw hv sigma hsigma hfibrevol hseparated hexcess
  exact no_fibre_excess_of_constant_coordinate hres hfinite x c hc hz
    w v hw hv sigma hsigma hratio hconst hexcess

theorem admissible_weighted_curve_inequality {nu Lambda C : ℝ}
    (d : AdmissibleParameters nu Lambda C)
    (y : E) (x : Fin d.m → E) (c : Fin d.K → Fin d.m → ℂ)
    (hc : ∀ i, Function.Injective (fun j => c j i))
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    let hres := PlaceLocalRing.residue_integral htrdeg.le
    let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
    let z : Fin (d.m+1) → E := Fin.cases y x
    let hz := nonconstant_coordinates z hgen htrdeg
    (1+(d.sigma : ℝ)) * ∑ p ∈ places hfinite z c hz,
      (contact hres hfinite z c hz d.curveJetWeights p : ℝ) ≤
        CurveContactSum.weightedDegree hfinite z d.curveDegreeWeights :=
  weighted_curve_inequality y x c hc hgen htrdeg
    d.curveDegreeWeights d.curveJetWeights d.curveDegreeWeights_pos d.curveJetWeights_pos
    d.sigma (by exact_mod_cast d.sigma_pos) d.curve_volume d.curve_fibre_volume
    d.curve_separated_weight_products d.curve_coordinate_ratio

end PiExponent.CurveInequality
end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.NumericalEulerSlopeInputs
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

theorem eulerSlopePolynomial_pos_of_ample [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = d) (a b : ℕ) (hb : 0 < b)
    (hamp : (slopeBundle L H a b).IsAmple) :
    0 < (eulerSlopePolynomial p d L H).eval ((a:ℝ)/b) := by
  have hp : (0:ℝ) < (topEuler p d (slopeBundle L H a b) : ℝ) := by
    exact_mod_cast topEuler_pos_of_ample p (slopeBundle L H a b) hamp d hdim
  rw [topEuler_slopeBundle_eq p H hH L d hdim.le a b hb] at hp
  exact (mul_pos_iff_of_pos_left (pow_pos (by exact_mod_cast hb : (0:ℝ)<b) d)).mp hp

theorem eulerSlopePolynomial_derivative_margin [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = ((d+1:ℕ):WithBot ℕ∞))
    (ε : ℝ) (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (a b : ℕ) (hb : 0 < b) (hamp : (slopeBundle L H a b).IsAmple) :
    ((a:ℝ)/b+ε) * (eulerSlopePolynomial p (d+1) L H).derivative.eval ((a:ℝ)/b) ≤
      ((d+1:ℕ):ℝ) * (eulerSlopePolynomial p (d+1) L H).eval ((a:ℝ)/b) := by
  let M := slopeBundle L H a b
  let TL : ℝ := mixedEuler p (d+1) (L :: List.replicate d M)
  let TH : ℝ := mixedEuler p (d+1) (H :: List.replicate d M)
  let P := eulerSlopePolynomial p (d+1) L H
  have hdimle : topologicalKrullDim X ≤ d+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hdim.le
  have hvolume := topEuler_slopeBundle_eq p H hH L (d+1) hdim.le a b hb
  have hsplit : (topEuler p (d+1) M : ℝ) = (b:ℝ)*TL+(a:ℝ)*TH := by
    dsimp only [M, TL, TH]
    exact_mod_cast topEuler_slopeBundle_split p H hH L d hdimle a b
  have heq : (b:ℝ)*TL+(a:ℝ)*TH = (b:ℝ)^(d+1)*P.eval ((a:ℝ)/b) :=
    hsplit.symm.trans hvolume
  have hderivative : (b:ℝ)^d * P.derivative.eval ((a:ℝ)/b) = ((d+1:ℕ):ℝ)*TH :=
    eulerSlopePolynomial_derivative_eval_nat_div p H hH L d hdimle a b hb
  have hmix : ε*TH ≤ TL := mixedTop_curve_margin p H L hH d hdim ε hmargin
    (List.replicate d M) (by simp) (by
      intro A hA
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hA
      exact hamp)
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hm : ((a:ℝ)+(b:ℝ)*ε)*TH ≤ (b:ℝ)*TL+(a:ℝ)*TH := by
    have h := mul_le_mul_of_nonneg_left hmix hbR.le
    nlinarith
  apply (mul_le_mul_iff_right₀ (pow_pos hbR (d+1))).mp
  change (b:ℝ)^(d+1) * (((a:ℝ)/b+ε)*P.derivative.eval ((a:ℝ)/b)) ≤
    (b:ℝ)^(d+1) * (((d+1:ℕ):ℝ)*P.eval ((a:ℝ)/b))
  calc
    _ = ((a:ℝ)+(b:ℝ)*ε) * ((b:ℝ)^d * P.derivative.eval ((a:ℝ)/b)) := by
      rw [pow_succ]
      field_simp [ne_of_gt hbR]
    _ = ((d+1:ℕ):ℝ) * (((a:ℝ)+(b:ℝ)*ε)*TH) := by rw [hderivative]; ring
    _ ≤ ((d+1:ℕ):ℝ) * ((b:ℝ)*TL+(a:ℝ)*TH) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    _ = _ := by rw [heq]; ring

theorem isAmple_of_lower_numerical_criterion [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = ((d+1:ℕ):WithBot ℕ∞))
    (hlower : LowerClosedNumericalCriterion p H d)
    (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) : L.IsAmple := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  exact isAmple_of_lower_criterion_of_euler_slope_polynomial p r i hi H L hH d
    (by simpa only [Nat.cast_add, Nat.cast_one] using hdim.le) hlower ε hε hmargin
    (eulerSlopePolynomial p (d+1) L H)
    (fun a b hb => topEuler_slopeBundle_eq p H hH L (d+1) hdim.le a b hb)
    (eulerSlopePolynomial_pos_of_ample p H L hH (d+1) hdim)
    (eulerSlopePolynomial_derivative_margin p H L hH d hdim ε hmargin)

end
end PiExponent.NumericalAmpleness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.NumericalAmplenessTheorem
section
namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry

theorem isAmple_of_uniform_curve_margin_dimension (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H L : LineBundle X), H.IsAmple → topologicalKrullDim X ≤ d →
      ∀ ε : ℝ, 0 < ε →
        (∀ C : IntegralCurve X,
          ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) → L.IsAmple := by
  induction d with
  | zero =>
    intro X _ p _ H L hH hdim ε hε hmargin
    exact isAmple_of_proper_dimension_zero p (by simpa using hdim) L
  | succ d ih =>
    have hintegral : ∀ {Y : Scheme.{0}} [IsNoetherian Y] [IsIntegral Y]
        (p : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
        (H L : LineBundle Y), H.IsAmple → topologicalKrullDim Y ≤ ((d+1:ℕ):WithBot ℕ∞) →
        ∀ ε : ℝ, 0 < ε →
          (∀ C : IntegralCurve Y,
            ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) → L.IsAmple := by
      intro Y _ _ p _ H L hH hdim ε hε hmargin
      by_cases hsmall : topologicalKrullDim Y ≤ d
      · exact ih p H L hH hsmall ε hε hmargin
      have heq : topologicalKrullDim Y = ((d+1:ℕ):WithBot ℕ∞) := by
        apply le_antisymm hdim
        have hnot : ¬ topologicalKrullDim Y < (d:WithBot ℕ∞)+1 := by
          simpa only [ENat.WithBot.lt_add_one_iff] using hsmall
        simpa only [Nat.cast_add, Nat.cast_one] using le_of_not_gt hnot
      obtain ⟨r, i, hiClosed, hi⟩ := ample_finite_projective_embedding p H hH
      let : IsClosedImmersion i := hiClosed
      apply isAmple_of_lower_numerical_criterion p r i hi H L hH d heq _ ε hε hmargin
      intro I hI M δ hδ hM
      let : IsLocallyNoetherian I.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
      let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
      let : IsNoetherian I.subscheme := {}
      exact ih (I.subschemeι ≫ p) (H.pullback I.subschemeι) M
        (hH.pullback_closedImmersion H I.subschemeι) hI δ hδ hM
    intro X _ p _ H L hH hdim ε hε hmargin
    apply isAmple_of_integral_closed_restrictions p L H hH
    intro Y _ j _
    let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian j
    let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace j
    let : IsNoetherian Y := {}
    apply hintegral (j ≫ p) (H.pullback j) (L.pullback j)
      (hH.pullback_closedImmersion H j)
      ((ProperAmpleFiniteDimension.closedImmersion_dimension_le j).trans hdim) ε hε
    exact uniform_curve_margin_restrict p L H ε hmargin j

theorem isAmple_of_uniform_curve_margin {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) : L.IsAmple := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨d,hd⟩ := ProperAmpleFiniteDimension.exists_dimension_bound_of_proper_ample p H hH
  exact isAmple_of_uniform_curve_margin_dimension d p H L hH hd ε hε hmargin

end
end PiExponent.NumericalAmpleness

end OAI
end
