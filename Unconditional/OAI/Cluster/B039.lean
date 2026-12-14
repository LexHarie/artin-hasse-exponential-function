-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B038
import OAI.Cluster.B020
import OAI.Cluster.B019
import OAI.Cluster.B035

-- Begin OAI.NumberTheory.PiExponent.Cohomology.GradedPolynomialLaurent
section
namespace OAI

namespace PiExponent.GradedPolynomialLaurent
noncomputable section
open scoped BigOperators
open PiExponent.GradedCech PiExponent.GradedLocalizationExact PiExponent.ProjectiveMonomialCech
attribute [local instance] Classical.propDecidable MvPolynomial.weightedGradedAlgebra
variable {J R : Type*} [CommRing R]

abbrev GroupAlgebra := AddMonoidAlgebra R (J → ℤ)

def natExponentHom : (J →₀ ℕ) →+ (J → ℤ) where
  toFun b j := b j
  map_zero' := by ext j; simp
  map_add' := by intro a b; ext j; simp

def polynomialToGroupAlgebra : MvPolynomial J R →+* GroupAlgebra (J := J) (R := R) :=
  AddMonoidAlgebra.mapDomainRingHom R natExponentHom

theorem polynomialToGroupAlgebra_injective :
    Function.Injective (polynomialToGroupAlgebra (J := J) (R := R)) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b hab
  ext j
  exact Int.natCast_inj.mp (congrFun hab j)

def product (s : Finset J) : MvPolynomial J R := ∏ j ∈ s, MvPolynomial.X j

def productExponent (s : Finset J) : J → ℤ := ∑ j ∈ s, natExponentHom (Finsupp.single j 1)

theorem single_isUnit (a : J → ℤ) :
    IsUnit (AddMonoidAlgebra.single a (1 : R) : GroupAlgebra (J := J) (R := R)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨AddMonoidAlgebra.single (-a) 1, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single]
  simp only [add_neg_cancel, one_mul]
  rfl

@[simp] theorem polynomialToGroupAlgebra_X (j : J) :
    polynomialToGroupAlgebra (R := R) (MvPolynomial.X j) =
      AddMonoidAlgebra.single (natExponentHom (Finsupp.single j 1)) 1 := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  exact AddMonoidAlgebra.mapDomain_single

@[simp] theorem polynomialToGroupAlgebra_product (s : Finset J) :
    polynomialToGroupAlgebra (R := R) (product s) =
      AddMonoidAlgebra.single (productExponent s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [product, productExponent, Finset.prod_empty, Finset.sum_empty, map_one]
      rfl
  | @insert j s hj ih =>
      simp only [product, Finset.prod_insert hj, map_mul] at *
      rw [polynomialToGroupAlgebra_X, ih, AddMonoidAlgebra.single_mul_single]
      simp [productExponent, hj]

theorem product_isUnit (s : Finset J) :
    IsUnit (polynomialToGroupAlgebra (R := R) (product s)) := by
  rw [polynomialToGroupAlgebra_product]
  exact single_isUnit _

def ringLocalizationMap (s : Finset J) :
    Localization.Away (product (R := R) s) →+* GroupAlgebra (J := J) (R := R) :=
  Localization.awayLift polynomialToGroupAlgebra (product s) (product_isUnit s)

@[simp] theorem ringLocalizationMap_base (s : Finset J) (p : MvPolynomial J R) :
    ringLocalizationMap s (algebraMap _ _ p) = polynomialToGroupAlgebra p :=
  IsLocalization.Away.lift_eq (product s) (product_isUnit s) p

theorem ringLocalizationMap_injective (s : Finset J) :
    Function.Injective (ringLocalizationMap (R := R) s) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (product (R := R) s)) (ringLocalizationMap s)).mpr
  intro p q
  constructor
  · exact congrArg _
  · intro h
    rw [ringLocalizationMap_base, ringLocalizationMap_base] at h
    exact congrArg _ (polynomialToGroupAlgebra_injective h)

def moduleRingEquiv (s : Finset J) :
    LocalizedModule (Submonoid.powers (product (R := R) s)) (MvPolynomial J R) ≃ₗ[MvPolynomial J R]
      Localization.Away (product (R := R) s) :=
  IsLocalizedModule.iso _ (Algebra.linearMap _ _)

@[simp] theorem moduleRingEquiv_fraction (s : Finset J) (p : MvPolynomial J R) (n : ℕ) :
    moduleRingEquiv s (fraction (product s) p n) = Localization.mk p (powerDenominator (product s) n) := by
  change IsLocalizedModule.mk' (Algebra.linearMap (MvPolynomial J R)
    (Localization.Away (product (R := R) s))) p (powerDenominator (product s) n) = _
  rw [← IsLocalization.mk'_eq_mk', Localization.mk_eq_mk']

def moduleToGroupAlgebra (s : Finset J) :
    LocalizedModule (Submonoid.powers (product (R := R) s)) (MvPolynomial J R) →+
      GroupAlgebra (J := J) (R := R) :=
  (ringLocalizationMap s).toAddMonoidHom.comp (moduleRingEquiv s).toAddMonoidHom

theorem moduleToGroupAlgebra_injective (s : Finset J) :
    Function.Injective (moduleToGroupAlgebra (R := R) s) :=
  (ringLocalizationMap_injective s).comp (moduleRingEquiv s).injective

@[simp] theorem moduleToGroupAlgebra_fraction (s : Finset J) (p : MvPolynomial J R) (n : ℕ) :
    moduleToGroupAlgebra s (fraction (product s) p n) =
      polynomialToGroupAlgebra p * AddMonoidAlgebra.single (-(n • productExponent s)) 1 := by
  have hinv : polynomialToGroupAlgebra (R := R) (product s) *
      AddMonoidAlgebra.single (-productExponent s) 1 = 1 := by
    rw [polynomialToGroupAlgebra_product, AddMonoidAlgebra.single_mul_single]
    simp only [add_neg_cancel, one_mul]
    rfl
  change ringLocalizationMap s (moduleRingEquiv s (fraction _ p n)) = _
  rw [moduleRingEquiv_fraction]
  change Localization.awayLift polynomialToGroupAlgebra (product s)
    (isUnit_iff_exists_inv.mpr ⟨_, hinv⟩) _ = _
  unfold powerDenominator
  rw [Localization.awayLift_mk polynomialToGroupAlgebra (product s) p
    (AddMonoidAlgebra.single (-productExponent s) 1) hinv n]
  simp only [AddMonoidAlgebra.single_pow, one_pow, smul_neg]

@[simp] theorem productExponent_apply (s : Finset J) (j : J) :
    productExponent s j = if j ∈ s then 1 else 0 := by
  classical
  simp [productExponent, Finset.sum_apply, natExponentHom, Finsupp.single_apply]

variable [Fintype J]

@[simp] theorem sum_productExponent (s : Finset J) : ∑ j, productExponent s j = (s.card : ℤ) := by
  classical
  simp [productExponent_apply]

omit [Fintype J] in
theorem natExponentHom_injective : Function.Injective (natExponentHom (J := J)) := by
  intro a b hab
  ext j
  exact Int.natCast_inj.mp (congrFun hab j)

omit [Fintype J] in
@[simp] theorem polynomialToGroupAlgebra_coefficient (p : MvPolynomial J R) (b : J →₀ ℕ) :
    (polynomialToGroupAlgebra p).coeff (natExponentHom b) = p.coeff b :=
  Finsupp.mapDomain_apply_of_injective natExponentHom_injective p.coeff b

theorem polynomialToGroupAlgebra_support {d : ℤ} (p : MvPolynomial J R)
    (hp : p.IsWeightedHomogeneous (1 : J → ℤ) d) (a : J → ℤ)
    (ha : (polynomialToGroupAlgebra p).coeff a ≠ 0) :
    (∑ j, a j = d) ∧ ∀ j, 0 ≤ a j := by
  obtain ⟨b, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero ha
  rw [polynomialToGroupAlgebra_coefficient] at ha
  constructor
  · simpa only [Finsupp.weight_eq_sum, Pi.one_apply, nsmul_eq_mul, mul_one,
      natExponentHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using hp ha
  · intro j
    exact Int.natCast_nonneg _

omit [Fintype J] in
@[simp] theorem moduleToGroupAlgebra_fraction_coefficient
    (s : Finset J) (p : MvPolynomial J R) (n : ℕ) (a : J → ℤ) :
    (moduleToGroupAlgebra s (fraction (product s) p n)).coeff a =
      (polynomialToGroupAlgebra p).coeff (a + n • productExponent s) := by
  rw [moduleToGroupAlgebra_fraction]
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, mul_one]

abbrev grading : ℤ → Submodule R (MvPolynomial J R) :=
  MvPolynomial.weightedHomogeneousSubmodule R (1 : J → ℤ)

omit [Fintype J] in
theorem variable_mem (j : J) : MvPolynomial.X j ∈ grading (R := R) (J := J) 1 :=
  MvPolynomial.isWeightedHomogeneous_X R (1 : J → ℤ) j

omit [Fintype J] in
theorem product_mem (s : Finset J) : product (R := R) s ∈ grading (R := R) (s.card : ℤ) := by
  classical
  exact coverProduct_mem grading MvPolynomial.X variable_mem s

abbrev Piece (s : Finset J) (d : ℤ) :=
  degreePiece (grading (J := J) (R := R)) (grading (J := J) (R := R)) (product (R := R) s) (s.card : ℤ) (product_mem (R := R) s) d

theorem piece_support (s : Finset J) (d : ℤ) (z : Piece (R := R) s d)
    (a : J → ℤ) (ha : (moduleToGroupAlgebra s z.val).coeff a ≠ 0) :
    (∑ j, a j = d) ∧ ∀ j, j ∉ s → 0 ≤ a j := by
  obtain ⟨n, p, hp, hz⟩ := z.property
  rw [hz, moduleToGroupAlgebra_fraction_coefficient] at ha
  obtain ⟨hd, hn⟩ := polynomialToGroupAlgebra_support p hp _ ha
  constructor
  · simp only [Pi.add_apply, Finset.sum_add_distrib,
      sum_productExponent, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, ← Finset.mul_sum] at hd
    omega
  · intro j hj
    simpa only [Pi.add_apply, Pi.smul_apply, productExponent_apply, ite_eq_right hj,
      smul_zero, add_zero] using hn j

def pieceToLaurent (s : Finset J) (d : ℤ) : Piece (R := R) s d →+ Laurent J R d :=
  (Finsupp.subtypeDomainAddMonoidHom (p := fun a : J → ℤ => ∑ j, a j = d)).comp
    ((AddMonoidAlgebra.coeffAddEquiv).toAddMonoidHom.comp
      ((moduleToGroupAlgebra s).comp (degreePiece grading grading (product s)
        s.card (product_mem s) d).subtype))

@[simp] theorem pieceToLaurent_coefficient (s : Finset J) (d : ℤ)
    (z : Piece (R := R) s d) (a : Monomial J d) :
    pieceToLaurent s d z a = (moduleToGroupAlgebra s z.val).coeff a.val := rfl

theorem pieceToLaurent_regular (s : Finset J) (d : ℤ) (z : Piece (R := R) s d) :
    RegularOn (s : Set J) (pieceToLaurent s d z) := by
  intro a ha j hj
  by_contra hjs
  exact (not_lt_of_ge ((piece_support s d z a.val ha).2 j hjs)) hj

theorem pieceToLaurent_injective (s : Finset J) (d : ℤ) :
    Function.Injective (pieceToLaurent (R := R) s d) := by
  intro z w h
  apply Subtype.ext
  apply moduleToGroupAlgebra_injective s
  ext a
  by_cases ha : ∑ j, a j = d
  · exact congrArg (fun l : Laurent J R d => l ⟨a, ha⟩) h
  · have hz : (moduleToGroupAlgebra s z.val).coeff a = 0 := by
      by_contra hz
      exact ha (piece_support s d z a hz).1
    have hw : (moduleToGroupAlgebra s w.val).coeff a = 0 := by
      by_contra hw
      exact ha (piece_support s d w a hw).1
    rw [hz, hw]

theorem exists_cleared_exponent (s : Finset J) (a : J → ℤ)
    (ha : ∀ j, j ∉ s → 0 ≤ a j) :
    ∃ (n : ℕ) (b : J →₀ ℕ), natExponentHom b = a + n • productExponent s := by
  classical
  let n : ℕ := ∑ j, (-a j).toNat
  have hnn : ∀ j, 0 ≤ a j + (n : ℤ) := by
    intro j
    have hn : (-a j).toNat ≤ n :=
      Finset.single_le_sum (fun k _ => Nat.zero_le ((-a k).toNat)) (Finset.mem_univ j)
    have hn' : ((-a j).toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  have hnonneg : ∀ j, 0 ≤ (a + n • productExponent s) j := by
    intro j
    by_cases hj : j ∈ s
    · simpa [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, productExponent_apply, hj] using hnn j
    · simpa only [Pi.add_apply, Pi.smul_apply, productExponent_apply, ite_eq_right hj,
        smul_zero, add_zero] using ha j hj
  refine ⟨n, Finsupp.equivFunOnFinite.symm (fun j => ((a + n • productExponent s) j).toNat), ?_⟩
  funext j
  exact Int.toNat_of_nonneg (hnonneg j)

theorem single_in_piece_range (s : Finset J) (d : ℤ) (a : Monomial J d) (r : R)
    (ha : ∀ j, j ∉ s → 0 ≤ a.val j) :
    ∃ z : Piece (R := R) s d, pieceToLaurent s d z = Finsupp.single a r := by
  classical
  obtain ⟨n, b, hb⟩ := exists_cleared_exponent s a.val ha
  have hdeg : Finsupp.weight (1 : J → ℤ) b = d + (n : ℤ) * (s.card : ℤ) := by
    simp only [Finsupp.weight_eq_sum, Pi.one_apply, nsmul_eq_mul, mul_one]
    change (∑ j, natExponentHom b j) = _
    rw [hb]
    simp only [Pi.add_apply, Finset.sum_add_distrib,
      sum_productExponent, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, ← Finset.mul_sum, a.property]
  let z : Piece (R := R) s d := ⟨fraction (product s) (MvPolynomial.monomial b r) n,
    n, MvPolynomial.monomial b r, MvPolynomial.isWeightedHomogeneous_monomial _ b r hdeg, rfl⟩
  have hz : moduleToGroupAlgebra s z.val = AddMonoidAlgebra.single a.val r := by
    change moduleToGroupAlgebra s (fraction (product s) (MvPolynomial.monomial b r) n) = _
    rw [moduleToGroupAlgebra_fraction]
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single b r) * _ = _
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, hb]
    simp
  refine ⟨z, ?_⟩
  ext a'
  rw [pieceToLaurent_coefficient, hz]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  congr 1
  exact propext Subtype.val_inj

theorem pieceToLaurent_surjective_regular (s : Finset J) (d : ℤ) (p : Laurent J R d)
    (hp : RegularOn (s : Set J) p) :
    ∃ z : Piece (R := R) s d, pieceToLaurent s d z = p := by
  classical
  have hs : ∀ a ∈ p.support, ∃ z : Piece (R := R) s d,
      pieceToLaurent s d z = Finsupp.single a (p a) := by
    intro a ha
    apply single_in_piece_range
    intro j hj
    by_contra hn
    exact hj (hp a (Finsupp.mem_support_iff.mp ha) j (lt_of_not_ge hn))
  choose z hz using hs
  refine ⟨∑ a ∈ p.support, if h : a ∈ p.support then z a h else 0, ?_⟩
  rw [map_sum]
  calc
    _ = ∑ a ∈ p.support, Finsupp.single a (p a) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [dite_eq_left ha, hz]
    _ = p := p.sum_single

omit [Fintype J] in
theorem moduleToGroupAlgebra_smul (s : Finset J) (p : MvPolynomial J R)
    (z : LocalizedModule (Submonoid.powers (product (R := R) s)) (MvPolynomial J R)) :
    moduleToGroupAlgebra s (p • z) = polynomialToGroupAlgebra p * moduleToGroupAlgebra s z := by
  change ringLocalizationMap s (moduleRingEquiv s (p • z)) =
    polynomialToGroupAlgebra p * ringLocalizationMap s (moduleRingEquiv s z)
  rw [map_smul, Algebra.smul_def, map_mul, ringLocalizationMap_base]

omit [Fintype J] in
theorem moduleToGroupAlgebra_restriction (s t : Finset J)
    (hst : product (R := R) s ∣ product t)
    (z : LocalizedModule (Submonoid.powers (product (R := R) s)) (MvPolynomial J R)) :
    moduleToGroupAlgebra t (restriction (product s) (product t) hst z) =
      moduleToGroupAlgebra s z := by
  induction z using LocalizedModule.induction_on with
  | _ p den =>
    obtain ⟨n, hn⟩ := den.property
    have hden : den = powerDenominator (product (R := R) s) n := Subtype.ext hn.symm
    subst den
    change moduleToGroupAlgebra t (restriction (product s) (product t) hst
      (fraction (product s) p n)) = moduleToGroupAlgebra s (fraction (product s) p n)
    apply ((product_isUnit (R := R) s).pow n).mul_left_cancel
    rw [← map_pow, ← moduleToGroupAlgebra_smul, ← moduleToGroupAlgebra_smul,
      ← map_smul, power_smul_fraction, restriction_fraction_zero]
    simp only [moduleToGroupAlgebra_fraction, zero_smul, neg_zero]

theorem pieceToLaurent_restriction [DecidableEq J] {s t : Finset J} (hst : s ⊆ t)
    (d : ℤ) (z : Piece (R := R) s d) :
    pieceToLaurent t d (setRestriction grading grading MvPolynomial.X variable_mem hst d z) =
      pieceToLaurent s d z := by
  ext a
  change (moduleToGroupAlgebra t (restriction (product s) (product t)
    (coverProduct_dvd grading MvPolynomial.X variable_mem hst) z.val)).coeff a.val =
    (moduleToGroupAlgebra s z.val).coeff a.val
  exact congrArg (fun l : GroupAlgebra (J := J) (R := R) => l.coeff a.val)
    (moduleToGroupAlgebra_restriction s t
      (coverProduct_dvd grading MvPolynomial.X variable_mem hst) z.val)

end
end PiExponent.GradedPolynomialLaurent

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesGradedModule
section
namespace OAI

namespace PiExponent.ReesGradedModule
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesPolynomialPresentation PiExponent.GradedPolynomialLaurent
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {R J : Type*} [CommRing R] [Fintype J] (I : Ideal R) (a : J → I)

abbrev integerPiece : ℤ → AddSubgroup (reesAlgebra I) :=
  NatToIntGrading.piece (piece I)

instance integerGradedRing : GradedRing (integerPiece I) where
  toGradedMonoid := NatToIntGrading.gradedMonoid (piece I)
  toDecomposition := NatToIntGrading.decomposition (piece I)

def ordinaryPowerEquivIntegerPiece (n : ℕ) : ↥(I ^ n : Ideal R) ≃+ integerPiece I (n : ℤ) :=
  (ReesPushdown.ordinaryPowerEquivPiece I n).toAddEquiv

theorem polynomial_negative_eq_zero (n : ℕ) (p : MvPolynomial J R)
    (hp : p ∈ grading (J := J) (R := R) (.negSucc n)) : p = 0 := by
  apply MvPolynomial.IsWeightedHomogeneous.eq_zero_of_no_monomials hp
  intro b hb
  have hnonneg : 0 ≤ Finsupp.weight (1 : J → ℤ) b := by
    rw [Finsupp.weight_eq_sum]
    exact Finset.sum_nonneg fun j _ => by simp
  omega

theorem presentation_integer_mem {d : ℤ} {p : MvPolynomial J R}
    (hp : p ∈ grading (J := J) (R := R) d) :
    presentation I a p ∈ integerPiece I d := by
  cases d with
  | ofNat n =>
      change presentation I a p ∈ piece I n
      apply presentation_homogeneous_mem I a
      change p ∈ MvPolynomial.weightedHomogeneousSubmodule R (1 : J → ℤ) (n : ℤ) at hp
      rw [GradedH0.integer_grading_eq_homogeneous (R := R) (ι := J) n] at hp
      exact hp
  | negSucc n =>
      rw [polynomial_negative_eq_zero n p hp, map_zero]
      exact zero_mem _

def gradedPresentation : grading (J := J) (R := R) →+*ᵍ integerPiece I where
  __ := (presentation I a).toRingHom
  map_mem := presentation_integer_mem I a

theorem presentation_degree_compatible (d : ℤ) (p : MvPolynomial J R) :
    presentation I a (DirectSum.decompose (grading (J := J) (R := R)) p d : MvPolynomial J R) =
      (DirectSum.decompose (integerPiece I) (presentation I a p) d : reesAlgebra I) :=
  (gradedPresentation I a).map_directSumDecompose

theorem gradedScalarAction :
    letI := presentationAlgebra I a
    SetLike.GradedSMul (grading (J := J) (R := R)) (integerPiece I) := by
  let := presentationAlgebra I a
  constructor
  intro i j p z hp hz
  change presentation I a p * z ∈ integerPiece I (i + j)
  exact SetLike.mul_mem_graded (presentation_integer_mem I a hp) hz

theorem finite_graded_module
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    letI := presentationAlgebra I a
    Module.Finite (MvPolynomial J R) (reesAlgebra I) ∧
      SetLike.GradedSMul (grading (J := J) (R := R)) (integerPiece I) := by
  exact ⟨finite_presented_module I a ha, gradedScalarAction I a⟩

end
end PiExponent.ReesGradedModule

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Ampleness.ReesLocalizedChart
section
namespace OAI

namespace PiExponent.ReesLocalizedChart
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {R J : Type*} [CommRing R] [Fintype J]
variable (I : Ideal R) (a : J → I) (j : J)

abbrev LocalizationModule :=
  letI := presentationAlgebra I a
  LocalizedModule (Submonoid.powers (MvPolynomial.X j : MvPolynomial J R)) (reesAlgebra I)

def localizationEvaluation : LocalizationModule I a j →+ Localization.Away (a j).val := by
  letI := presentationAlgebra I a
  exact LocalizedAlgebraEvaluation.evaluation (Submonoid.powers (MvPolynomial.X j))
    (Submonoid.powers (a j).val) (evaluation I) (by
      rintro ⟨_, k, rfl⟩
      refine ⟨k, ?_⟩
      change (a j).val ^ k = evaluation I (presentation I a (MvPolynomial.X j ^ k))
      simp only [map_pow, presentation_X, evaluation_generator])

omit [Fintype J] in
theorem localizationEvaluation_fraction (m : reesAlgebra I) (k : ℕ) :
    letI := presentationAlgebra I a
    localizationEvaluation I a j (fraction (MvPolynomial.X j : MvPolynomial J R) m k) =
      IsLocalization.mk' (Localization.Away (a j).val) (evaluation I m)
        (powerDenominator (a j).val k) := by
  let := presentationAlgebra I a
  unfold localizationEvaluation fraction
  rw [LocalizedAlgebraEvaluation.evaluation_mk]
  congr 1
  apply Subtype.ext
  change evaluation I (presentation I a (MvPolynomial.X j ^ k)) = (a j).val ^ k
  simp only [map_pow, presentation_X, evaluation_generator]

abbrev Piece (n : ℕ) :=
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  degreePiece (grading (J := J) (R := R)) (integerPiece I)
    (MvPolynomial.X j) 1 (variable_mem j) (n : ℤ)

def pieceEvaluation (n : ℕ) : Piece I a j n →+ Localization.Away (a j).val := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact (localizationEvaluation I a j).comp (Piece I a j n).subtype

theorem pieceEvaluation_injective (n : ℕ) : Function.Injective (pieceEvaluation I a j n) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨k, m, hm, hrep⟩ := z.property
  have hm' : m ∈ piece I (n + k) := by
    change m ∈ integerPiece I (↑(n + k))
    simpa only [Nat.cast_add, mul_one] using hm
  have heval : evaluation I m = (m : Polynomial R).coeff (n + k) := evaluation_piece I ⟨m, hm'⟩
  change localizationEvaluation I a j z.val = 0 at hz
  rw [hrep, localizationEvaluation_fraction] at hz
  obtain ⟨⟨b, hb⟩, hbm⟩ := (IsLocalization.mk'_eq_zero_iff
    (M := Submonoid.powers (a j).val) (S := Localization.Away (a j).val) _ _).mp hz
  obtain ⟨l, rfl⟩ := hb
  apply Subtype.ext
  change z.val = 0
  rw [hrep, fraction_eq_zero]
  refine ⟨l, ?_⟩
  change presentation I a (MvPolynomial.X j ^ l) * m = 0
  rw [map_pow, presentation_X]
  apply Subtype.ext
  change (generator I (a j) : Polynomial R) ^ l * (m : Polynomial R) = 0
  rw [(mem_piece I (n + k) m).mp hm', generator_val,
    Polynomial.monomial_pow, Polynomial.monomial_mul_monomial]
  rw [heval] at hbm
  simp only [hbm, map_zero]

theorem pieceEvaluation_mem_chartPower (n : ℕ) (z : Piece I a j n) :
    ∃ s : ↥((I ^ n).map (chartBase I (a j))),
      chartMap I (a j) s.val = pieceEvaluation I a j n z := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨k, m, hm, hrep⟩ := z.property
  have hm' : m ∈ piece I (n + k) := by
    change m ∈ integerPiece I (↑(n + k))
    simpa only [Nat.cast_add, mul_one] using hm
  let q : chart I (a j) := HomogeneousLocalization.Away.mk (piece I)
    (generator_mem I (a j)) (n + k) m (by simpa using hm')
  have hmem : (chartBase I (a j) (a j).val) ^ n * q ∈
      (I ^ n).map (chartBase I (a j)) := by
    rw [ReesPushdown.chart_ordinaryPower_principal]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span (by simp))
  refine ⟨⟨(chartBase I (a j) (a j).val) ^ n * q, hmem⟩, ?_⟩
  change chartMap I (a j) ((chartBase I (a j) (a j).val) ^ n * q) =
    localizationEvaluation I a j z.val
  have hmap : chartMap I (a j) ((chartBase I (a j) (a j).val) ^ n) =
      algebraMap R (Localization.Away (a j).val) ((a j).val ^ n) := by
    calc
      _ = (chartMap I (a j) (chartBase I (a j) (a j).val)) ^ n :=
        (chartMap I (a j)).map_pow _ n
      _ = _ := by rw [chartMap_base, map_pow]
  rw [hrep, localizationEvaluation_fraction, map_mul, hmap]
  change (algebraMap R (Localization.Away (a j).val) ((a j).val ^ n)) *
    chartMap I (a j) (HomogeneousLocalization.Away.mk (piece I)
      (generator_mem I (a j)) (n + k) m _) = _
  rw [chartMap_mk, IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply IsLocalization.mk'_eq_of_eq
  change (a j).val ^ (n + k) * evaluation I m =
    (a j).val ^ k * ((a j).val ^ n * evaluation I m)
  rw [pow_add]
  ring

theorem chartPower_mem_pieceEvaluation (n : ℕ)
    (s : ↥((I ^ n).map (chartBase I (a j)))) :
    ∃ z : Piece I a j n, pieceEvaluation I a j n z = chartMap I (a j) s.val := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨k, b, hb, hs⟩ := ReesPushdown.chart_ordinaryPower_fraction I (a j) n s.val s.property
  let m := ReesPushdown.ordinaryPowerEquivPiece I (n + k) ⟨b, hb⟩
  have hm : m.val ∈ integerPiece I ((n : ℤ) + (k : ℤ) * 1) := by
    have hm0 : m.val ∈ integerPiece I (↑(n + k)) := m.property
    simpa only [Nat.cast_add, mul_one] using hm0
  let z : Piece I a j n := ⟨fraction (MvPolynomial.X j : MvPolynomial J R) m.val k,
    k, m.val, hm, rfl⟩
  refine ⟨z, ?_⟩
  change localizationEvaluation I a j (fraction (MvPolynomial.X j : MvPolynomial J R) m.val k) = _
  rw [localizationEvaluation_fraction, hs]
  have heval : evaluation I m.val = b := by
    rw [evaluation_piece I m]
    exact ReesPushdown.ordinaryPowerEquivPiece_apply_coeff I (n + k) ⟨b, hb⟩
  rw [heval]
  rfl

def chartPowerMap (n : ℕ) : Piece I a j n →+ ↥((I ^ n).map (chartBase I (a j))) where
  toFun z := (pieceEvaluation_mem_chartPower I a j n z).choose
  map_zero' := by
    apply Subtype.ext
    apply chartMap_injective I (a j)
    rw [(pieceEvaluation_mem_chartPower I a j n 0).choose_spec, map_zero]
    change 0 = chartMap I (a j) 0
    exact (map_zero _).symm
  map_add' z w := by
    apply Subtype.ext
    apply chartMap_injective I (a j)
    change chartMap I (a j) _ = chartMap I (a j) (_ + _)
    rw [(pieceEvaluation_mem_chartPower I a j n (z+w)).choose_spec, map_add, map_add,
      (pieceEvaluation_mem_chartPower I a j n z).choose_spec,
      (pieceEvaluation_mem_chartPower I a j n w).choose_spec]

theorem chartPowerMap_evaluation (n : ℕ) (z : Piece I a j n) :
    chartMap I (a j) (chartPowerMap I a j n z).val = pieceEvaluation I a j n z :=
  (pieceEvaluation_mem_chartPower I a j n z).choose_spec

def chartPowerEquiv (n : ℕ) : Piece I a j n ≃+ ↥((I ^ n).map (chartBase I (a j))) :=
  AddEquiv.ofBijective (chartPowerMap I a j n) ⟨by
    intro z w hzw
    apply pieceEvaluation_injective I a j n
    rw [← chartPowerMap_evaluation, ← chartPowerMap_evaluation, hzw], by
    intro s
    obtain ⟨z, hz⟩ := chartPower_mem_pieceEvaluation I a j n s
    refine ⟨z, ?_⟩
    apply Subtype.ext
    apply chartMap_injective I (a j)
    rw [chartPowerMap_evaluation, hz]⟩

end
end PiExponent.ReesLocalizedChart

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.CechZeroAdditive
section
namespace OAI

namespace PiExponent.GeometrySupport.CechZeroAdditive
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open CechOne CechHigher
universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R)

def differentialHom (q : ℕ) : Cochain R U M q →+ Cochain R U M (q + 1) where
  toFun := differential R U M
  map_zero' := differential_zero R U M
  map_add' c b := by
    funext t
    simp only [differential, Pi.add_apply, restrictHom_add, smul_add, Finset.sum_add_distrib]

def cycles (q : ℕ) : AddSubgroup (Cochain R U M q) := (differentialHom R U M q).ker

@[simp] theorem mem_cycles (q : ℕ) (c : Cochain R U M q) :
    c ∈ cycles R U M q ↔ differential R U M c = 0 := Iff.rfl

def augmentationHom (V : Opens X) (hUV : ∀ i, U i ≤ V) :
    (freeOpen R V ⟶ M) →+ cycles R U M 0 where
  toFun f := ⟨augmentation R U M V hUV f, augmentation_closed R U M V hUV f⟩
  map_zero' := by
    apply Subtype.ext
    funext t
    exact comp_zero
  map_add' f g := by
    apply Subtype.ext
    funext t
    exact restrictHom_add R _ f g

def sectionsEquiv (V : Opens X) (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i) :
    (freeOpen R V ⟶ M) ≃+ cycles R U M 0 :=
  AddEquiv.ofBijective (augmentationHom R U M V hUV) ⟨by
    intro f g hfg
    exact CechZero.augmentation_injective R U M V hUV hcover (congrArg Subtype.val hfg), by
    intro c
    obtain ⟨f, hf⟩ := CechZero.augmentation_exists R U M V hUV hcover c.val c.property
    exact ⟨f, Subtype.ext hf⟩⟩

@[simp] theorem sectionsEquiv_val (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (f : freeOpen R V ⟶ M) :
    (sectionsEquiv R U M V hUV hcover f).val = augmentation R U M V hUV f := rfl

end
end PiExponent.GeometrySupport.CechZeroAdditive

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.GradedCechBound
section
namespace OAI

namespace PiExponent.FiniteTupleCech
noncomputable section
open scoped BigOperators
open GradedCech (tupleSet tupleSet_comp_subset tupleSet_subset)
variable {J : Type*} [DecidableEq J] (D : Finset J → Type*)
  [∀ s, AddCommGroup (D s)]
  (r : ∀ {s t : Finset J}, s ⊆ t → D s →+ D t)
  (rid : ∀ s (z : D s), r (s := s) le_rfl z = z)
  (rcomp : ∀ {s t u : Finset J} (hst : s ⊆ t) (htu : t ⊆ u) (z : D s),
    r htu (r hst z) = r (hst.trans htu) z)

abbrev Cochain (q : ℕ) := ∀ t : Fin (q + 1) → J, D (tupleSet t)

def differential {q : ℕ} (c : Cochain D q) : Cochain D (q + 1) :=
  fun t => ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    r (tupleSet_comp_subset t i.succAbove) (c (t ∘ i.succAbove))

lemma differential_zero {q : ℕ} : differential D r (0 : Cochain D q) = 0 := by
  funext t
  simp [differential]

lemma differential_add {q : ℕ} (a b : Cochain D q) :
    differential D r (a + b) = differential D r a + differential D r b := by
  funext t
  simp only [differential, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

lemma differential_sub {q : ℕ} (a b : Cochain D q) :
    differential D r (a - b) = differential D r a - differential D r b := by
  funext t
  simp only [differential, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]

lemma mem_tupleSet {n : ℕ} (t : Fin n → J) (i : Fin n) : t i ∈ tupleSet t :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

def liftTo (s : Finset J) {n : ℕ} (t : Fin n → J) (ht : tupleSet t ⊆ s) :
    Fin n → s := fun i => ⟨t i, ht (mem_tupleSet t i)⟩

def evaluate (s : Finset J) {q : ℕ} (c : Cochain D q) :
    ProjectiveMonomialCechHigher.Cochain s (D s) q :=
  fun t => r (tupleSet_subset s Subtype.val (fun j => j.property) t) (c (Subtype.val ∘ t))

include rcomp in
lemma evaluate_differential (s : Finset J) {q : ℕ} (c : Cochain D q) :
    evaluate D r s (differential D r c) =
      ProjectiveMonomialCechHigher.differential (evaluate D r s c) := by
  funext t
  simp only [evaluate, differential, ProjectiveMonomialCechHigher.differential,
    map_sum, map_zsmul, rcomp]
  rfl

include rid rcomp in
lemma differential_squared {q : ℕ} (c : Cochain D q) :
    differential D r (differential D r c) = 0 := by
  funext t
  have h := congrFun (ProjectiveMonomialCechHigher.differential_squared
    (evaluate D r (tupleSet t) c)) (liftTo (tupleSet t) t le_rfl)
  rw [← evaluate_differential D r rcomp, ← evaluate_differential D r rcomp] at h
  change r le_rfl (differential D r (differential D r c) t) = 0 at h
  simpa only [rid, Pi.zero_apply] using h

lemma tuple_card_lt_of_missing {s : Finset J} {n : ℕ} (t : Fin n → J)
    (ht : tupleSet t ⊆ s) (j : J) (hj : j ∈ s) (hmiss : ∀ i, t i ≠ j) :
    (tupleSet t).card < s.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨ht, ?_⟩
  intro he
  have hmem : j ∈ tupleSet t := he.symm ▸ hj
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact hmiss i hi

def assemble {q k : ℕ}
    (B : ∀ s : Finset J, s.card = k → ProjectiveMonomialCechHigher.Cochain s (D s) q) :
    Cochain D q := fun t =>
  if h : (tupleSet t).card = k then B (tupleSet t) h (liftTo (tupleSet t) t le_rfl) else 0

include rid in
lemma assemble_restrict {q k : ℕ}
    (B : ∀ s : Finset J, s.card = k → ProjectiveMonomialCechHigher.Cochain s (D s) q)
    (hB : ∀ s hs, TupleCechBound.FullSupport (B s hs))
    (s : Finset J) (hs : s.card = k) (t : Fin (q + 1) → J) (ht : tupleSet t ⊆ s) :
    r ht (assemble D B t) = B s hs (liftTo s t ht) := by
  classical
  by_cases he : tupleSet t = s
  · subst s
    simp only [assemble, dite_eq_left hs, rid]
  · have hlt : (tupleSet t).card < k := by
      rw [← hs]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht, he⟩)
    rw [assemble, dite_eq_right (ne_of_lt hlt), map_zero]
    symm
    have hnot : ¬ s ⊆ tupleSet t := fun h => he (Finset.Subset.antisymm ht h)
    obtain ⟨j, hj, hjt⟩ := Finset.not_subset.mp hnot
    apply hB s hs _ ⟨j, hj⟩
    intro i hi
    have heq : t i = j := congrArg Subtype.val hi
    exact hjt (heq ▸ mem_tupleSet t i)

lemma differential_assemble_below {q k : ℕ}
    (B : ∀ s : Finset J, s.card = k → ProjectiveMonomialCechHigher.Cochain s (D s) q)
    (t : Fin (q + 2) → J) (ht : (tupleSet t).card < k) :
    differential D r (assemble D B) t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hle := Finset.card_le_card (tupleSet_comp_subset t i.succAbove)
  have hne : (tupleSet (t ∘ i.succAbove)).card ≠ k := by omega
  simp only [assemble, dite_eq_right hne, map_zero, smul_zero]

variable [Fintype J]

include rid rcomp in

theorem level_correction {q k : ℕ} (hq : Fintype.card J ≤ q + 1)
    (c : Cochain D (q + 1)) (hc : differential D r c = 0)
    (hv : ∀ t, (tupleSet t).card < k → c t = 0) :
    ∃ b : Cochain D q,
      (∀ t, (tupleSet t).card < k → differential D r b t = 0) ∧
      (∀ t, (tupleSet t).card = k → differential D r b t = c t) := by
  classical
  have hlocal (s : Finset J) (hs : s.card = k) :
      ∃ b : ProjectiveMonomialCechHigher.Cochain s (D s) q,
        ProjectiveMonomialCechHigher.differential b = evaluate D r s c ∧
        TupleCechBound.FullSupport b := by
    apply TupleCechBound.fullSupport_primitives
    · simpa only [Fintype.card_coe] using (Finset.card_le_univ s).trans hq
    · rw [← evaluate_differential D r rcomp, hc]
      funext t
      exact map_zero _
    · intro t j hj
      have hsub := tupleSet_subset s Subtype.val (fun j => j.property) t
      have hlt : (tupleSet (Subtype.val ∘ t)).card < k := by
        rw [← hs]
        apply tuple_card_lt_of_missing (Subtype.val ∘ t) hsub j.val j.property
        intro i he
        exact hj i (Subtype.ext he)
      change r hsub (c (Subtype.val ∘ t)) = 0
      rw [hv _ hlt, map_zero]
  choose B hB hfull using hlocal
  refine ⟨assemble D B, differential_assemble_below D r B, ?_⟩
  intro t ht
  let s := tupleSet t
  calc
    differential D r (assemble D B) t =
        ProjectiveMonomialCechHigher.differential (B s ht) (liftTo s t le_rfl) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z => (-1 : ℤ) ^ i.val • z)
        (assemble_restrict D r rid B hfull s ht (t ∘ i.succAbove)
          (tupleSet_comp_subset t i.succAbove))
    _ = evaluate D r s c (liftTo s t le_rfl) := congrFun (hB s ht) _
    _ = c t := rid s (c t)

include rid rcomp in

theorem primitives {q : ℕ} (hq : Fintype.card J ≤ q + 1)
    (c : Cochain D (q + 1)) (hc : differential D r c = 0) :
    ∃ b : Cochain D q, differential D r b = c := by
  classical
  have hlevels : ∀ k : ℕ, ∃ b : Cochain D q,
      ∀ t, (tupleSet t).card < k → differential D r b t = c t := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      let a := c - differential D r b
      have ha : differential D r a = 0 := by
        rw [differential_sub, hc, differential_squared D r rid rcomp, sub_self]
      have hav : ∀ t, (tupleSet t).card < k → a t = 0 := by
        intro t ht
        change c t - differential D r b t = 0
        rw [hb t ht, sub_self]
      obtain ⟨e, helo, heeq⟩ := level_correction D r rid rcomp hq a ha hav
      refine ⟨b + e, ?_⟩
      intro t ht
      rw [differential_add, Pi.add_apply]
      by_cases hlt : (tupleSet t).card < k
      · rw [hb t hlt, helo t hlt, add_zero]
      · have heq : (tupleSet t).card = k := by omega
        rw [heeq t heq]
        change differential D r b t + (c t - differential D r b t) = c t
        abel
  obtain ⟨b, hb⟩ := hlevels (Fintype.card J + 1)
  refine ⟨b, funext (fun t => hb t ?_)⟩
  exact Nat.lt_succ_of_le (Finset.card_le_univ (tupleSet t))

end
end PiExponent.FiniteTupleCech

namespace PiExponent.GradedCechBound
noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {σR σM : Type*} [SetLike σR R]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σR) (𝓜 : ℤ → σM)
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedSMul 𝒜 𝓜]
  {J : Type*} [Fintype J] [DecidableEq J]
  (x : J → R) (hx : ∀ j, x j ∈ 𝒜 1) (d : ℤ)

theorem primitives {q : ℕ} (hq : Fintype.card J ≤ q + 1)
    (c : GradedCech.Cochain 𝒜 𝓜 x hx d (q + 1))
    (hc : GradedCech.differential 𝒜 𝓜 x hx d c = 0) :
    ∃ b : GradedCech.Cochain 𝒜 𝓜 x hx d q,
      GradedCech.differential 𝒜 𝓜 x hx d b = c := by
  exact FiniteTupleCech.primitives
    (fun s => GradedCech.IntersectionPiece 𝒜 𝓜 x hx s d)
    (fun {_ _} h => GradedCech.setRestriction 𝒜 𝓜 x hx h d)
    (fun s z => GradedCech.setRestriction_refl 𝒜 𝓜 x hx s d z)
    (fun {_ _ _} hst htu z => GradedCech.setRestriction_comp 𝒜 𝓜 x hx hst htu d z)
    hq c hc

end
end PiExponent.GradedCechBound

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.GradedCechExactness
section
namespace OAI

namespace PiExponent.GradedCechExactness
noncomputable section
open PiExponent.GradedCech PiExponent.GradedLocalizationExact
variable {R K F M σR σK σF σM J : Type*} [CommRing R]
  [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
  [AddCommGroup M] [Module R M]
  [SetLike σR R]
  [SetLike σK K] [AddSubgroupClass σK K]
  [SetLike σF F] [AddSubgroupClass σF F]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σR) (𝓚 : ℤ → σK) (𝓕 : ℤ → σF) (𝓜 : ℤ → σM)
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedSMul 𝒜 𝓚]
  [SetLike.GradedSMul 𝒜 𝓕] [SetLike.GradedSMul 𝒜 𝓜]
  [DirectSum.Decomposition 𝓚] [DirectSum.Decomposition 𝓕] [DirectSum.Decomposition 𝓜]
  [DecidableEq J] (x : J → R) (hx : ∀ j, x j ∈ 𝒜 1)
  (f : K →ₗ[R] F) (g : F →ₗ[R] M)
  (hf : ∀ i z, f (DirectSum.decompose 𝓚 z i : K) =
    (DirectSum.decompose 𝓕 (f z) i : F))
  (hg : ∀ i z, g (DirectSum.decompose 𝓕 z i : F) =
    (DirectSum.decompose 𝓜 (g z) i : M))
  (hinj : Function.Injective f) (hex : Function.Exact f g) (hsurj : Function.Surjective g)

include hf hg hinj hex hsurj in

theorem augmentation_recovery_of_shortExact (d : ℤ)
    (hfree : ∀ c : Cochain 𝒜 𝓕 x hx d 0,
      differential 𝒜 𝓕 x hx d c = 0 → ∃ p : 𝓕 d, augmentation 𝒜 𝓕 x hx d p = c)
    (hkernel : ∀ c : Cochain 𝒜 𝓚 x hx d 1,
      differential 𝒜 𝓚 x hx d c = 0 → ∃ b : Cochain 𝒜 𝓚 x hx d 0,
        differential 𝒜 𝓚 x hx d b = c) :
    ∀ c : Cochain 𝒜 𝓜 x hx d 0,
      differential 𝒜 𝓜 x hx d c = 0 → ∃ m : 𝓜 d, augmentation 𝒜 𝓜 x hx d m = c := by
  let pf := preserves_of_compatible 𝓚 𝓕 f hf
  let pg := preserves_of_compatible 𝓕 𝓜 g hg
  apply GradedCechRecovery.augmentation_surjective_on_closed
    (differentialHom 𝒜 𝓚 x hx d 0) (differentialHom 𝒜 𝓚 x hx d 1)
    (differentialHom 𝒜 𝓕 x hx d 0) (differentialHom 𝒜 𝓕 x hx d 1)
    (differentialHom 𝒜 𝓜 x hx d 0)
    (cochainMap 𝒜 𝓚 x hx 𝓕 f pf d 0) (cochainMap 𝒜 𝓚 x hx 𝓕 f pf d 1)
    (cochainMap 𝒜 𝓚 x hx 𝓕 f pf d 2)
    (cochainMap 𝒜 𝓕 x hx 𝓜 g pg d 0) (cochainMap 𝒜 𝓕 x hx 𝓜 g pg d 1)
    (augmentation 𝒜 𝓕 x hx d) (augmentation 𝒜 𝓜 x hx d)
    (globalPieceMap 𝓕 𝓜 g pg d)
  · exact cochainMap_surjective 𝒜 𝓕 x hx 𝓜 d 0 g hg hsurj
  · intro c hc
    exact (cochainMap_exact 𝒜 𝓚 x hx 𝓕 𝓜 d 1 f g hf hg hex c).mp hc
  · exact cochainMap_injective 𝒜 𝓚 x hx 𝓕 f pf d 2 hinj
  · intro c
    exact (cochainMap_differential 𝒜 𝓚 x hx 𝓕 f pf d c).symm
  · intro c
    exact (cochainMap_differential 𝒜 𝓚 x hx 𝓕 f pf d c).symm
  · intro c
    exact cochainMap_differential 𝒜 𝓕 x hx 𝓜 g pg d c
  · intro c
    exact (cochainMap_exact 𝒜 𝓚 x hx 𝓕 𝓜 d 0 f g hf hg hex).apply_apply_eq_zero c
  · exact differential_squared 𝒜 𝓕 x hx d
  · intro p
    exact (augmentation_natural 𝒜 𝓕 x hx 𝓜 g pg d p).symm
  · exact hfree
  · exact hkernel

include hf hg hinj hex hsurj in

theorem primitives_of_shortExact (d : ℤ) (q : ℕ)
    (hfree : ∀ c : Cochain 𝒜 𝓕 x hx d (q + 1),
      differential 𝒜 𝓕 x hx d c = 0 → ∃ b : Cochain 𝒜 𝓕 x hx d q,
        differential 𝒜 𝓕 x hx d b = c)
    (hkernel : ∀ c : Cochain 𝒜 𝓚 x hx d (q + 1 + 1),
      differential 𝒜 𝓚 x hx d c = 0 → ∃ b : Cochain 𝒜 𝓚 x hx d (q + 1),
        differential 𝒜 𝓚 x hx d b = c) :
    ∀ c : Cochain 𝒜 𝓜 x hx d (q + 1),
      differential 𝒜 𝓜 x hx d c = 0 → ∃ b : Cochain 𝒜 𝓜 x hx d q,
        differential 𝒜 𝓜 x hx d b = c := by
  let pf := preserves_of_compatible 𝓚 𝓕 f hf
  let pg := preserves_of_compatible 𝓕 𝓜 g hg
  intro c hc
  obtain ⟨b, hb⟩ := cochainMap_surjective 𝒜 𝓕 x hx 𝓜 d (q + 1) g hg hsurj c
  have hdb : cochainMap 𝒜 𝓕 x hx 𝓜 g pg d (q + 1 + 1)
      (differential 𝒜 𝓕 x hx d b) = 0 := by
    rw [cochainMap_differential, hb, hc]
  obtain ⟨a, ha⟩ := (cochainMap_exact 𝒜 𝓚 x hx 𝓕 𝓜 d (q + 1 + 1)
    f g hf hg hex (differential 𝒜 𝓕 x hx d b)).mp hdb
  have hclosed : differential 𝒜 𝓚 x hx d a = 0 := by
    apply cochainMap_injective 𝒜 𝓚 x hx 𝓕 f pf d (q + 1 + 1 + 1) hinj
    rw [map_zero, cochainMap_differential, ha, differential_squared]
  obtain ⟨v, hv⟩ := hkernel a hclosed
  have hcorrected : differential 𝒜 𝓕 x hx d
      (b - cochainMap 𝒜 𝓚 x hx 𝓕 f pf d (q + 1) v) = 0 := by
    rw [differential_sub, ← cochainMap_differential, hv, ha, sub_self]
  obtain ⟨p, hp⟩ := hfree _ hcorrected
  refine ⟨cochainMap 𝒜 𝓕 x hx 𝓜 g pg d q p, ?_⟩
  rw [← cochainMap_differential, hp, map_sub,
    (cochainMap_exact 𝒜 𝓚 x hx 𝓕 𝓜 d (q + 1) f g hf hg hex).apply_apply_eq_zero,
    sub_zero, hb]

end
end PiExponent.GradedCechExactness

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.GradedPolynomialCech
section
namespace OAI

namespace PiExponent.GradedPolynomialCech
noncomputable section
open scoped BigOperators
open PiExponent.GradedLocalizationExact PiExponent.GradedCech PiExponent.GradedPolynomialLaurent PiExponent.ProjectiveMonomialCech
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]

def intersectionToPiece (s : Finset J) (d : ℤ) :
    IntersectionPiece (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem s d →+ Piece (R := R) s d where
  toFun z := ⟨z.val, z.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def intersectionToLaurent (s : Finset J) (d : ℤ) :
    IntersectionPiece (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem s d →+ Laurent J R d :=
  (pieceToLaurent s d).comp (intersectionToPiece s d)

@[simp] theorem intersectionToLaurent_apply (s : Finset J) (d : ℤ)
    (z : IntersectionPiece (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem s d) :
    intersectionToLaurent s d z = pieceToLaurent s d z := rfl

def cochainToLaurent (d : ℤ) (q : ℕ) :
    Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q →+
      ProjectiveMonomialCechHigher.Cochain J (Laurent J R d) q where
  toFun c t := intersectionToLaurent (tupleSet t) d (c t)
  map_zero' := by funext t; exact map_zero _
  map_add' c b := by funext t; exact map_add _ _ _

@[simp] theorem cochainToLaurent_apply (d : ℤ) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q)
    (t : Fin (q + 1) → J) :
    cochainToLaurent d q c t = pieceToLaurent (tupleSet t) d (c t) := rfl

theorem cochainToLaurent_injective (d : ℤ) (q : ℕ) :
    Function.Injective (cochainToLaurent (J := J) (R := R) d q) := by
  intro c b h
  funext t
  exact pieceToLaurent_injective (tupleSet t) d (congrFun h t)

theorem cochainToLaurent_regular (d : ℤ) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q) :
    ProjectiveMonomialCechHigher.Regular (cochainToLaurent d q c) := by
  intro t a ha j hj
  have h := pieceToLaurent_regular (tupleSet t) d (c t) a ha j hj
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
  exact ⟨k, hk⟩

theorem cochainToLaurent_surjective_regular (d : ℤ) (q : ℕ)
    (c : ProjectiveMonomialCechHigher.Cochain J (Laurent J R d) q)
    (hc : ProjectiveMonomialCechHigher.Regular c) :
    ∃ b, cochainToLaurent d q b = c := by
  have ht (t : Fin (q + 1) → J) : ∃ b : Piece (R := R) (tupleSet t) d,
      pieceToLaurent (tupleSet t) d b = c t := by
    apply pieceToLaurent_surjective_regular
    intro a ha j hj
    obtain ⟨k, hk⟩ := hc t a ha j hj
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
  choose b hb using ht
  exact ⟨b, funext hb⟩

theorem cochainToLaurent_differential (d : ℤ) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q) :
    cochainToLaurent d (q + 1) (differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d c) =
      ProjectiveMonomialCechHigher.differential (cochainToLaurent d q c) := by
  funext t
  change intersectionToLaurent (tupleSet t) d
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        setRestriction (grading (J := J) (R := R)) (grading (J := J) (R := R))
          MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  apply congrArg (fun z : Laurent J R d => (-1 : ℤ) ^ k.val • z)
  exact pieceToLaurent_restriction (R := R) (tupleSet_comp_subset t k.succAbove) d
    ⟨(c (t ∘ k.succAbove)).val, (c (t ∘ k.succAbove)).property⟩

theorem nonnegative_polynomial_cech_exact (d : ℤ) (hd : 0 ≤ d) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d (q + 1))
    (hc : differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d c = 0) :
    ∃ b : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q,
      differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d b = c := by
  have hclosed : ProjectiveMonomialCechHigher.differential (cochainToLaurent d (q + 1) c) = 0 := by
    rw [← cochainToLaurent_differential, hc, map_zero]
  obtain ⟨b, hb, hdb⟩ := ProjectiveMonomialCechHigher.nonnegative_twist_cech_exact_all_positive
    hd (cochainToLaurent d (q + 1) c) (cochainToLaurent_regular d (q + 1) c) hclosed
  obtain ⟨a, ha⟩ := cochainToLaurent_surjective_regular d q b hb
  refine ⟨a, ?_⟩
  apply cochainToLaurent_injective d (q + 1)
  rw [cochainToLaurent_differential, ha, hdb]

theorem nonnegative_polynomial_augmentation_recovery (d : ℤ) (hd : 0 ≤ d)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) (MvPolynomial.X : J → MvPolynomial J R)
      variable_mem d 0)
    (hc : differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d c = 0) :
    ∃ m : (grading (J := J) (R := R)) d,
      augmentation (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d m = c := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
      refine ⟨0, ?_⟩
      funext t
      exact isEmptyElim (t 0)
  | inr h =>
      have hclosed : ProjectiveMonomialCechHigher.differential (cochainToLaurent d 0 c) = 0 := by
        rw [← cochainToLaurent_differential, hc, map_zero]
      have hreg (j : J) : RegularOn {j} (cochainToLaurent d 0 c (fun _ => j)) := by
        simpa only [Set.range_const] using cochainToLaurent_regular d 0 c (fun _ => j)
      obtain ⟨p, hpreg, hp⟩ := GradedSerre.compatible_vertices_are_polynomial hd
        (fun j => cochainToLaurent d 0 c (fun _ => j)) hreg
        (GradedH0.zeroth_cocycle_vertices_eq _ hclosed)
      obtain ⟨z, hzL⟩ := pieceToLaurent_surjective_regular (R := R) ∅ d p (by simpa using hpreg)
      obtain ⟨n, m, hm, hz⟩ := z.property
      have hm' : m ∈ (grading (J := J) (R := R)) d := by simpa using hm
      refine ⟨⟨m, hm'⟩, ?_⟩
      funext t
      apply pieceToLaurent_injective (tupleSet t) d
      have ht : t = fun _ => t 0 := by
        funext i
        exact congrArg t (show i = 0 by omega)
      calc
        _ = pieceToLaurent ∅ d z := by
          ext a
          change (moduleToGroupAlgebra (tupleSet t) (fraction (product (tupleSet t)) m 0)).coeff a.val =
            (moduleToGroupAlgebra ∅ z.val).coeff a.val
          rw [hz]
          simp only [moduleToGroupAlgebra_fraction_coefficient, zero_smul,
            productExponent, Finset.sum_empty, smul_zero, add_zero]
        _ = p := hzL
        _ = pieceToLaurent (tupleSet t) d (c t) := by
          change p = cochainToLaurent d 0 c t
          rw [ht, hp]

end
end PiExponent.GradedPolynomialCech

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Polynomials.GradedLocalizationFree
section
namespace OAI

namespace PiExponent.GradedLocalizationFree

noncomputable section
open scoped BigOperators
open GradedLocalizationExact

variable {R J σR : Type*} [CommRing R] [Fintype J]
  [SetLike σR R] [AddSubgroupClass σR R]

def coordinateMap (a : R) :
    LocalizedModule (Submonoid.powers a) (J → R) →ₗ[R]
      (J → LocalizedModule (Submonoid.powers a) R) :=
  LinearMap.pi (fun j => localizedMap a (LinearMap.proj j))

omit [Fintype J] in
@[simp] theorem coordinateMap_fraction (a : R) (v : J → R) (n : ℕ) (j : J) :
    coordinateMap a (fraction a v n) j = fraction a (v j) n := by
  change localizedMap a (LinearMap.proj (φ := fun _ : J => R) j) (fraction a v n) = _
  exact localizedMap_fraction a (LinearMap.proj (φ := fun _ : J => R) j) v n

theorem coordinateMap_injective (a : R) : Function.Injective (coordinateMap (J := J) a) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro z hz
  change coordinateMap a z = 0 at hz
  change z = 0
  induction z using LocalizedModule.induction_on with
  | _ v s =>
    obtain ⟨n, hn⟩ := s.property
    have hs : s = powerDenominator a n := Subtype.ext hn.symm
    subst s
    change coordinateMap a (fraction a v n) = 0 at hz
    have hcoord : ∀ j, ∃ k : ℕ, a ^ k • v j = 0 := by
      intro j
      apply (fraction_eq_zero a (v j) n).mp
      have h := congrFun hz j
      simpa only [coordinateMap_fraction, Pi.zero_apply] using h
    choose k hk using hcoord
    let K : ℕ := ∑ j, k j
    apply (fraction_eq_zero a v n).mpr
    refine ⟨K, ?_⟩
    funext j
    have hj : k j ≤ K := Finset.single_le_sum (fun i _ => Nat.zero_le (k i))
      (Finset.mem_univ j)
    change a ^ K • v j = 0
    calc
      a ^ K • v j = (a ^ (K - k j) * a ^ k j) • v j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      _ = 0 := by rw [mul_smul, hk j, smul_zero]

variable (𝒜 : ℤ → σR) [SetLike.GradedMonoid 𝒜]
  (w : J → ℤ) (a : R) (e : ℤ) (ha : a ∈ 𝒜 e) (d : ℤ)

def coordinatePieces :
    degreePiece 𝒜 (ShiftedFreeGrading.piece 𝒜 w) a e ha d →+
      (∀ j, degreePiece 𝒜 𝒜 a e ha (d - w j)) where
  toFun z j := ⟨coordinateMap a z.val j, by
    obtain ⟨n, v, hv, hz⟩ := z.property
    refine ⟨n, v j, ?_, ?_⟩
    · have h := hv j
      change v j ∈ 𝒜 (d + (n : ℤ) * e - w j) at h
      convert h using 1
      ring_nf
    · rw [hz, coordinateMap_fraction]⟩
  map_zero' := by
    funext j
    exact Subtype.ext (congrFun (map_zero (coordinateMap a)) j)
  map_add' z z' := by
    funext j
    exact Subtype.ext (congrFun (map_add (coordinateMap a) z.val z'.val) j)

@[simp] theorem coordinatePieces_coe
    (z : degreePiece 𝒜 (ShiftedFreeGrading.piece 𝒜 w) a e ha d) (j : J) :
    (coordinatePieces 𝒜 w a e ha d z j).val = coordinateMap a z.val j := rfl

theorem coordinatePieces_injective : Function.Injective (coordinatePieces 𝒜 w a e ha d) := by
  intro z z' h
  apply Subtype.ext
  apply coordinateMap_injective a
  funext j
  exact congrArg Subtype.val (congrFun h j)

theorem coordinatePieces_surjective : Function.Surjective (coordinatePieces 𝒜 w a e ha d) := by
  classical
  intro z
  have hz : ∀ j, ∃ (n : ℕ) (m : R),
      m ∈ 𝒜 (d - w j + (n : ℤ) * e) ∧ (z j).val = fraction a m n :=
    fun j => (z j).property
  choose n m hm hzm using hz
  let N : ℕ := ∑ j, n j
  have hn (j : J) : n j ≤ N := Finset.single_le_sum
    (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ j)
  let v : J → R := fun j => a ^ (N - n j) • m j
  have hv : v ∈ ShiftedFreeGrading.piece 𝒜 w (d + (N : ℤ) * e) := by
    intro j
    have h := power_smul_mem 𝒜 𝒜 a e ha (hm j) (N - n j)
    change v j ∈ 𝒜 (d + (N : ℤ) * e - w j)
    dsimp only [v]
    convert h using 1
    rw [Nat.cast_sub (hn j)]
    ring_nf
  refine ⟨⟨fraction a v N, N, v, hv, rfl⟩, ?_⟩
  funext j
  apply Subtype.ext
  change coordinateMap a (fraction a v N) j = (z j).val
  rw [coordinateMap_fraction, hzm]
  change fraction a (a ^ (N - n j) • m j) N = fraction a (m j) (n j)
  have hc := fraction_cancel a (m j) (n j) (N - n j)
  simpa only [Nat.add_sub_of_le (hn j)] using hc

def shiftedFreeEquiv :
    degreePiece 𝒜 (ShiftedFreeGrading.piece 𝒜 w) a e ha d ≃+
      (∀ j, degreePiece 𝒜 𝒜 a e ha (d - w j)) :=
  AddEquiv.ofBijective (coordinatePieces 𝒜 w a e ha d)
    ⟨coordinatePieces_injective 𝒜 w a e ha d,
      coordinatePieces_surjective 𝒜 w a e ha d⟩

@[simp] theorem shiftedFreeEquiv_apply
    (z : degreePiece 𝒜 (ShiftedFreeGrading.piece 𝒜 w) a e ha d) (j : J) :
    (shiftedFreeEquiv 𝒜 w a e ha d z j).val = coordinateMap a z.val j := rfl

end
end PiExponent.GradedLocalizationFree

end OAI
end
