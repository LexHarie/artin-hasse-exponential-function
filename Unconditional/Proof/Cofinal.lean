-- Source/target weights and their separation are adapted from
-- RationalLogParameters and RationalLogGeometryParameters (Apache 2.0).
import Proof.AlgMatrix
open OAI.PiExponent RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

namespace Grid
structure Shape where
  m : ℕ
  K : ℕ
  w0 : ℚ
  v0 : ℚ
  theta : ℚ
  sigma : ℚ
  w0_pos : 0 < (w0:ℝ)
  v0_pos : 0 < (v0:ℝ)
  theta_pos : 0 < (theta:ℝ)
  sigma_pos : 0 < (sigma:ℝ)
  sigma_volume : (1+3*(sigma:ℝ))^(m+1)*((K:ℝ)*((w0:ℝ)/v0)*(theta:ℝ)^m) < 1
  sigma_theta : (1+(sigma:ℝ))*theta < 1
  q : ℕ → ℕ
  w : ℕ → ℝ
  w_zero : w 0 = 1
  w_log : ∀ n, w (n + 1) = (Nat.ceil (Real.log (q n)) : ℝ)
  w_one_le : ∀ i, 1 ≤ w i
  weight_growth : OAI.PiExponentApprox.SeparatedWeightGrowth m
    (OAI.PiExponentApprox.weightSeparationFactor m (interpolationSeparationConstant m sigma)
      w0 v0 theta) w

namespace Shape
variable (d : Shape)
noncomputable def rationalWeight : ℕ → ℚ
  | 0 => 1
  | n + 1 => (Nat.ceil (Real.log (d.q n)) : ℚ)

theorem cast_rationalWeight (i : ℕ) : (d.rationalWeight i : ℝ) = d.w i := by
  cases i with
  | zero => simpa [rationalWeight] using d.w_zero.symm
  | succ n => simpa [rationalWeight] using (d.w_log n).symm

theorem rationalWeight_pos (i : ℕ) : 0 < d.rationalWeight i := by
  have h : (0 : ℝ) < (d.rationalWeight i : ℝ) := by
    rw [d.cast_rationalWeight]
    exact zero_lt_one.trans_le (d.w_one_le i)
  exact_mod_cast h


theorem separated_weight_products
    (A B : Finset ℕ) (hcard : A.card = B.card)
    (hA : A ⊆ Finset.range (d.m + 1)) (hB : B ⊆ Finset.range (d.m + 1))
    (i : ℕ) (hi : 0 < i) (hiA : i ∈ A) (hiB : i ∉ B)
    (hbelow : ∀ j ∈ B \ A, j < i) :
    interpolationSeparationConstant d.m d.sigma *
      (∏ j ∈ B, OAI.PiExponentApprox.geometricJetWeight d.v0 d.theta d.w j) <
      ∏ j ∈ A, OAI.PiExponentApprox.geometricDegreeWeight d.w0 d.w j := by
  exact OAI.PiExponentApprox.geometric_weight_products_separated d.m
    (interpolationSeparationConstant d.m d.sigma) d.w0 d.v0 d.theta d.w
    (interpolationSeparationConstant_pos d.m d.sigma d.sigma_pos)
    d.w0_pos d.v0_pos d.theta_pos d.w_zero d.w_one_le d.weight_growth
    A B hcard hA hB i hi hiA hiB hbelow


end Shape
variable (d : Shape)
def sourceWeights : Fin (d.m + 1) → ℚ :=
  Fin.cases d.w0 (fun i => d.rationalWeight (i.val + 1))

def targetWeights : Fin (d.m + 1) → ℚ :=
  Fin.cases d.v0 (fun i => d.rationalWeight (i.val + 1) / d.theta)

@[simp] lemma sourceWeights_zero : (sourceWeights d) 0 = d.w0 := rfl
@[simp] lemma sourceWeights_succ (i : Fin d.m) :
    (sourceWeights d) i.succ = d.rationalWeight (i.val + 1) := rfl
@[simp] lemma targetWeights_zero : (targetWeights d) 0 = d.v0 := rfl
@[simp] lemma targetWeights_succ (i : Fin d.m) :
    (targetWeights d) i.succ = d.rationalWeight (i.val + 1) / d.theta := rfl

lemma sourceWeights_pos (i : Fin (d.m + 1)) : 0 < (sourceWeights d) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact_mod_cast d.w0_pos
  · simpa only [sourceWeights_succ] using d.rationalWeight_pos (i.val + 1)

lemma targetWeights_pos (i : Fin (d.m + 1)) : 0 < (targetWeights d) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact_mod_cast d.v0_pos
  · exact div_pos (d.rationalWeight_pos _) (by exact_mod_cast d.theta_pos)

lemma sourceWeights_cast (i : Fin (d.m + 1)) :
    ((sourceWeights d) i : ℝ) = OAI.PiExponentApprox.geometricDegreeWeight d.w0 d.w i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [OAI.PiExponentApprox.geometricDegreeWeight]
  · simp [OAI.PiExponentApprox.geometricDegreeWeight, d.cast_rationalWeight]

lemma targetWeights_cast (i : Fin (d.m + 1)) :
    ((targetWeights d) i : ℝ) = OAI.PiExponentApprox.geometricJetWeight d.v0 d.theta d.w i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [OAI.PiExponentApprox.geometricJetWeight]
  · simp [OAI.PiExponentApprox.geometricJetWeight, d.cast_rationalWeight]

lemma curve_fibre_product_ratio :
    (∏ i : Fin d.m, ((sourceWeights d) i.succ : ℝ)) /
      (∏ i : Fin d.m, ((targetWeights d) i.succ : ℝ)) = (d.theta : ℝ) ^ d.m := by
  have hp : (∏ i : Fin d.m, (d.rationalWeight (i.val + 1) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast ne_of_gt (d.rationalWeight_pos _))
  simp only [sourceWeights_succ, targetWeights_succ, Rat.cast_div,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hp]

lemma curve_product_ratio :
    (∏ i : Fin (d.m + 1), ((sourceWeights d) i : ℝ)) /
      (∏ i : Fin (d.m + 1), ((targetWeights d) i : ℝ)) =
      ((d.w0 : ℝ) / d.v0) * (d.theta : ℝ) ^ d.m := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_div_mul_comm, (curve_fibre_product_ratio d)]
  rfl

lemma curve_volume :
    (d.K : ℝ) * (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
      (∏ i, ((sourceWeights d) i : ℝ)) / (∏ i, ((targetWeights d) i : ℝ)) < 1 := by
  calc
    _ = (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
        ((d.K : ℝ) * ((∏ i, ((sourceWeights d) i : ℝ)) /
          (∏ i, ((targetWeights d) i : ℝ)))) := by ring
    _ = (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
        ((d.K : ℝ) * ((d.w0 : ℝ) / d.v0) * (d.theta : ℝ) ^ d.m) := by
      rw [(curve_product_ratio d)]
      ring
    _ < 1 := d.sigma_volume


lemma curve_coordinate_ratio (i : Fin d.m) :
    (1 + (d.sigma : ℝ)) * ((sourceWeights d) i.succ : ℝ) <
      ((targetWeights d) i.succ : ℝ) := by
  simp only [sourceWeights_succ, targetWeights_succ, Rat.cast_div]
  apply (lt_div_iff₀ d.theta_pos).mpr
  have hi : (0 : ℝ) < d.rationalWeight (i.val + 1) := by exact_mod_cast d.rationalWeight_pos _
  nlinarith [mul_lt_mul_of_pos_right d.sigma_theta hi]

lemma curve_separated_weight_products (A B : Finset (Fin (d.m + 1)))
    (hcard : A.card = B.card) (i : Fin (d.m + 1)) (hi : i ≠ 0)
    (hiA : i ∈ A) (hiB : i ∉ B)
    (hhigh : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) :
    PersistentWeightComparison.comparisonConstant d.m d.sigma *
      (∏ j ∈ B, ((targetWeights d) j : ℝ)) <
      ∏ j ∈ A, ((sourceWeights d) j : ℝ) := by
  classical
  let e : Fin (d.m + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hbound (S : Finset (Fin (d.m + 1))) : S.map e ⊆ Finset.range (d.m + 1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr k.isLt
  have hbelow : ∀ j ∈ B.map e \ A.map e, j < i.val := by
    intro j hj
    obtain ⟨hjB, hjA⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨k, hkB, rfl⟩ := Finset.mem_map.mp hjB
    by_contra hnot
    have hik : i ≤ k := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hnot)
    have hne : i ≠ k := fun h => hiB (h.symm ▸ hkB)
    have hkA := (hhigh k (lt_of_le_of_ne hik hne)).mpr hkB
    exact hjA (Finset.mem_map.mpr ⟨k, hkA, rfl⟩)
  have hn : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have h := d.separated_weight_products (A.map e) (B.map e)
    (by simpa using hcard) (hbound A) (hbound B) i.val hn
    (Finset.mem_map.mpr ⟨i, hiA, rfl⟩)
    (by
      intro hmem
      obtain ⟨a, haB, hai⟩ := Finset.mem_map.mp hmem
      have hai' : a = i := Fin.ext hai
      exact hiB (hai' ▸ haB))
    hbelow
  simpa only [Finset.prod_map, e, Function.Embedding.coeFn_mk,
    ← (targetWeights_cast d), ← (sourceWeights_cast d),
    PersistentWeightComparison.comparisonConstant, interpolationSeparationConstant] using h

theorem minor {E : Type} [Field E] [NumberField E] (a : Shape) (k : Fin a.K → ℕ)
    (y : Fin a.K → E) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (p : Fin a.m → ℤ) (hHq : ∀ i : Fin a.m, 2 ≤ a.q i.val)
    (F0 : ℝ) (hFθ : 2 < F0 * (a.theta:ℝ)) (L : ℝ) :
    let q := fun i : Fin a.m => a.q i.val
    ∃ H : ℚ, L ≤ (H:ℝ) ∧ ∃ f : InterpolationMatrix.Row a.K a.v0 a.theta
      (MatrixArithmetic.logWeights q) H → InterpolationMatrix.Column a.w0 (MatrixArithmetic.logWeights q) H,
      (algMat (MatrixArithmetic.truncationOrders q F0 a.v0) p k y f).det ≠ 0 := by
  classical
  let τ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let z := fun i => τ (y i)
  let cen : Fin a.K → Fin a.m → ℂ := fun j i => (k j:ℂ)*(p i:ℂ)
  have hA := DistinctMultiplicative.Degree.Weighted.eventual_interpolation_of_separated_weights
    (sourceWeights a)
    (targetWeights a)
    (sourceWeights_pos a)
    (targetWeights_pos a)
    a.K a.sigma (by exact_mod_cast a.sigma_pos)
    (curve_volume a)
    (curve_separated_weight_products a)
    (curve_coordinate_ratio a)
  obtain ⟨R', hR', _hW, _hV, hpacket⟩ := hA
  have hsurj := hpacket z cen (fun i => (map_ne_zero_iff τ τ.injective).mpr (hy0 i))
    (τ.injective.comp hy)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (R' : ℝ)) atTop atTop :=
    Tendsto.atTop_mul_const (by exact_mod_cast hR') tendsto_natCast_atTop_atTop
  obtain ⟨n, hpacket, hlarge⟩ := (hsurj.and (hlim.eventually (eventually_ge_atTop L))).exists
  let H := (n : ℚ) * (R' : ℚ)
  refine ⟨H,by simpa [H] using hlarge,?_⟩
  have hw0 : (0 : ℝ) < (a.w0 : ℝ) := a.w0_pos
  have hv0 : (0 : ℝ) < (a.v0 : ℝ) := a.v0_pos
  have hθ : (0 : ℝ) < (a.theta : ℝ) := a.theta_pos
  let Hq : Fin a.m → ℕ := fun i => a.q i.val
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights Hq i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hHq i)
  have hwl : ∀ i, MatrixArithmetic.logWeights Hq i = a.w (i.val + 1) :=
    fun i => (a.w_log i.val).symm
  set W := sourceWeights a with hW
  set V := targetWeights a with hV
  have hVpos : ∀ i, 0 < V i := targetWeights_pos a
  have hsource : ∀ i, (W i : ℝ) = InterpolationMatrix.columnWeights (a.w0 : ℝ)
      (MatrixArithmetic.logWeights Hq) i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hW, InterpolationMatrix.columnWeights]
    · rw [hW, sourceWeights_succ, a.cast_rationalWeight,
        InterpolationMatrix.columnWeights, Fin.cases_succ, hwl]
  have hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights (a.v0 : ℝ)
      (a.theta : ℝ) (MatrixArithmetic.logWeights Hq) i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hV, InterpolationMatrix.rowWeights]
    · rw [hV, targetWeights_succ, Rat.cast_div,
        a.cast_rationalWeight, InterpolationMatrix.rowWeights, Fin.cases_succ, hwl]
  have hT := IrrationalityReview.RationalLogMatrixBridge.truncationOrders_satisfy_packet_weight
    Hq hHq F0 (a.v0 : ℝ) (a.theta : ℝ) hv0 hθ (by linarith) V hrow
  obtain ⟨f,_,hd⟩ := Jets.nonzero_centered_minor_of_actual_packet_surjective
    a.K (a.w0:ℝ) (a.v0:ℝ) (a.theta:ℝ) (MatrixArithmetic.logWeights Hq) H
    hw0 hw W V hVpos hsource hrow k z (fun i => (p i:ℂ))
    (MatrixArithmetic.truncationOrders Hq F0 (a.v0:ℝ)) hT hpacket
  refine ⟨f,fun h => hd ?_⟩
  rw [← algMat_map (MatrixArithmetic.truncationOrders Hq F0 (a.v0:ℝ)) p k y f τ]
  have e := AlgHom.map_det τ (algMat (MatrixArithmetic.truncationOrders Hq F0 (a.v0:ℝ)) p k y f)
  rw [h, map_zero] at e
  exact e.symm

end Grid

end
end AHProof
