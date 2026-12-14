-- Adapted from the Apache-2.0 rational-log project, RationalLogMatrixBridge.
-- Replace the additive marker j by an arbitrary function k(j).
import Proof

namespace AHProof.Jets
open IrrationalityReview.RationalLogMatrixBridge
open scoped BigOperators
open OAI.PiExponent
open OAI.PiExponent.FormalMatrixBridge
open OAI.PiExponent.DistinctMultiplicative
open IrrationalityReview.OAIFormalLogAdapter
open IrrationalityReview.RationalLogArithmeticAssembly

noncomputable section
set_option maxHeartbeats 1200000

def centeredMatrix {m : ℕ} (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℝ)
    (k : Fin K → ℕ) (y : Fin K → ℂ) (r : Fin m → ℂ) (T : Fin m → ℕ) :
    Matrix (InterpolationMatrix.Row K v0 θ w H) (InterpolationMatrix.Column w0 w H) ℂ :=
  fun ρ c => centeredEntry (y ρ.1) r (fun i => InterpolationMatrix.truncatedLog (T i))
    (k ρ.1) (ρ.2.1 0) (fun i => ρ.2.1 i.succ) (c.1 0) (fun i => c.1 i.succ)

theorem centeredMatrix_mulVec_eq_coeff {m : ℕ}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℝ)
    (k : Fin K → ℕ) (y : Fin K → ℂ) (r : Fin m → ℂ) (T : Fin m → ℕ)
    (x : InterpolationMatrix.Column w0 w H → ℂ)
    (ρ : InterpolationMatrix.Row K v0 θ w H) :
    (centeredMatrix K w0 v0 θ w H k y r T).mulVecLin x ρ =
      MvPowerSeries.coeff (InterpolationMatrix.exponentVector ρ.2.val)
        (truncatedFormalJetAt (y ρ.1) (fun i => ((k ρ.1) : ℂ) * r i) T
          (polynomialOfCoefficients
            (realWeightedSimplex (InterpolationMatrix.columnWeights w0 w) H) x)) := by
  classical
  change (∑ c, centeredMatrix K w0 v0 θ w H k y r T ρ c * x c) = _
  change _ = MvPowerSeries.coeff (InterpolationMatrix.exponentVector ρ.2.val)
    (truncatedFormalJetAt (y ρ.1) (fun i => ((k ρ.1) : ℂ) * r i) T
      (∑ c : InterpolationMatrix.Column w0 w H,
        MvPolynomial.monomial (InterpolationMatrix.exponentVector c.val) (x c)))
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun c _ =>
    (centeredEntry_eq_coeff_truncatedFormalJetAt _ _ _ _ _ _ _).symm)

theorem centeredMatrix_surjective_of_rational_packets {m : ℕ} {α : Type*}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (k : Fin K → ℕ) (y : Fin K → ℂ) (r : Fin m → ℂ) (T : Fin m → ℕ)
    (P : α → OAI.PiExponentApprox.FramePolynomial m)
    (hdegree : ∀ a, OAI.PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights w0 w) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a j => JetGeometry.rationalCoefficientPacket V H
      (truncatedFormalJetAt (y j) (fun i => (k j : ℂ) * r i) T (P a)))) :
    Function.Surjective (centeredMatrix K w0 v0 θ w (H : ℝ) k y r T).mulVecLin := by
  classical
  have hrow' : (fun i => (V i : ℝ)) = InterpolationMatrix.rowWeights v0 θ w := funext hrow
  have hW : ∀ i, 0 < InterpolationMatrix.columnWeights w0 w i := fun i => Fin.cases hw0 hw i
  intro target
  let e := rationalJetIndexEquiv V hV H
  let z : Fin K → JetGeometry.RationalCoefficientPacket (R := ℂ) V H :=
    fun j d => target (j, ⟨(e d).val, by simpa only [← hrow'] using (e d).property⟩)
  obtain ⟨a, ha⟩ := hpacket z
  let x : InterpolationMatrix.Column w0 w (H : ℝ) → ℂ :=
    fun c => (P a).coeff (InterpolationMatrix.exponentVector c.val)
  refine ⟨x, ?_⟩
  funext ρ
  rw [centeredMatrix_mulVec_eq_coeff]
  change MvPowerSeries.coeff (InterpolationMatrix.exponentVector ρ.2.val)
    (truncatedFormalJetAt (y ρ.1) (fun i => ((k ρ.1) : ℂ) * r i) T
      (polynomialOfCoefficients
        (realWeightedSimplex (InterpolationMatrix.columnWeights w0 w) (H : ℝ))
        (fun c => (P a).coeff (InterpolationMatrix.exponentVector c.val)))) = target ρ
  rw [polynomialOfCoefficients_of_weighted _ hW _ (P a) (hdegree a)]
  let b : ↥(strictWeightedSimplex (fun i => (V i : ℝ)) (H : ℝ)) :=
    ⟨ρ.2.val, by simpa only [hrow'] using ρ.2.property⟩
  have hh := congrFun (congrFun ha ρ.1) (e.symm b)
  change MvPowerSeries.coeff (e.symm b).val
    (truncatedFormalJetAt (y ρ.1) (fun i => ((k ρ.1) : ℂ) * r i) T (P a)) =
      z ρ.1 (e.symm b) at hh
  simpa only [e, rationalJetIndexEquiv_symm_val, b, z, Equiv.apply_symm_apply] using hh

theorem centeredMatrix_surjective_of_formal_packets {m : ℕ} {α : Type*}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (k : Fin K → ℕ) (y : Fin K → ℂ) (r : Fin m → ℂ) (T : Fin m → ℕ)
    (hT : ∀ i, V i.succ ≤ (T i : ℚ) * V 0)
    (P : α → OAI.PiExponentApprox.FramePolynomial m)
    (hdegree : ∀ a, OAI.PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights w0 w) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a j => JetGeometry.rationalCoefficientPacket V H
      (formalJetAt (y j) (fun i => (k j : ℂ) * r i) (P a)))) :
    Function.Surjective (centeredMatrix K w0 v0 θ w (H : ℝ) k y r T).mulVecLin := by
  apply centeredMatrix_surjective_of_rational_packets K w0 v0 θ w H hw0 hw V hV hrow k y r T P hdegree
  exact (centered_formal_packets_surjective_iff_truncated V (fun i => (hV i).le)
    H T hT y (fun j : Fin K => fun i => (k j : ℂ) * r i) P).mp hpacket

theorem nonzero_centered_minor_of_actual_packet_surjective {m : ℕ}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (W V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hsource : ∀ i, (W i : ℝ) = InterpolationMatrix.columnWeights w0 w i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (k : Fin K → ℕ) (y : Fin K → ℂ) (r : Fin m → ℂ) (T : Fin m → ℕ)
    (hT : ∀ i, V i.succ ≤ (T i : ℚ) * V 0)
    (hpacket : Function.Surjective (packetMapAt W V H y
      (fun j : Fin K => fun i => (k j : ℂ) * r i))) :
    ∃ selection : InterpolationMatrix.Row K v0 θ w (H : ℝ) →
        InterpolationMatrix.Column w0 w (H : ℝ),
      Function.Injective selection ∧
        ((centeredMatrix K w0 v0 θ w (H : ℝ) k y r T).submatrix id selection).det ≠ 0 := by
  apply InterpolationMatrix.exists_full_row_minor_of_surjective
  apply centeredMatrix_surjective_of_formal_packets K w0 v0 θ w H hw0 hw V hV hrow k y r T hT
    (fun P : WeightedPolynomialsAt m W H => P.val)
  · intro P d hd
    have hp := P.property d hd
    change Finsupp.weight (fun i => (W i : ℝ)) d ≤ (H : ℝ) at hp
    simpa only [Finsupp.weight_eq_sum, nsmul_eq_mul, hsource,
      OAI.PiExponentApprox.monomialWeight, mul_comm] using hp
  · exact hpacket

end
end AHProof.Jets
