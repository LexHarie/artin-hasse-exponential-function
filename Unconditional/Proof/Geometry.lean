-- The bridge follows RidoutPadic/Mprime/Main.lean (Apache 2.0).
import Proof.Select
import RidoutPadic.Mprime.Main
import RidoutPadic.Basics.Bridge

open RidoutPadic OAI.PiExponent
namespace AHProof

theorem minor_supply : MinorSupply := by
  classical
  intro s Λ c R0 d a R hR hR1 p q L
  have hw0 : (0 : ℝ) < (a.w0 : ℝ) := a.w0_pos
  have hv0 : (0 : ℝ) < (a.v0 : ℝ) := a.v0_pos
  have hθ : (0 : ℝ) < (a.base.theta : ℝ) := a.base.theta_pos
  have hFθ : 2 < a.F0 * (a.base.theta : ℝ) := by
    have h := (div_lt_iff₀ hθ).mp a.F0_large
    linarith
  let Hq : Fin a.m → ℕ := fun i => a.q i.val
  have hHq : ∀ i, 2 ≤ Hq i := fun i => (a.approximations i.val).1
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights Hq i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hHq i)
  have hwl : ∀ i, MatrixArithmetic.logWeights Hq i = a.w (i.val + 1) :=
    fun i => (a.w_log i.val).symm
  let cen : Fin a.K → Fin a.m → ℂ := fun j i => (j.val : ℂ) * ((p i : ℂ) / (q i : ℂ))
  obtain ⟨H, hLH, hpacket⟩ := RidoutPadic.Mprime.cofinal_packets' a R hR hR1 cen L
  set W := RationalLogReview.GeometryParameters.sourceWeights a with hW
  set V := RationalLogReview.GeometryParameters.targetWeights a with hV
  have hVpos : ∀ i, 0 < V i := RationalLogReview.GeometryParameters.targetWeights_pos a
  have hsource : ∀ i, (W i : ℝ) = InterpolationMatrix.columnWeights (a.w0 : ℝ)
      (MatrixArithmetic.logWeights Hq) i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hW, InterpolationMatrix.columnWeights]
    · rw [hW, RationalLogReview.GeometryParameters.sourceWeights_succ, a.cast_rationalWeight,
        InterpolationMatrix.columnWeights, Fin.cases_succ, hwl]
  have hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights (a.v0 : ℝ)
      (a.base.theta : ℝ) (MatrixArithmetic.logWeights Hq) i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hV, InterpolationMatrix.rowWeights]
    · rw [hV, RationalLogReview.GeometryParameters.targetWeights_succ, Rat.cast_div,
        a.cast_rationalWeight, InterpolationMatrix.rowWeights, Fin.cases_succ, hwl]
  have hT := IrrationalityReview.RationalLogMatrixBridge.truncationOrders_satisfy_packet_weight
    Hq hHq a.F0 (a.v0 : ℝ) (a.base.theta : ℝ) hv0 hθ (by linarith) V hrow
  set y : Fin a.K → ℂ := fun j => ((R.num : ℂ) / ((R.den : ℤ) : ℂ)) ^ j.val with hy
  have hyR : (fun j : Fin a.K => (R : ℂ) ^ j.val) = y := by
    funext j
    rw [hy, Rat.cast_def, Int.cast_natCast]
  rw [hyR] at hpacket
  obtain ⟨selection, _hinj, hdetC⟩ :=
    IrrationalityReview.RationalLogMatrixBridge.nonzero_centered_minor_of_actual_packet_surjective
      a.K (a.w0 : ℝ) (a.v0 : ℝ) (a.base.theta : ℝ) (MatrixArithmetic.logWeights Hq)
      H hw0 hw W V hVpos hsource hrow y (fun i => (p i : ℂ) / (q i : ℂ))
      (MatrixArithmetic.truncationOrders Hq a.F0 (a.v0 : ℝ)) hT hpacket
  have hbr := RidoutPadic.Basics.ratMinor_bridge' a.K (a.w0 : ℝ) (a.v0 : ℝ) (a.base.theta : ℝ) (H : ℝ)
    (MatrixArithmetic.logWeights Hq) (MatrixArithmetic.truncationOrders Hq a.F0 (a.v0 : ℝ))
    R p q selection
  have hdet : (ratMinor a.K (a.w0 : ℝ) (a.v0 : ℝ) (a.base.theta : ℝ) (H : ℝ)
      (MatrixArithmetic.logWeights Hq) (MatrixArithmetic.truncationOrders Hq a.F0 (a.v0 : ℝ))
      R p q selection).det ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero] at hbr
    exact hdetC hbr.symm
  exact ⟨H,hLH,selection,hdet⟩

end AHProof

