import Proof.Growth
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

theorem windows (ℓ d B : ℕ) [Fact ℓ.Prime] (δ t g : ℝ) (hd : 0 < d) (hB : 1 < B)
    (ht : 0 < t) (hg : 0 ≤ g) (hgap : 1 < t*δ) :
    ∀ᶠ n : ℕ in atTop, ∀ K C : ℕ, d^n ≤ 2*K → (C:ℝ) * (2:ℝ)^(δ*n) ≤ (d:ℝ)^n →
      Nonempty (Window ℓ K (2^n) C (g*B^n) t) := by
  obtain ⟨W, hW⟩ := exists_nat_gt (max (B:ℝ) ((2:ℝ)^δ))
  obtain ⟨hwB,hwδ⟩ := max_lt_iff.mp hW
  have hw1 : (1:ℝ) < W := lt_trans (by exact_mod_cast hB) hwB
  have hw : (0:ℝ) < W := by linarith
  let P := (d:ℝ)*W
  have hP : (2:ℝ)^δ < P := hwδ.trans_le (le_mul_of_one_le_left hw.le (by exact_mod_cast hd))
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨l,_,θ,D,A,hθ,hdθ,hD,hA,hv,hA',hD',h⟩ := choose_cutoffs P δ t hP ht hgap
  obtain ⟨F,η,hF,hFt,hη,he⟩ := get_constants A D θ t ht hθ h
  have hdp := hθ.trans hdθ
  have hr := dim_limit l 2 2 _ (by positivity) hA'
  have hu := dim_limit l 2 2 (P*(D:ℝ)^l/(2:ℝ)^δ) (by positivity)
    ((div_lt_one (by positivity)).mpr hD')
  let R := P*(θ:ℝ)^l
  have hR : 0 < R := by unfold R; positivity
  have hvlim := dim_limit l (Arithmetic.lcmConstant*F) (kappaL ℓ 2) R⁻¹
    (by positivity) (inv_lt_one_of_one_lt₀ hv)
  have hglim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (B:ℝ)/W)
    ((div_lt_one hw).mpr hwB)).const_mul g
  have hwlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (W:ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hw1)).const_mul (Real.log 2)
  have htot := (((hglim.add hwlim).add hvlim).add_const (t/F))
  simp only [mul_zero,zero_add] at htot
  have hrp := div_pos (localRate_pos ℓ) ht
  filter_upwards [hr.eventually (gt_mem_nhds hη), hu.eventually (gt_mem_nhds (mul_pos hη hrp)),
    htot.eventually (gt_mem_nhds he)] with n hrn hun htotn
  intro K C hk hc
  have hK : 0 < (K:ℝ) := by
    have := pow_pos hd n
    exact_mod_cast (show 0 < K by omega)
  have hk' : (d:ℝ)^n ≤ 2*K := by exact_mod_cast hk
  let v : ℚ := 2*K*θ^(l*n)*W^n
  have ev : (v:ℝ) = 2*K*(θ:ℝ)^(l*n)*(W:ℝ)^n := by simp [v]
  have hv' : R^n ≤ (v:ℝ) := by
    rw [ev]
    unfold R P
    rw [mul_pow,mul_pow,← pow_mul]
    have hx := mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (W:ℝ)^n * (θ:ℝ)^(l*n))
    linarith
  have hv0 : 0 < (v:ℝ) := lt_of_lt_of_le (pow_pos hR n) hv'
  have hw0 : 0 < ((↑W^n:ℚ):ℝ) := by push_cast; positivity
  refine ⟨⟨l*n,v,(↑W)^n,θ,A,D,F,η,hv0,hw0,hθ,hdθ.trans hD,hA,hdp,hD.le,hF,hFt,?_,?_,?_,?_⟩⟩
  · rw [ev]
    push_cast
    field_simp
    norm_num
  · rw [ev]
    simp only [Rat.cast_pow,Rat.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]
    apply recast _ _ _ _ _ _ _ _ hK hθ (pow_pos hw n) hA (pow_pos hw n)
    rw [mul_pow,← pow_mul] at hrn
    convert mul_lt_mul_of_pos_right hrn (pow_pos hw n) using 1
    ring
  · rw [ev]
    apply recast _ _ _ _ _ _ _ _ hK hθ (pow_pos hw n) hdp hrp
    rw [Real.rpow_mul_natCast (by norm_num)] at hc
    rw [div_pow,mul_pow,← pow_mul] at hun
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hun
    rw [le_div_iff₀ (by positivity)]
    unfold P
    rw [mul_pow]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (W:ℝ)^n * (D:ℝ)^(l*n)) using 1 <;> ring
  · simp only [Rat.cast_pow,Rat.cast_natCast]
    simp only [div_pow,inv_pow] at htotn
    have hk2 := AHProof.kappaL_nonneg ℓ 2
    have hLC := Arithmetic.lcmConstant_pos
    have hle := div_le_div_of_nonneg_left
      (show 0 ≤ Arithmetic.lcmConstant*F*↑(l*n)+kappaL ℓ 2 by positivity) (pow_pos hR n) hv'
    simp only [div_eq_mul_inv] at hle htotn ⊢
    linarith only [hle,htotn]

end
end AHProof
