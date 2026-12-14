import Proof.Conflict
import Proof.Parameters
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

lemma dim_limit (l : ℕ) (a b r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => (a*(↑(l*n):ℝ)+b)*r^n) atTop (𝓝 0) := by
  have h := ((tendsto_self_mul_const_pow_of_lt_one hr hr').const_mul (a*l)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul b)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with n
  push_cast
  ring

lemma recast (m : ℕ) (K θ w Q J r η : ℝ) (hK : 0 < K) (hθ : 0 < θ) (hw : 0 < w)
    (hQ : 0 < Q) (hr : 0 < r)
    (h : (2*(m:ℝ)+2) * (J*w*Q^m) < η*r) :
    J*(1/r) < η * (K * θ^m / (((m:ℝ)+1)*(2*K*θ^m*w)*Q^m)) := by
  field_simp
  linarith

lemma get_constants (A D θ t : ℝ) (ht : 0 < t) (hθ : 0 < θ)
    (h : 1-A < t*(D-θ)) :
    ∃ F η : ℝ, 0 < F ∧ 2 < F*θ ∧ 0 < η ∧ t/F < t*(D*(1-η)-θ)-(1-A*(1-η)) := by
  have htend : Tendsto (fun x : ℝ => t*(D*(1-x)-θ)-(1-A*(1-x))) (𝓝[>] 0)
      (𝓝 (t*(D*(1-0)-θ)-(1-A*(1-0)))) :=
    (by fun_prop : Continuous (fun x : ℝ => t*(D*(1-x)-θ)-(1-A*(1-x)))).continuousWithinAt
  obtain ⟨η,hη,hη'⟩ := ((eventually_mem_nhdsWithin).and (htend.eventually
    (lt_mem_nhds (show 0 < t*(D*(1-0)-θ)-(1-A*(1-0)) by linarith)))).exists
  have hz : Tendsto (fun x : ℝ => t/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨F,hF,hF',hf⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop (2/θ)).and (hz.eventually (gt_mem_nhds hη')))).exists
  exact ⟨F,η,hF,(div_lt_iff₀ hθ).mp hF',hη,hf⟩

end
end AHProof
