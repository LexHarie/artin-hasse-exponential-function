-- Adapted in part from telaviv/padic-log-irrationality-exponent
-- RidoutPadic/Mprime/Hadamard.lean, Apache 2.0. Modified for integer centres.
import RidoutPadic.Mprime.Hadamard
import RidoutPadic.Basics.Bridge
import MuBLog.Arith.Rows

namespace AHProof
open OAI.PiExponent
open InterpolationMatrix RidoutPadic RidoutPadic.Mprime MuBLog.Arith
noncomputable section

def excess {m : ℕ} (K : ℕ) (wstar : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ) :=
  Real.log 2 / wstar + ∑ i, Real.log ((K : ℝ) + T i) / w i

lemma binom_le {m : ℕ} (α β : Fin m → ℕ) (w : Fin m → ℝ) (H wstar : ℝ)
    (hsumαw : ∑ i, w i * (α i : ℝ) ≤ H) (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ w i) :
    (∏ i, ((α i).choose (β i) : ℝ)) ≤ Real.exp (H / wstar * Real.log 2) := by
    calc (∏ i, ((α i).choose (β i) : ℝ)) ≤ ∏ i, (2 : ℝ) ^ α i := by
          apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
          intro i _
          exact_mod_cast Nat.choose_le_two_pow (α i) (β i)
      _ = Real.exp ((∑ i, (α i : ℝ)) * Real.log 2) := by
          rw [Finset.prod_pow_eq_pow_sum, ← Nat.cast_sum, Real.exp_nat_mul,
            Real.exp_log (by norm_num)]
      _ ≤ Real.exp (H / wstar * Real.log 2) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          rw [le_div_iff₀ hws0]
          calc (∑ i, (α i : ℝ)) * wstar = ∑ i, wstar * (α i : ℝ) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
            _ ≤ ∑ i, w i * (α i : ℝ) :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hws i) (Nat.cast_nonneg _)
            _ ≤ H := hsumαw

lemma coeff_trunc_bound {m : ℕ} (T e : Fin m → ℕ) (k : ℕ) :
    ‖(∏ i, truncatedLog (T i) ^ e i).coeff k‖ ≤ ∏ i, (T i : ℝ) ^ e i := by
  let f := ∏ i, truncLog (T i) ^ e i
  have hz : (∏ i, truncatedLog (T i) ^ e i).coeff k = ((f.coeff k : ℚ) : ℂ) := by
    have hm : f.map (Rat.castHom ℂ) = ∏ i, truncatedLog (T i) ^ e i := by
      simp [f, Polynomial.map_prod, RidoutPadic.Basics.map_truncLog]
    rw [← hm, Polynomial.coeff_map, Rat.coe_castHom]
  rw [hz, Complex.norm_ratCast]
  have hd : Dom f (∏ i, geomSum (T i) ^ e i) :=
    Dom.prod _ _ _ (fun i _ => (dom_truncLog (T i)).pow (e i))
  have he := hd.abs_coeff_le k
  simp only [Polynomial.eval_prod,Polynomial.eval_pow,geomSum_eval] at he
  exact_mod_cast he

lemma scalar_le {m : ℕ} (K : ℕ) (T β : Fin m → ℕ) (w : Fin m → ℝ) (H wstar : ℝ)
    (s l : ℕ) (a : Fin m →₀ ℕ) (ha : a ∈ labels w H)
    (hK : 1 ≤ K) (hw : ∀ i, 0 < w i) (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ w i) :
    ‖clearedScalar T (fun i => ⌊H/w i⌋₊) β s a l‖ ≤
      (clearingDenominator w T H : ℝ) * Real.exp (H * excess K wstar w T) := by
  classical
  unfold clearedScalar
  split
  swap
  · rw [norm_zero]; positivity
  have hB := binom_le a β w H wstar ((mem_labels w hw H a).mp ha) hws0 hws
  have hG := coeff_trunc_bound T (fun i => a i - β i) (s-l)
  have hT : (∏ i, (T i : ℝ) ^ (a i - β i)) ≤
      Real.exp (H * ∑ i, Real.log ((K:ℝ) + T i) / w i) := by
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    have hk : 1 ≤ (K:ℝ) + T i := by
      have hk' : (1:ℝ) ≤ K := by exact_mod_cast hK
      exact hk'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hdeg : ((a i - β i : ℕ):ℝ) ≤ H / w i :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ((Nat.cast_le.mpr (label_degree hw ha i)).trans
        (Nat.floor_le (div_nonneg (le_trans (Finset.sum_nonneg fun i _ =>
          mul_nonneg (hw i).le (Nat.cast_nonneg (α:=ℝ) (a i))) ((mem_labels w hw H a).mp ha))
          (hw i).le)))
    calc
      _ ≤ ((K:ℝ) + T i) ^ (a i - β i) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _
      _ = Real.exp (((a i - β i : ℕ):ℝ)*Real.log ((K:ℝ)+T i)) := by
        rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hdeg (Real.log_nonneg hk)
  rw [norm_mul,norm_mul]
  simp only [norm_prod, norm_pow,Complex.norm_natCast]
  rw [show H * excess K wstar w T = H / wstar * Real.log 2 +
    H * ∑ i, Real.log ((K:ℝ)+T i)/w i by unfold excess; ring,Real.exp_add,← mul_assoc]
  unfold clearingDenominator
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) (hG.trans hT)
    (norm_nonneg _) (by positivity)

lemma vector_le {m : ℕ} (K : ℕ) (w0 H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ)
    (R : ℚ) (p : Fin m → ℤ) (c : Column w0 w H) (j l : ℕ) (hj : j < K)
    (a : Fin m →₀ ℕ) (Hgt : Fin m → ℕ) (wstar Rbar : ℝ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (hp : ∀ i, |(p i : ℝ)| ≤ Hgt i) (hH1 : ∀ i, 1 ≤ Hgt i)
    (hlogw : ∀ i, Real.log (Hgt i) ≤ w i) (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ w i)
    (hnum : |(R.num : ℝ)| ≤ Rbar) (hden : (R.den : ℝ) ≤ Rbar) :
    ‖rFactor R.num R.den K j (c.1 0) *
      vectorCoordinate (fun i => (p i:ℂ)) j a l (c.1 0) (fun i => c.1 i.succ)‖ ≤
    Real.exp (H * entryCost K w0 wstar Rbar w T + H - ∑ i, w i * (a i:ℝ)) := by
  classical
  let q : Fin m → ℕ := fun _ => 1
  have hqH : ∀ i, (q i:ℝ) ≤ Hgt i := fun i => Nat.cast_le.mpr (hH1 i)
  by_cases hle : ∀ i, a i ≤ c.1 i.succ
  swap
  · push Not at hle
    obtain ⟨i,hi⟩ := hle
    have hh : centerFactor (fun i => (j:ℂ)*(p i:ℂ)) a (fun i => c.1 i.succ) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Nat.choose_eq_zero_of_lt hi]
    rw [vectorCoordinate,hh,mul_zero,mul_zero,norm_zero]
    positivity
  set h := c.1 0 with hh
  set α : Fin m → ℕ := fun i => c.1 i.succ with hα
  set β : Fin m → ℕ := fun i => a i with hβ
  have hK : 1 ≤ K := by have := hj; omega
  have hjK : (j : ℝ) ≤ K := by exact_mod_cast (hj).le
  have hcol := InterpolationMatrix.column_weight_le hw0 hw c
  change w0 * (h : ℝ) + ∑ i, w i * (α i : ℝ) ≤ H at hcol
  have hαw : ∀ i, w i * (α i : ℝ) ≤ H := by
    intro i
    have hs : w i * (α i : ℝ) ≤ ∑ k, w k * (α k : ℝ) :=
      Finset.single_le_sum (f := fun k => w k * (α k : ℝ))
        (fun k _ => mul_nonneg (hw k).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
    nlinarith [mul_nonneg hw0.le (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hsumαw : ∑ i, w i * (α i : ℝ) ≤ H := by
    nlinarith [mul_nonneg hw0.le (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hhw : w0 * (h : ℝ) ≤ H := by
    have : 0 ≤ ∑ i, w i * (α i : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
    linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hw0.le (Nat.cast_nonneg _)) hhw
  have hRbar1 : 1 ≤ Rbar := by
    have : (1 : ℝ) ≤ R.den := by exact_mod_cast R.den_pos
    linarith

  have hF1 := binom_le α β w H wstar hsumαw hws0 hws
  -- factor 2: the base `R`
  have hF2 : |(R.num : ℝ)| ^ (j * h) * (R.den : ℝ) ^ ((K - 1 - j) * h) * 2 ^ h ≤
      Real.exp (H / w0 * (((K : ℝ) - 1) * Real.log Rbar + Real.log 2)) := by
    have hjK' : j ≤ K - 1 := by have := hj; omega
    calc |(R.num : ℝ)| ^ (j * h) * (R.den : ℝ) ^ ((K - 1 - j) * h) * 2 ^ h
        ≤ Rbar ^ (j * h) * Rbar ^ ((K - 1 - j) * h) * 2 ^ h := by
          gcongr
      _ = Rbar ^ ((K - 1) * h) * 2 ^ h := by
          rw [← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' hjK']
      _ = Real.exp ((h : ℝ) * (((K : ℝ) - 1) * Real.log Rbar + Real.log 2)) := by
          have e1 : Real.exp ((h : ℝ) * (((K : ℝ) - 1) * Real.log Rbar)) = Rbar ^ ((K - 1) * h) := by
            rw [show (h : ℝ) * (((K : ℝ) - 1) * Real.log Rbar) =
                (((K - 1) * h : ℕ) : ℝ) * Real.log Rbar by
                  push_cast [Nat.cast_sub hK]; ring,
              Real.exp_nat_mul, Real.exp_log (by linarith)]
          have e2 : Real.exp ((h : ℝ) * Real.log 2) = 2 ^ h := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [mul_add, Real.exp_add, e1, e2]
      _ ≤ Real.exp (H / w0 * (((K : ℝ) - 1) * Real.log Rbar + Real.log 2)) := by
          apply Real.exp_le_exp.mpr
          have hc : 0 ≤ ((K : ℝ) - 1) * Real.log Rbar + Real.log 2 := by
            have : (1 : ℝ) ≤ K := by exact_mod_cast hK
            have := Real.log_nonneg hRbar1
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
            nlinarith
          apply mul_le_mul_of_nonneg_right _ hc
          rw [le_div_iff₀ hw0]
          linarith
  -- factor 3: the X-factors
  have hL0 : ∀ i, 0 ≤ Real.log ((K : ℝ) + T i) := fun i =>
    Real.log_nonneg (by have : (1 : ℝ) ≤ K := by exact_mod_cast hK
                        have : (0 : ℝ) ≤ T i := Nat.cast_nonneg _
                        linarith)
  have hF3 : (∏ i, ((j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ)) ^ (α i - β i)) ≤
      Real.exp (H - ∑ i, (β i : ℝ) * w i + H * ∑ i, Real.log ((K : ℝ) + T i) / w i) := by
    have hbase : ∀ i, (j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ) ≤
        Real.exp (w i + Real.log ((K : ℝ) + T i)) := by
      intro i
      have hHg : (0 : ℝ) < Hgt i := by have := hH1 i; exact_mod_cast (show 0 < Hgt i by omega)
      have hKT : (0 : ℝ) < (K : ℝ) + T i := by
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK
        have : (0 : ℝ) ≤ T i := Nat.cast_nonneg _
        linarith
      calc (j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ) ≤ (Hgt i : ℝ) * ((K : ℝ) + T i) := by
            have h1 : (j : ℝ) * |(p i : ℝ)| ≤ (K : ℝ) * Hgt i :=
              mul_le_mul hjK (hp i) (abs_nonneg _) (Nat.cast_nonneg _)
            have h2 : (q i : ℝ) * (T i : ℝ) ≤ (Hgt i : ℝ) * T i :=
              mul_le_mul_of_nonneg_right (hqH i) (Nat.cast_nonneg _)
            nlinarith
        _ = Real.exp (Real.log (Hgt i) + Real.log ((K : ℝ) + T i)) := by
            rw [Real.exp_add, Real.exp_log hHg, Real.exp_log hKT]
        _ ≤ Real.exp (w i + Real.log ((K : ℝ) + T i)) := by
            gcongr
            exact hlogw i
    calc (∏ i, ((j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ)) ^ (α i - β i))
        ≤ ∏ i, Real.exp (w i + Real.log ((K : ℝ) + T i)) ^ (α i - β i) := by
          apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (by positivity) _)
          intro i _
          exact pow_le_pow_left₀ (by positivity) (hbase i) _
      _ = Real.exp (∑ i, ((α i - β i : ℕ) : ℝ) * (w i + Real.log ((K : ℝ) + T i))) := by
          rw [Real.exp_sum]
          apply Finset.prod_congr rfl
          intro i _
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (H - ∑ i, (β i : ℝ) * w i + H * ∑ i, Real.log ((K : ℝ) + T i) / w i) := by
          apply Real.exp_le_exp.mpr
          have hterm : ∀ i, ((α i - β i : ℕ) : ℝ) * (w i + Real.log ((K : ℝ) + T i)) ≤
              w i * (α i : ℝ) - (β i : ℝ) * w i + H * (Real.log ((K : ℝ) + T i) / w i) := by
            intro i
            rw [Nat.cast_sub (hle i)]
            have hαi : (α i : ℝ) ≤ H / w i := by
              rw [le_div_iff₀ (hw i)]; linarith [hαw i]
            have h1 : ((α i : ℝ) - β i) * Real.log ((K : ℝ) + T i) ≤
                (α i : ℝ) * Real.log ((K : ℝ) + T i) := by
              nlinarith [hL0 i, (Nat.cast_nonneg (β i) : (0 : ℝ) ≤ β i)]
            have h2 : (α i : ℝ) * Real.log ((K : ℝ) + T i) ≤
                H / w i * Real.log ((K : ℝ) + T i) := mul_le_mul_of_nonneg_right hαi (hL0 i)
            have h3 : H / w i * Real.log ((K : ℝ) + T i) =
                H * (Real.log ((K : ℝ) + T i) / w i) := by ring
            nlinarith
          calc ∑ i, ((α i - β i : ℕ) : ℝ) * (w i + Real.log ((K : ℝ) + T i))
              ≤ ∑ i, (w i * (α i : ℝ) - (β i : ℝ) * w i +
                  H * (Real.log ((K : ℝ) + T i) / w i)) := Finset.sum_le_sum fun i _ => hterm i
            _ = ∑ i, w i * (α i : ℝ) - ∑ i, (β i : ℝ) * w i +
                  H * ∑ i, Real.log ((K : ℝ) + T i) / w i := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            _ ≤ _ := by linarith

  have hm : (∏ i, ((j:ℝ) * |(p i:ℝ)|) ^ (α i - β i)) ≤
      (∏ i, ((j:ℝ)*|(p i:ℝ)| + (q i:ℝ)*(T i:ℝ)) ^ (α i - β i)) := by
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _
  have hbin : (h.choose l : ℝ) ≤ (2:ℝ)^h := by exact_mod_cast Nat.choose_le_two_pow h l
  have hsize := mul_le_mul (mul_le_mul_of_nonneg_left hbin (show 0 ≤
    |(R.num:ℝ)|^(j*h)*(R.den:ℝ)^((K-1-j)*h) by positivity) |>.trans hF2)
    (mul_le_mul hF1 (hm.trans hF3) (Finset.prod_nonneg fun _ _ => by positivity)
      (by positivity)) (by positivity) (by positivity)
  simp only [rFactor, vectorCoordinate, centerFactor,norm_mul,norm_prod,norm_pow,
    Complex.norm_natCast,Complex.norm_intCast,Int.cast_natCast,Finset.prod_mul_distrib]
  rw [← mul_assoc]
  have hsum : (∑ i, w i * (a i:ℝ)) = ∑ i, (β i:ℝ)*w i :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  apply hsize.trans
  rw [hsum, ← Real.exp_add, ← Real.exp_add]
  apply le_of_eq
  congr 1
  unfold entryCost
  ring

end
end AHProof
