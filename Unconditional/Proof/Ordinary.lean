import Proof.Bound

open OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix RidoutPadic RidoutPadic.Mprime MuBLog.Arith
namespace AHProof
noncomputable section

/-- Grouping by the horizontal degree h instead of the binomial index.
This permits repeated integer markers j at distinct complex centres y. -/
def grouped {m : ℕ} (T e β : Fin m → ℕ) (s L : ℕ) (y : ℂ)
    (a : Fin m →₀ ℕ) (h : ℕ) :=
  y^h * ∑ l ∈ Finset.range (L+1), clearedScalar T e β s a l * (h.choose l : ℂ)

theorem ordinary_expansion {m : ℕ} (T e β α : Fin m → ℕ) (j s h L : ℕ) (hh : h ≤ L)
    (y : ℂ) (z : Fin m → ℂ) (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    y^h * ((∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
      entry z (fun i => truncatedLog (T i)) j s β h α) =
    ∑ a ∈ S, ∑ r ∈ Finset.range (L+1), grouped T e β s L y a r *
      (if r = h then centerFactor (fun i => (j:ℂ)*z i) a α else 0) := by
  have hf := cleared_entry_expansion 1 (fun _ => 0) (fun _ => 1)
    (fun _ => by simp) (fun _ => by simp) z T e β α j s h L hh S hS
  simp only [Nat.cast_one,one_pow,Finset.prod_const_one,div_one,mul_one,one_mul] at hf
  rw [hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_ite,mul_zero, Finset.sum_ite_eq',Finset.mem_range,
    show h < L+1 by omega, ite_true, grouped, mul_assoc, Finset.sum_mul,vectorCoordinate]

theorem ordinary_bound {m : ℕ} (K : ℕ) (w0 H : ℝ) (w : Fin m → ℝ) (T β : Fin m → ℕ)
    (p : Fin m → ℤ) (c : Column w0 w H) (j s L : ℕ) (hj : j < K)
    (a : Fin m →₀ ℕ) (ha : a ∈ labels w H) (Hgt : Fin m → ℕ) (wstar : ℝ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (hp : ∀ i, |(p i : ℝ)| ≤ Hgt i) (hH1 : ∀ i, 1 ≤ Hgt i)
    (hlogw : ∀ i, Real.log (Hgt i) ≤ w i) (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ w i)
    (y : ℂ) :
    ‖grouped T (fun i => ⌊H/w i⌋₊) β s L y a (c.1 0) *
      centerFactor (fun i => (j:ℂ)*(p i:ℂ)) a (fun i => c.1 i.succ)‖ ≤
    ‖y‖^(c.1 0) * ((L+1:ℝ) * ((clearingDenominator w T H:ℝ) *
      Real.exp (H * realCost K w0 wstar 1 w T + H - ∑ i, w i * (a i:ℝ)))) := by
  rw [grouped,mul_assoc,norm_mul,norm_pow,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  let M := (clearingDenominator w T H:ℝ) *
      Real.exp (H * realCost K w0 wstar 1 w T + H - ∑ i, w i * (a i:ℝ))
  trans ∑ _l ∈ Finset.range (L+1), M
  · apply Finset.sum_le_sum
    intro l _
    have hv := vector_le K w0 H w T 1 p c j l hj a Hgt wstar 1 hw0 hw hp hH1
      hlogw hws0 hws (by norm_num) (by norm_num)
    simp only [rFactor, Rat.num_one, Rat.den_one, Int.cast_one, Nat.cast_one, one_pow,
       mul_one,one_mul] at hv
    have hu := scalar_le K T β w H wstar s l a ha (by omega) hw hws0 hws
    rw [mul_assoc,norm_mul]
    apply (mul_le_mul hu hv (norm_nonneg _) (by positivity)).trans
    unfold M realCost
    rw [mul_assoc,← Real.exp_add]
    exact le_of_eq (by congr 2;ring)
  · simp [M]

end
end AHProof
