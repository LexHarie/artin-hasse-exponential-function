import Proof.Free
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

variable {r : ℕ} (φ : (Fin r → ℤ) →+ Additive Eˣ)
def valL (x : Fin r → ℤ) : E := (φ x).toMul
lemma valL_add (x y) : valL φ (x+y) = valL φ x * valL φ y := by
  unfold valL
  rw [map_add]
  rfl
lemma valL_zero : valL φ 0 = 1 := by
  unfold valL
  rw [map_zero]
  rfl
lemma valL_mul (x) (n : ℕ) : valL φ (n • x) = valL φ x ^ n := by
  induction n with
  | zero => simp [valL_zero]
  | succ n ih => rw [succ_nsmul,valL_add,ih,pow_succ]
lemma valL_nz (x) : valL φ x ≠ 0 := Units.ne_zero _
lemma valL_inj (hi : Function.Injective φ) : Function.Injective (valL φ) :=
  fun _ _ h => hi (Additive.toMul.injective (Units.ext h))

lemma scaled_integral (x : E) :
    ∃ d : E, d ≠ 0 ∧ IsIntegral ℤ d ∧ IsIntegral ℤ (d*x) := by
  have ha := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨n,hn,h⟩ := ha.exists_integral_multiple
  exact ⟨(n:E),by exact_mod_cast hn,isIntegral_intCast _,by simpa [zsmul_eq_mul] using h⟩

def BoundedInt (x : E) (A : ℝ) : Prop :=
  IsIntegral ℤ x ∧ ∀ τ : E →ₐ[ℚ] ℂ, ‖τ x‖ ≤ Real.exp A

lemma BoundedInt.mul {x y : E} {A B : ℝ} (h : BoundedInt x A) (k : BoundedInt y B) :
    BoundedInt (x*y) (A+B) := by
  refine ⟨h.1.mul k.1,fun τ => ?_⟩
  rw [map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (h.2 _) (k.2 _) (norm_nonneg _) (Real.exp_pos _).le

lemma BoundedInt.pow {x : E} {A : ℝ} (h : BoundedInt x A) (n : ℕ) :
    BoundedInt (x^n) (A*n) := by
  refine ⟨h.1.pow _,fun τ => ?_⟩
  rw [map_pow,norm_pow,mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.2 _) n

lemma oneHeight (x : Fin r → ℤ) :
    ∃ (d : E) (A : ℝ), d ≠ 0 ∧ 0 ≤ A ∧ ∀ (M : ℕ) (a : ℤ), a.natAbs < M →
      BoundedInt (d^M * valL φ (a • x)) (A*M) := by
  obtain ⟨u,hu,iu,hx⟩ := scaled_integral (valL φ x)
  obtain ⟨v,hv,iv,hy⟩ := scaled_integral (valL φ (-x))
  let d := u*v
  obtain ⟨A,hA⟩ := Finite.exists_le (fun τ : E →ₐ[ℚ] ℂ => max ‖τ d‖
    (max ‖τ (d*valL φ x)‖ ‖τ (d*valL φ (-x))‖))
  let R := max A 0
  have hall (τ) := (hA τ).trans ((le_max_left A 0).trans
    (show R ≤ Real.exp R by linarith [Real.add_one_le_exp R]))
  have hd : BoundedInt d R := ⟨iu.mul iv,fun τ => (max_le_iff.mp (hall τ)).1⟩
  have hx' : BoundedInt (d*valL φ x) R := ⟨by
    unfold d; rw [mul_right_comm]; exact hx.mul iv,fun τ => (max_le_iff.mp (max_le_iff.mp (hall τ)).2).1⟩
  have hy' : BoundedInt (d*valL φ (-x)) R := ⟨by
    unfold d; rw [mul_assoc]; exact iu.mul hy,fun τ => (max_le_iff.mp (max_le_iff.mp (hall τ)).2).2⟩
  refine ⟨d,R,mul_ne_zero hu hv,le_max_right _ _,?_⟩
  have step (M n : ℕ) (hn : n < M) (y) (h : BoundedInt (d*valL φ y) R) :
      BoundedInt (d^M * valL φ (n • y)) (R*M) := by
    have k := (hd.pow (M-n)).mul (h.pow n)
    rw [mul_pow d (valL φ y),← mul_assoc,← pow_add,Nat.sub_add_cancel hn.le,← mul_add,
      ← Nat.cast_add,Nat.sub_add_cancel hn.le,← valL_mul] at k
    exact k
  intro M a ha
  cases a with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,natCast_zsmul]
    exact step M n ha x hx'
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul,← Nat.cast_one (R:=ℤ),← Nat.cast_add,natCast_zsmul,← smul_neg]
    exact step M (n+1) ha (-x) hy'

end
end AHProof
