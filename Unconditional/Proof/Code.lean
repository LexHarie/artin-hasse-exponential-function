import Proof.Lattice

namespace AHProof
open Finset Filter
noncomputable section
variable {ι D G : Type}

/-- Base B with possibly signed digits. -/
def code (B : ℕ) {n : ℕ} (w : Fin n → ℤ) : ℤ :=
  ∑ i, (B:ℤ)^i.val * w i

lemma code_step {n B : ℕ} (w : Fin (n+1) → ℤ) :
    code B w = w 0 + B * code B (fun i : Fin n => w i.succ) := by
  unfold code
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ']
  simp only [mul_assoc]

lemma code_injective {B : ℕ} (hb : 1 < B) {n : ℕ}
    {x y : Fin n → ℤ} (hd : ∀ i, (x i - y i).natAbs < B)
    (h : code B x = code B y) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [code_step,code_step] at h
    have hdv : (B:ℤ) ∣ x 0 - y 0 := by
      refine ⟨code B (fun i : Fin n => y i.succ) - code B (fun i : Fin n => x i.succ),?_⟩
      rw [mul_sub]
      linarith
    have h0 := sub_eq_zero.mp
      (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv (by simpa using hd 0))
    rw [h0] at h
    have ht := ih (x:=fun i => x i.succ) (y:=fun i => y i.succ) (fun i => hd i.succ)
      (mul_left_cancel₀ (by exact_mod_cast (show B ≠ 0 by omega) : (B:ℤ) ≠ 0)
        (add_left_cancel h))
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

lemma code_bound {B : ℕ} {n : ℕ} {w : Fin n → ℤ}
    (hd : ∀ i, (w i).natAbs < B) : (code B w).natAbs < B^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have ht := ih (w:=fun i => w i.succ) (fun i => hd i.succ)
    rw [code_step,pow_succ']
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    nlinarith [hd 0]

def bitCode (B : ℕ) {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ∑ i, B^i.val * (if w i then 1 else 0)

lemma bitCode_lt {B n : ℕ} (hB : 1 < B) (w : Fin n → Bool) : bitCode B w < B^n := by
  have h : (bitCode B w:ℤ) = code B (fun i => if w i then 1 else 0) := by
    simp [code,bitCode]
  have hh := code_bound (B:=B) (w:=fun i => if w i then (1:ℤ) else 0)
    (by intro i; split <;> simp <;> omega)
  rwa [← h,Int.natAbs_natCast] at hh

def encode (B : ℕ) (a : D → ι → ℤ) {n : ℕ} (w : Fin n → D) (j : ι) : ℤ :=
  code B (fun i => a (w i) j)

lemma encoding_eq (B : ℕ) (a : D → ι → ℤ) (b : D → Bool)
    (v : ι → ℤ) {n : ℕ} (w : Fin n → D) (j : ι) :
    encode B a w j - bitCode B (b ∘ w) * v j =
      code B (fun i => projection a b v (w i) j) := by
  unfold encode code bitCode
  rw [Nat.cast_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : b (w i) <;> simp [Function.comp,projection,h,mul_sub]

variable [Fintype ι] [Fintype G] [Nonempty ι]

open scoped Classical in
/-- The geometric part of the algebraic-centre construction. Rows indexed by S
have distinct exponent vectors a. Each additive label f uses one binary digit
per position. Every projected set is small, with one common choice of S. -/
theorem lattice_centres (v : G → ι → ℤ) (hv : ∀ g, v g ≠ 0) :
    ∃ (d B : ℕ) (δ : ℝ), 0 < d ∧ 1 < B ∧ 1/2 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∃ (T : Type) (S : Finset T) (a : T → ι → ℤ) (f : T → ℕ),
        d^n ≤ 2*S.card ∧ S.card ≤ d^n ∧ Function.Injective a ∧
        (∀ z, f z < B^n ∧ ∀ j, (a z j).natAbs < B^n) ∧
        (S.image f).card ≤ 2^n ∧
        ∀ g, ((S.image (fun z j => a z j - (f z:ℤ) * v g j)).card:ℝ) *
          (2:ℝ)^(δ*n) ≤ (d:ℝ)^n := by
  classical
  obtain ⟨D,iD,nD,a,b,hi,δ,hδ,hs⟩ := lattice_digits v hv
  obtain ⟨M,hM⟩ := Finite.exists_le (fun z : D × ι => (a z.1 z.2).natAbs)
  let B := 2*M + 2
  have hB : 1 < B := by unfold B; omega
  refine ⟨Fintype.card D,B,δ,Fintype.card_pos,hB,hδ,?_⟩
  filter_upwards [hs] with n hn
  obtain ⟨S,hS,hproj⟩ := hn
  refine ⟨Fin n → D,S,encode B a,fun z => bitCode B (b ∘ z),hS,?_,?_,?_,?_,?_⟩
  · simpa [Fintype.card_fun] using card_le_univ S
  · intro x y h
    funext i
    apply hi
    funext j
    have hd : ∀ k, (a (x k) j - a (y k) j).natAbs < B := by
      intro k
      apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
      have hx : (a (x k) j).natAbs ≤ M := hM (x k,j)
      have hy : (a (y k) j).natAbs ≤ M := hM (y k,j)
      unfold B
      omega
    exact congrFun (code_injective hB (x:=fun k => a (x k) j)
      (y:=fun k => a (y k) j) hd (congrFun h j)) i
  · refine fun z => ⟨bitCode_lt hB _,fun j => code_bound (fun i => ?_)⟩
    exact (show (a (z i) j).natAbs ≤ M from hM (z i,j)).trans_lt (by unfold B; omega)
  · have h := card_image_le (s:=S.image (fun w => b ∘ w)) (f:=@bitCode B n)
    rw [image_image] at h
    exact h.trans ((card_le_univ _).trans (by simp))
  intro g
  let pr := fun w : Fin n → D => fun i => projection a b (v g) (w i)
  let lift := fun y : Fin n → ι → ℤ => fun j => code B (fun i => y i j)
  have he : (fun w : Fin n → D => fun j =>
      encode B a w j - (bitCode B (b ∘ w):ℤ) * v g j) = lift ∘ pr := by
    funext w j
    exact encoding_eq _ _ _ _ _ _
  rw [he,← image_image]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)).trans
    (hproj g)

end
end AHProof
