-- The finite labels, sum_labels and cheap_card are adapted from
-- telaviv/log-base-b-irrationality-exponent, MuBLog/Arith/Main.lean
-- (Apache 2.0), in turn adapted from YinkaiYu. Modified for integer centres.
import Proof.Budget
import RidoutPadic.Basics.Bridge
import MuBLog.Arith.Rows
import MuBLog.Param.CheapTags
import OAI.NumberTheory.PiExponent.Approximation.MatrixCounting
import OAI.NumberTheory.PiExponent.Analysis.TranslationCountLimit

namespace AHProof
open OAI.PiExponent
open InterpolationMatrix RidoutPadic MuBLog.Arith
open Filter Topology
noncomputable section
abbrev Label {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H : ℝ) :=
  Fin K × ↥(labels w H) × Fin (⌊H / w0⌋₊ + 1)

theorem sum_labels {m K : ℕ} (w : Fin m → ℝ) (w0 H : ℝ) (j : Fin K)
    (f : (Fin m →₀ ℕ) → ℕ → ℂ) :
    (∑ t : Label K w w0 H, if t.1 = j then f t.2.1.1 t.2.2.val else 0) =
      ∑ a ∈ labels w H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [ite_true, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_attach (labels w H) (fun a => ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l)
  · intro i _ hij
    simp [hij]
  · simp


def cheap {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) : Finset (Label K w w0 H) :=
  Finset.univ.filter (fun t => t.2.1.1 ∈ labels w U)

/-- Every cheap tag injects into the product of the smaller simplex and the
two finite horizontal coordinates. -/
theorem cheap_card {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) :
    (cheap K w w0 H U).card ≤ K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex w U).card := by
  classical
  let f (t : ↥(cheap K w w0 H U)) : Fin K × ↥(labels w U) × Fin (⌊H / w0⌋₊ + 1) :=
    (t.1.1, ⟨t.1.2.1.1, (Finset.mem_filter.mp t.2).2⟩, t.1.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨⟨j,⟨a,ha⟩,l⟩,hx⟩ ⟨⟨j',⟨a',ha'⟩,l'⟩,hy⟩ hh
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl,rfl⟩
    rfl
  have h := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, labels_card, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h



def labelCount {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H : ℝ) : ℝ :=
  Fintype.card (Label K w w0 H)

lemma logLabels {m : ℕ} (K : ℕ) (hk : 0 < K) (q : Fin m → ℕ)
    (hq : ∀ i, 2 ≤ q i) (w0 : ℝ) (hw : 0 < w0) :
    Tendsto (fun H : ℝ => Real.log (labelCount K (MatrixArithmetic.logWeights q) w0 H) / H)
      atTop (𝓝 0) := by
  have h₁ := MatrixCounting.tendsto_lowIndexCount_normalized 1 q one_pos hq
  have h₂ : Tendsto (fun H : ℝ => ((⌊H / w0⌋₊ + 1 : ℕ) : ℝ) / H)
      atTop (𝓝 (1 / w0)) := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using
      tendsto_natFloor_mul_add_one_div (div_pos zero_lt_one hw)
  have hx := (h₁.mul h₂).const_mul (K:ℝ)
  have hp : 0 < ∏ i, MatrixArithmetic.logWeights q i :=
    Finset.prod_pos fun i _ => MatrixArithmetic.ceil_log_weight_pos (hq i)
  apply tendsto_log_div_of_normalized_pow (d := m+1) _ (show 0 < (K:ℝ) *
    (((1:ℚ):ℝ) ^ m / ((m.factorial:ℝ) * ∏ i, MatrixArithmetic.logWeights q i) * (1/w0)) by
      have := Nat.factorial_pos m
      positivity)
  apply hx.congr'
  filter_upwards with H
  simp only [labelCount,Label,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    labels_card,MatrixCounting.lowIndexCount,Rat.cast_one,one_mul,Nat.cast_mul,pow_succ]
  ring

def left {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ} (T : Fin m → ℕ)
    (ρ : Row K v0 θ w H) (t : Label K w w0 H) : ℂ :=
  if t.1 = ρ.1 then clearedScalar T (fun i => ⌊H / w i⌋₊)
    (fun i => ρ.2.1 i.succ) (ρ.2.1 0) t.2.1.1 t.2.2.val else 0

def right {m K : ℕ} {w0 H : ℝ} {w : Fin m → ℝ} (R : ℚ) (p : Fin m → ℤ)
    (t : Label K w w0 H) (c : Column w0 w H) : ℂ :=
  rFactor R.num R.den K t.1.val (c.1 0) *
    vectorCoordinate (fun i => (p i:ℂ)) t.1.val t.2.1.1 t.2.2.val (c.1 0)
      (fun i => c.1 i.succ)

theorem expand {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ} (T : Fin m → ℕ)
    (R : ℚ) (p : Fin m → ℤ) (sel : Row K v0 θ w H → Column w0 w H)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (ρ σ : Row K v0 θ w H) :
    (clearedMinor K w0 v0 θ H w T R p (fun _ => 1) sel ρ σ : ℂ) =
      ∑ t : Label K w w0 H, left T ρ t * right R p t (sel σ) := by
  classical
  let B := (R.den:ℤ)
  have hb : B ≠ 0 := by unfold B; exact_mod_cast R.den_ne_zero
  let j := ρ.1.val
  let h := (sel σ).1 0
  let s := ρ.2.1 0
  let α (i : Fin m) := (sel σ).1 i.succ
  let β (i : Fin m) := ρ.2.1 i.succ
  let z (i : Fin m) := (p i:ℂ)
  let G (i : Fin m) := truncatedLog (T i)
  let D : ℂ := ∏ i, (Nat.lcmUpto (T i) : ℂ) ^ ⌊H / w i⌋₊
  have he : (clearedMinor K w0 v0 θ H w T R p (fun _ => 1) sel ρ σ : ℂ) =
      D * ((B:ℂ) ^ ((K-1)*h) *
        IrrationalityReview.OAIFormalLogAdapter.centeredEntry
        (((R.num : ℂ) / (B:ℂ)) ^ j) z G j s β h α) := by
    simp only [clearedMinor, ratColumnScale, ratRowScale, Nat.cast_one, one_pow,
      Finset.prod_const_one, mul_one, div_one, ratMinor, Rat.cast_mul,
      RidoutPadic.Basics.ratEntry_cast,
      IrrationalityReview.OAIFormalLogAdapter.centeredEntry,
      IrrationalityReview.OAIFormalLogAdapter.centeredMonomialImage,
      RidoutPadic.Basics.map_truncLog, clearingDenominator, D, B, h, s, j, z, G, α, β]
    push_cast
    rw [Rat.cast_def]
    ring
  rw [he, IrrationalityReview.OAIFormalLogAdapter.rational_base_column_scale
      R.num B K j s hb ρ.1.isLt]
  have hf := cleared_entry_expansion 1 (fun _ => 0) (fun _ => 1)
    (fun _ => by simp) (fun _ => by simp) z T (fun i => ⌊H/w i⌋₊) β α j s h
    ⌊H/w0⌋₊ (column_horizontal_degree hw0 hw (sel σ))
    (labels w H) (labels_column hw0 hw (sel σ))
  simp only [Nat.cast_one,one_pow,Finset.prod_const_one,div_one,mul_one,one_mul] at hf
  rw [show D * ((R.num:ℂ) ^ (j * h) * (B:ℂ) ^ ((K - 1 - j) * h) *
       entry z G j s β h α) = rFactor R.num B K j h * (D * entry z G j s β h α) by
        unfold rFactor; ring]
  change D * entry z G j s β h α = _ at hf
  rw [hf, Finset.mul_sum]
  let f := fun a l => clearedScalar T (fun i => ⌊H/w i⌋₊) β s a l *
    (rFactor R.num B K j h * vectorCoordinate z j a l h α)
  trans ∑ a ∈ labels w H, ∑ l ∈ Finset.range (⌊H/w0⌋₊+1), f a l
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold f
    ring
  rw [← sum_labels w w0 H ρ.1 f]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.1 = ρ.1
  · simp [left,right,ht,f,B,z,j,s,β,h,α]
  · simp [left,ht]

end
end AHProof
