import Proof.Fibres

/-! A finite colouring argument. We use every nonzero binary colouring of
the residue set. Removing the zero map gives a strict gain above 1/2. -/
open Finset
namespace AHProof
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

abbrev Colours (I : Type) := {b : I → Bool // b ≠ fun _ => false}

lemma colour_count (i j : I) (h : i ≠ j) :
    4 * (∑ b : Colours I, if b.val i = false ∧ b.val j = true then 1 else 0 : ℕ) =
    2^Fintype.card I := by
  let f (b : I → Bool) : ℕ := if b i = false ∧ b j = true then 1 else 0
  have hn : (∑ b : Colours I, f b.val) = ∑ b, f b := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun b : I → Bool => b ≠ fun _ => false) f]
    have hz : ∑ b : {b : I → Bool // ¬ b ≠ fun _ => false}, f b.val = 0 := by
      apply sum_eq_zero
      intro b _
      simp [f,not_not.mp b.property]
    rw [hz,add_zero]
  change 4 * (∑ b : Colours I, f b.val) = _
  rw [hn]
  let J := {x : I // x ≠ i}
  let j' : J := ⟨j,h.symm⟩
  let e := Equiv.piSplitAt i (fun _ => Bool)
  let d := Equiv.piSplitAt j' (fun _ => Bool)
  have ht : Fintype.card (I → Bool) = 4 * Fintype.card ({x : J // x ≠ j'} → Bool) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_congr d, Fintype.card_prod,
      Fintype.card_bool]
    ring
  have hg (b : I → Bool) : f b =
      if (e b).1 = false ∧ (d (e b).2).1 = true then 1 else 0 := by rfl
  simp_rw [hg]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,Fintype.sum_bool, Bool.true_eq_false, false_and, ite_false, sum_const_zero,
    zero_add, true_and]
  rw [← Equiv.sum_comp d.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, mul_zero,
    add_zero, sum_const, card_univ, smul_eq_mul, mul_one]
  simpa only [Fintype.card_fun,Fintype.card_bool] using ht.symm

lemma num_colours [Nonempty I] :
    Fintype.card (Colours I) + 1 = 2^Fintype.card I := by
  have h := Fintype.card_subtype_compl (α:=I → Bool) (fun b => b = fun _ => false)
  have h' : Fintype.card {b : I → Bool // b = fun _ => false} = 1 := by
    exact Fintype.card_eq_one_iff.mpr ⟨⟨_,rfl⟩,fun b => Subtype.ext b.property⟩
  rw [h', Fintype.card_fun, Fintype.card_bool] at h
  exact h ▸ Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
end
end AHProof
