import Proof.Colours

open Finset
namespace AHProof
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- Disjoint, oriented pairs in a finite box. The map u is only used on
the set E of valid starts. C is a proper colouring of the step graph. -/
theorem paired_digits [Nonempty I] (C : X → I) (E : Finset X)
    (u : X → X) (hu : Set.InjOn u ↑E) (hc : ∀ x ∈ E, C x ≠ C (u x))
    (hd : (2^Fintype.card I - 1) * Fintype.card X < 2^Fintype.card I * E.card)
    {Y : Type} (r : Colours I × X → Y)
    (hr : ∀ b : Colours I, ∀ x ∈ E, b.val (C x) = false →
       b.val (C (u x)) = true → r (b,x) = r (b,u x)) :
    ∃ P : Finset (Colours I × X),
      Fintype.card (Colours I × X) < 2*P.card ∧
      ∀ x ∈ P, ∃ y, y ≠ x ∧ r y = r x := by
  classical
  let A := univ.filter fun z : Colours I × X =>
    z.2 ∈ E ∧ z.1.val (C z.2) = false ∧ z.1.val (C (u z.2)) = true
  let U := fun z : Colours I × X => (z.1, u z.2)
  have ha : 4 * A.card = 2^Fintype.card I * E.card := by
    unfold A
    rw [card_filter, Fintype.sum_prod_type, sum_comm, mul_sum]
    calc
      _ = ∑ x ∈ E, 2^Fintype.card I := by
        conv_rhs => rw [show E = univ.filter (fun x => x ∈ E) by simp,sum_filter]
        apply sum_congr rfl
        intro x hx
        by_cases he : x ∈ E
        · simpa [he] using colour_count (C x) (C (u x)) (hc x he)
        · simp [he]
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have hi : Set.InjOn U ↑A := by
    intro x hx y hy he
    exact Prod.ext (show (U x).1 = (U y).1 from congrArg Prod.fst he)
      (hu (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 (congrArg Prod.snd he))
  have hdis : Disjoint A (A.image U) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have hh : z.1.val (C (u z.2)) = false := (mem_filter.mp hx).2.2.1
    exact Bool.false_ne_true (hh.symm.trans (mem_filter.mp hz).2.2.2)
  have pairs (z) (hz : z ∈ A) : U z ≠ z ∧ r z = r (U z) := by
    obtain ⟨he,h0,h1⟩ := (mem_filter.mp hz).2
    refine ⟨?_,hr z.1 z.2 he h0 h1⟩
    intro e
    exact hc z.2 he (congrArg C (congrArg Prod.snd e.symm))
  refine ⟨A ∪ A.image U,?_,?_⟩
  · rw [Fintype.card_prod,card_union_of_disjoint hdis,card_image_iff.mpr hi]
    have hn : Fintype.card (Colours I) = 2^Fintype.card I - 1 :=
      Nat.eq_sub_of_add_eq num_colours
    rw [hn]
    omega
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact ⟨U z, (pairs z h).1,(pairs z h).2.symm⟩
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  exact ⟨w, (pairs w hw).1.symm,(pairs w hw).2⟩

end
end AHProof
