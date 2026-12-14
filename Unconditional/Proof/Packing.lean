import Proof.Pairs

open Finset Filter
namespace AHProof
noncomputable section

variable {G I X Y : Type} [Fintype G] [Fintype I] [Fintype X] [DecidableEq I]
  [DecidableEq X] [DecidableEq Y] [Nonempty I] [Nonempty X]

/-- One set of words works for all directions. The maps r g need only agree
on each oriented pair for their own direction. The boundary hypothesis hd
concerns only the box and the step, before choosing any binary label. -/
theorem packing (C : X → I) (E : G → Finset X) (u : G → X → X)
    (hu : ∀ g, Set.InjOn (u g) ↑(E g))
    (hc : ∀ g, ∀ x ∈ E g, C x ≠ C (u g x))
    (hd : ∀ g, (2^Fintype.card I - 1) * Fintype.card X < 2^Fintype.card I * (E g).card)
    (r : G → Colours I × X → Y)
    (hr : ∀ g, ∀ b : Colours I, ∀ x ∈ E g, b.val (C x) = false →
       b.val (C (u g x)) = true → r g (b,x) = r g (b,u g x)) :
    ∃ δ : ℝ, 1/2 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n → Colours I × X),
      (Fintype.card (Colours I × X))^n ≤ 2*S.card ∧
      ∀ g, ((S.image (fun w i => r g (w i))).card:ℝ) * (2:ℝ)^(δ*n) ≤
        (Fintype.card (Colours I × X):ℝ)^n := by
  classical
  let _ : Nonempty (Colours I) :=
    ⟨⟨fun _ => true, fun he => Bool.false_ne_true (congrFun he (Classical.arbitrary I)).symm⟩⟩
  choose P hP hpair using fun g =>
    paired_digits C (E g) (u g) (hu g) (hc g) (hd g) (r g) (hr g)
  let d : ℝ := Fintype.card (Colours I × X)
  have hd0 : 0 < d := by unfold d; positivity
  let δ := (1 + 1 / (2*d)) / 2
  have hδ : 1 / 2 < δ := by
    unfold δ
    linarith [show 0 < 1 / (2*d) by positivity]
  refine ⟨δ,hδ,simultaneous_packing P r hpair δ ?_⟩
  intro g
  have hl : d + 1 ≤ 2*((P g).card:ℝ) := by
    unfold d
    exact_mod_cast hP g
  change δ * d < _
  unfold δ
  field_simp
  linarith

/-- Saving at the prime strictly dominates the binary cost, for a
suitable exponent strictly below two. -/
theorem exponent_gap {δ : ℝ} (hδ : 1/2 < δ) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 2 ∧ 1 < ν*δ := by
  have hd : 0 < δ := by linarith
  obtain ⟨ν,h1,h2⟩ := exists_between (show 1/δ < 2 from (div_lt_iff₀ hd).mpr (by linarith))
  exact ⟨ν,lt_trans (by positivity) h1,h2,(div_lt_iff₀ hd).mp h1⟩

end
end AHProof
