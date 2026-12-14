module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
open Cardinal AlgebraicIndependent

namespace ArtinHasse.Twists
variable {K : Type} [Field K] [CharZero K] {d : ℕ}

lemma alg_gen {s : Set K} {x : K} (hx : x ∈ s) :
    IsAlgebraic (Algebra.adjoin ℚ s) x :=
  isAlgebraic_algebraMap (A:=K) (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin ℚ s)

lemma alg_const (s : Set K) {x : K} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic (Algebra.adjoin ℚ s) x :=
  hx.extendScalars (algebraMap ℚ (Algebra.adjoin ℚ s)).injective

/-- Algebraic generators cost at most one unit of transcendence degree per
element of s, regardless of the size of the tuple in t. -/
theorem trdeg_cover (s t : Set K)
    (h : ∀ x ∈ t, IsAlgebraic (Algebra.adjoin ℚ s) x) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ t) ≤ #s := by
  let F := IntermediateField.adjoin ℚ t
  have hf (x : K) (hx : x ∈ F) : IsAlgebraic (Algebra.adjoin ℚ s) x := by
    induction hx using IntermediateField.adjoin_induction ℚ with
    | mem a ha => exact h a ha
    | algebraMap a => exact alg_const s (isAlgebraic_algebraMap a)
    | add _ _ _ _ ha hb => exact ha.add hb
    | inv _ _ ha => exact ha.inv
    | mul _ _ _ _ ha hb => exact ha.mul hb
  obtain ⟨I,hI⟩ := exists_isTranscendenceBasis ℚ F
  let g : I → K := F.val ∘ Subtype.val
  have hi : AlgebraicIndependent ℚ g := hI.1.map (f:=F.val) F.val.injective.injOn
  have hind : (matroid ℚ K).Indep (Set.range g) := hi.to_subtype_range
  have hsub : Set.range g ⊆ (matroid ℚ K).closure s := by
    rw [matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact hf _ i.val.property
  have hs := hind.cardinalMk_le_cRk_of_subset hsub
  rw [Cardinal.mk_range_eq g hi.injective, Matroid.cRk_closure, hI.cardinalMk_eq_trdeg] at hs
  exact hs.trans ((matroid ℚ K).cRk_le_cardinalMk _)

/-- Eliminate the one auxiliary parameter. A basis is chosen from the
actual output values, so duplicate entries cannot increase the count. -/
theorem eliminate (Y T : Set K) (ℓ : K) (n : ℕ)
    (ht : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T))
    (cover : ∀ s : Set K, ℓ ∈ s → (∀ y ∈ Y, IsAlgebraic (Algebra.adjoin ℚ s) y) →
      ∀ t ∈ T, IsAlgebraic (Algebra.adjoin ℚ s) t) :
    ∃ B : Set K, B ⊆ Y ∧ AlgebraicIndependent ℚ ((↑) : B → K) ∧
      (n : Cardinal) ≤ #B + 1 := by
  obtain ⟨B,hB⟩ := (matroid ℚ K).exists_isBasis Y
  obtain ⟨hi,hs,hb⟩ := matroid_isBasis_iff.mp hB
  refine ⟨B,hs,hi,ht.trans ((trdeg_cover (insert ℓ B) T ?_).trans Cardinal.mk_insert_le)⟩
  apply cover _ (Set.mem_insert _ _)
  intro y hy
  exact (hb y hy).tower_top_of_subalgebra_le (Algebra.adjoin_mono (Set.subset_insert _ _))

/-- Rational independence of the two blocks U_i ℓ, U_i c when ℓ is
outside the field spanned by the algebraic multipliers and c ≠ 0. -/
theorem two_blocks (F : IntermediateField ℚ K) (u : Fin d → K) (c ℓ : K)
    (hi : LinearIndependent ℚ u) (hu : ∀ i, u i ∈ F) (hc : c ∈ F)
    (hc0 : c ≠ 0) (hl : ℓ ∉ F) :
    LinearIndependent ℚ (Sum.elim (fun i => u i * ℓ) (fun i => u i * c)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let U := ∑ i : Fin d, g (.inl i) • u i
  let V := ∑ i : Fin d, g (.inr i) • u i
  have hU : U ∈ F := F.sum_mem (fun i _ => F.smul_mem (hu i))
  have hV : V ∈ F := F.sum_mem (fun i _ => F.smul_mem (hu i))
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr, ← smul_mul_assoc, ← Finset.sum_mul] at hg
  change U * ℓ + V * c = 0 at hg
  have h0 : U = 0 := by
    by_contra hn
    apply hl
    have he : ℓ = -(V*c) / U := (eq_div_iff hn).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hg)
    rw [he]
    exact F.div_mem (F.neg_mem (F.mul_mem hV hc)) hU
  rw [h0,zero_mul,zero_add] at hg
  have h1 := (mul_eq_zero.mp hg).resolve_right hc0
  rintro (i|i)
  · exact Fintype.linearIndependent_iff.mp hi (fun j => g (.inl j)) h0 i
  · exact Fintype.linearIndependent_iff.mp hi (fun j => g (.inr j)) h1 i


/-- The independent-tuple form of the Schanuel input, restricted to the
pair of blocks of length d. The radius and exponential are specialized
to the p-adic field in the application. -/
def SchanuelOn (K : Type) [Field K] [CharZero K]
    (d : ℕ) (disc : K → Prop) (ex : K → K) : Prop :=
  ∀ z : Fin d ⊕ Fin d → K, (∀ i, disc (z i)) → LinearIndependent ℚ z →
    ((2*d : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (ex ∘ z)))

/-- The conditional rank computation for the two blocks of twists.
The second equation is in product form so the denominator is explicit. -/
theorem twist_count (F : IntermediateField ℚ K) (u A B : Fin d → K) (c ℓ : K)
    (p : ℕ) (disc : K → Prop) (ex : K → K) (sch : SchanuelOn K d disc ex)
    (hi : LinearIndependent ℚ u) (hu : ∀ i, u i ∈ F) (hc : c ∈ F)
    (hc0 : c ≠ 0) (hl : ℓ ∉ F) (hau : ∀ i, IsAlgebraic ℚ (u i))
    (hac : IsAlgebraic ℚ c) (h1 : ∀ i, disc (u i * ℓ)) (h2 : ∀ i, disc (u i * c))
    (ha : ∀ i, ex (u i * ℓ) = (A i)^p)
    (hb : ∀ i, ex (u i * c) = B i / (A i)^p) :
    ∃ S : Set K, S ⊆ Set.range A ∪ Set.range B ∧
      AlgebraicIndependent ℚ ((↑) : S → K) ∧ 2*d ≤ S.ncard + 1 := by
  let z := Sum.elim (fun i => u i * ℓ) (fun i => u i * c)
  have hz : ∀ i, disc (z i) := by rintro (i|i); exact h1 i; exact h2 i
  have ht := sch z hz (two_blocks F u c ℓ hi hu hc hc0 hl)
  have cover : ∀ s : Set K, ℓ ∈ s →
      (∀ y ∈ Set.range A ∪ Set.range B, IsAlgebraic (Algebra.adjoin ℚ s) y) →
      ∀ t ∈ Set.range z ∪ Set.range (ex ∘ z), IsAlgebraic (Algebra.adjoin ℚ s) t := by
    intro s hs h
    have a (i : Fin d) := (h (A i) (.inl ⟨i,rfl⟩)).pow p
    have b (i : Fin d) := h (B i) (.inr ⟨i,rfl⟩)
    rintro t (⟨i,rfl⟩|⟨i,rfl⟩)
    · rcases i with i|i
      · exact (alg_const s (hau i)).mul (alg_gen hs)
      · exact (alg_const s (hau i)).mul (alg_const s hac)
    · rcases i with i|i
      · change IsAlgebraic _ (ex (u i * ℓ))
        rw [ha]; exact a i
      · change IsAlgebraic _ (ex (u i * c))
        rw [hb,div_eq_mul_inv]; exact (b i).mul (a i).inv
  obtain ⟨S,hs,hiS,hsize⟩ := eliminate _ _ ℓ _ ht cover
  have hf := ((Set.finite_range A).union (Set.finite_range B)).subset hs
  let _ := hf.fintype
  refine ⟨S,hs,hiS,?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [Cardinal.mk_fintype] at hsize
  exact_mod_cast hsize

end ArtinHasse.Twists
