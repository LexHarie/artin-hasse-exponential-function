module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! The arithmetic part of the two-error matrix estimate. -/
noncomputable section
namespace ArtinHasse.Rank
open Matrix Module
variable {K : Type} [Field K] {m n s : ℕ}

lemma chooseRows (A : Matrix (Fin m) (Fin n) K) (hs : A.rank = s) :
    ∃ f : Fin s → Fin m, Function.Injective f ∧ LinearIndependent K (A.row ∘ f) := by
  classical
  obtain ⟨κ,f,hf,hsp,hi⟩ := exists_linearIndependent' K A.row
  let := Fintype.ofInjective f hf
  let B := A.submatrix f id
  have hc : Fintype.card κ = s := by
    have hi' : LinearIndependent K B.row := hi
    rw [← hi'.rank_matrix, ← hs, rank_eq_finrank_span_row, rank_eq_finrank_span_row A]
    exact congrArg (fun V : Submodule K (Fin n → K) => finrank K V) hsp
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨f ∘ e, hf.comp e.injective, hi.comp e e.injective⟩

theorem rank_minor (A : Matrix (Fin m) (Fin n) K) (hs : A.rank = s) :
    ∃ (f : Fin s → Fin m) (g : Fin s → Fin n), Function.Injective f ∧
      Function.Injective g ∧ (A.submatrix f g).det ≠ 0 := by
  obtain ⟨f,hf,hi⟩ := chooseRows A hs
  let B := A.submatrix f id
  have hr : B.transpose.rank = s := by
    have h : LinearIndependent K B.row := hi
    rw [rank_transpose, h.rank_matrix, Fintype.card_fin]
  obtain ⟨g,hg,hc⟩ := chooseRows _ hr
  refine ⟨f,g,hf,hg,?_⟩
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit]
  exact hc

lemma restrict_rows {ι : Type} [Fintype ι] (A : Matrix (Fin m) (Fin n) K)
    (f : ι → Fin m) : (A.submatrix f id).rank ≤ A.rank := by
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row A]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨f i,rfl⟩

lemma restrict_rank (A : Matrix (Fin m) (Fin n) K) (f : Fin s → Fin m) (g : Fin s → Fin n) :
    (A.submatrix f g).rank ≤ A.rank := by
  have hc := restrict_rows (A.submatrix f id).transpose g
  rw [rank_transpose (A.submatrix f id)] at hc
  rw [← rank_transpose]
  exact hc.trans (restrict_rows A f)

def rat {ι κ : Type} (A : Matrix ι κ ℤ) : Matrix ι κ ℚ := A.map (Int.castRingHom ℚ)

/-- If a subset of rows of a nonsingular integer matrix agrees with A,
its cardinality cannot exceed the rational rank of A. -/
lemma retained (A B : Matrix (Fin s) (Fin s) ℤ) (hb : B.det ≠ 0)
    (S : Finset (Fin s)) (h : ∀ i ∈ S, B i = A i) : S.card ≤ (rat A).rank := by
  have hd : (rat B).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix B).det ≠ 0
    rw [← RingHom.map_det]
    change (B.det : ℚ) ≠ 0
    exact_mod_cast hb
  have hi := (linearIndependent_rows_of_det_ne_zero hd).comp
    ((↑) : S → Fin s) Subtype.val_injective
  have he : (rat B).row ∘ ((↑) : S → Fin s) = (rat A).row ∘ ((↑) : S → Fin s) := by
    funext i j
    exact congrArg (fun t : Fin s → ℤ => (t j : ℚ)) (h i i.property)
  rw [he] at hi
  have hi' : LinearIndependent ℚ ((rat A).submatrix ((↑) : S → Fin s) id).row := hi
  have hh := restrict_rows (rat A) ((↑) : S → Fin s)
  rwa [hi'.rank_matrix, Fintype.card_coe] at hh

/-- Row multilinearity extracts a full factor of L for every row which
cannot be taken from the low-rank part. -/
theorem det_dvd (A C : Matrix (Fin s) (Fin s) ℤ) (L : ℤ) :
    L^(s - (rat A).rank) ∣ (A + L • C).det := by
  let D : MultilinearMap (RingHom.id ℤ) (fun _ : Fin s => Fin s → ℤ) ℤ :=
    detRowAlternating.toMultilinearMap
  change _ ∣ D (A.row + L • C.row)
  rw [D.map_add_univ]
  apply Finset.dvd_sum
  intro S _
  let B : Matrix (Fin s) (Fin s) ℤ := Matrix.of (S.piecewise A.row C.row)
  let v (i : Fin s) := if i ∈ Sᶜ then L else (1 : ℤ)
  have he : S.piecewise A.row (L • C.row) = fun i => v i • B.row i := by
    funext i j
    by_cases h : i ∈ S <;> simp [B, Matrix.row, v, Finset.piecewise, h]
    rfl
  rw [he, D.map_smul_univ, smul_eq_mul]
  have hv : (∏ i, v i) = L^(s-S.card) := by
    unfold v
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.card_compl, Fintype.card_fin]
  simp only [RingHom.id_apply, hv]
  change _ ∣ _ * B.det
  by_cases hb : B.det = 0
  · rw [hb, mul_zero]; exact dvd_zero _
  have hk := retained A B hb S (fun i hi => S.piecewise_eq_of_mem _ _ hi)
  exact dvd_mul_of_dvd_left (pow_dvd_pow L (by omega)) _

end ArtinHasse.Rank
