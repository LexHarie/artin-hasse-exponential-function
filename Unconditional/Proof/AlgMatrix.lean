import Proof.JetMatrix
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

variable {m K : ℕ} {w0 v0 θ H : ℝ} {w : Fin m → ℝ}
  {E : Type} [Field E] [NumberField E]

def baseEntry (T : Fin m → ℕ) (p : Fin m → ℤ)
    (j s : ℕ) (β : Fin m → ℕ) (h : ℕ) (α : Fin m → ℕ) : ℚ :=
  ratEntry 1 (fun i => (j:ℚ) * ((p i:ℚ) / (1:ℕ))) (fun i => truncLog (T i)) s β h α

lemma baseEntry_cast (T : Fin m → ℕ) (p : Fin m → ℤ)
    (j s : ℕ) (β : Fin m → ℕ) (h : ℕ) (α : Fin m → ℕ) :
    (baseEntry T p j s β h α : ℂ) =
    entry (fun i => (p i:ℂ)) (fun i => truncatedLog (T i)) j s β h α := by
  simp only [baseEntry, Basics.ratEntry_cast, Basics.map_truncLog, entry]
  push_cast
  simp [monomialImage]

def algMat (T : Fin m → ℕ) (p : Fin m → ℤ) (k : Fin K → ℕ) (y : Fin K → E)
    (f : Row K v0 θ w H → Column w0 w H) :
    Matrix (Row K v0 θ w H) (Row K v0 θ w H) E :=
  fun ρ σ => y ρ.1 ^ ((f σ).1 0) *
    (baseEntry T p (k ρ.1) (ρ.2.1 0) (fun i => ρ.2.1 i.succ)
      ((f σ).1 0) (fun i => (f σ).1 i.succ) : E)

def scaleMat (T : Fin m → ℕ) (p : Fin m → ℤ) (k : Fin K → ℕ) (y : Fin K → E)
    (f : Row K v0 θ w H → Column w0 w H) :=
  (clearingDenominator w T H:E) • algMat T p k y f

theorem algMat_map (T : Fin m → ℕ) (p : Fin m → ℤ) (k : Fin K → ℕ) (y : Fin K → E)
    (f : Row K v0 θ w H → Column w0 w H) (τ : E →ₐ[ℚ] ℂ) :
    (algMat T p k y f).map τ =
      (Jets.centeredMatrix K w0 v0 θ w H k (fun i => τ (y i)) (fun i => (p i:ℂ)) T).submatrix id f := by
  ext ρ σ
  simp only [algMat, Matrix.map_apply, map_mul, map_pow, map_ratCast, baseEntry_cast,
    Matrix.submatrix_apply, id_eq, Jets.centeredMatrix, centeredEntry_eq_original_entry]

theorem scaleMat_ne (T : Fin m → ℕ) (p : Fin m → ℤ) (k : Fin K → ℕ) (y : Fin K → E)
    (f : Row K v0 θ w H → Column w0 w H)
    (h : (algMat T p k y f).det ≠ 0) : (scaleMat T p k y f).det ≠ 0 := by
  have hd : (clearingDenominator w T H:E) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero ⌊H/w i⌋₊ (Nat.lcmUpto_ne_zero (T i)))
  rw [scaleMat,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hd) h

theorem scaleMat_int (T : Fin m → ℕ) (p : Fin m → ℤ) (k : Fin K → ℕ) (y : Fin K → E)
    (f : Row K v0 θ w H → Column w0 w H)
    (hy : ∀ i, IsIntegral ℤ (y i)) (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (ρ σ : Row K v0 θ w H) : IsIntegral ℤ (scaleMat T p k y f ρ σ) := by
  let j := k ρ.1
  let r : Row (j+1) v0 θ w H := (⟨j,Nat.lt_succ_self _⟩,ρ.2)
  obtain ⟨n,hn⟩ := clearedMinor_entry_int (j+1) w0 v0 θ H w T 1 p (fun _ => 1)
    (fun _ => f σ) hw0 hw (fun _ => one_pos) r r
  have he : (clearingDenominator w T H:ℚ) * baseEntry T p (k ρ.1) (ρ.2.1 0)
      (fun i => ρ.2.1 i.succ) ((f σ).1 0) (fun i => (f σ).1 i.succ) = n := by
    simpa [clearedMinor,ratColumnScale,ratRowScale,ratMinor,r,j,baseEntry] using hn
  have hh := congrArg (Rat.cast : ℚ → E) he
  rw [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at hh
  simp only [scaleMat, Matrix.smul_apply, smul_eq_mul, algMat]
  rw [mul_left_comm,hh]
  exact ((hy _).pow _).mul (isIntegral_intCast n)

end
end AHProof
