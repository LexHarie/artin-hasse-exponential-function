import Proof.LocalExpansion
import Mathlib
open RidoutPadic RidoutPadic.Analytic
namespace AHProof
noncomputable section
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- The local expansion for an embedded centre with multiplier b. The rational
entry with multiplicative centre 1 contains exactly the logarithmic translation
and binomial factor. The actual centre is b * exp(Ξ)^j in the completion. -/
theorem embedded_sum {Ξ : ℚ_[ℓ]} (hΞ : ‖Ξ‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2)
    (b : PadicComplex ℓ) {m : ℕ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ) (j s : ℕ)
    (β : Fin m → ℕ) (h : ℕ) (α : Fin m → ℕ) (𝒜 : Finset (Fin m →₀ ℕ))
    (h𝒜 : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ 𝒜) :
    let ι := algebraMap ℚ_[ℓ] (PadicComplex ℓ)
    HasSum (fun d : ℕ => ∑ a ∈ 𝒜, b^h * ι (colCoef ℓ a d h α) *
        ι (lam Ξ p q T j s β a d))
      ((b * ι (ArtinHasse.pExp Ξ)^j)^h *
        (ratEntry 1 (fun i => (j:ℚ)*((p i:ℚ)/(q i:ℚ))) (fun i => truncLog (T i))
          s β h α : ℚ)) := by
  let ι := algebraMap ℚ_[ℓ] (PadicComplex ℓ)
  have hc : Continuous ι := by unfold ι; fun_prop
  have h0 := ((local_entry_sum hΞ p q T j s β h α 𝒜 h𝒜).map ι hc).mul_left (b^h)
  simpa only [Function.comp_apply,map_sum,map_mul,map_pow,map_ratCast,Finset.mul_sum,
    mul_pow,pow_mul,mul_assoc] using h0

/-- Uniform product bound for the two factors of every term. -/
theorem embedded_bound {Ξ : ℚ_[ℓ]} {v : ℕ} (hx : ‖Ξ‖ ≤ (ℓ:ℝ)^(-(v:ℤ)))
    (b : PadicComplex ℓ) (hb : ‖b‖ ≤ 1) {m : ℕ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ) {t v0 F : ℝ} {w : Fin m → ℝ}
    (ht : 0 ≤ t) (hv0 : 0 < v0) (hF : 0 < F) (hT : ∀ i, F * w i ≤ (T i : ℝ) * v0)
    (hq : ∀ i, ¬ ℓ ∣ q i)
    (hpq : ∀ i, ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(t * w i)))
    (j s : ℕ) (β : Fin m → ℕ) (a : Fin m →₀ ℕ) (d h : ℕ) (α : Fin m → ℕ) :
    let ι := algebraMap ℚ_[ℓ] (PadicComplex ℓ)
    ‖b^h * ι (colCoef ℓ a d h α) * ι (lam Ξ p q T j s β a d)‖ ≤
      Real.exp (-(t * ∑ i, w i * ((a i : ℝ) - β i)) -
        ((v:ℝ)-1/((ℓ:ℝ)-1)) * d * Real.log ℓ + s * logRadius ℓ v t v0 F) := by
  dsimp only
  rw [norm_mul,norm_mul,norm_pow,norm_algebraMap',norm_algebraMap']
  have h1 := local_lam_bound hx p q T ht hv0 hF hT hq hpq j s β a d
  have h2 := norm_colCoef_le (ℓ:=ℓ) a d h α
  have h3 := mul_le_mul (mul_le_mul (pow_le_one₀ (norm_nonneg _) hb (n:=h)) h2
    (norm_nonneg _) zero_le_one) h1 (norm_nonneg _) (by positivity)
  apply h3.trans
  rw [one_mul]
  split
  · rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    ring
  · rw [mul_zero]
    exact (Real.exp_pos _).le

end
end AHProof
