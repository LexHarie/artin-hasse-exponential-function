import Proof.Assemble
import Proof.Windows
import Proof.SelectGrid
open OAI.PiExponent InterpolationMatrix RidoutPadic RidoutPadic.Mprime
open IrrationalityReview.OAIFormalLogAdapter
open Filter Topology
namespace AHProof
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

open MuBLog.Arith RidoutPadic.Analytic
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E]

open ArtinHasse

theorem multiplicative_exclusion {r : ℕ} {Ξ : ℚ_[ℓ]} (hΞ : ‖Ξ‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2)
    (hne : Ξ ≠ 0) (φ : (Fin r → ℤ) →+ Additive Eˣ) (hφ : Function.Injective φ)
    (v : (E →ₐ[ℚ] PadicComplex ℓ) → Fin r → ℤ)
    (hv : ∀ τ : E →ₐ[ℚ] PadicComplex ℓ, τ (valL φ (v τ)) = evalP Ξ) :
    ∃ t : ℝ, 0 < t ∧ t < 2 ∧ ¬ TooGood Ξ t := by
  have hv0 : ∀ τ, v τ ≠ 0 := by
    intro τ h
    have hh := hv τ
    rw [h,valL_zero,map_one] at hh
    exact evalP_not_one hΞ hne hh.symm
  let τ₀ : E →ₐ[ℚ] PadicComplex ℓ := IsAlgClosed.lift
  haveI : Nonempty (Fin r) := by
    by_contra! h
    exact hv0 τ₀ (funext fun i => isEmptyElim i)
  letI : Fintype (E →ₐ[ℚ] PadicComplex ℓ) := Fintype.ofFinite _
  obtain ⟨d,B,δ,hd,hB,hδ,hlarge⟩ := lattice_centres v hv0
  have hδ' : 0 < δ := by linarith
  obtain ⟨t,ht',ht2⟩ := exists_between (show 1/δ < 2 by rw [div_lt_iff₀ hδ']; linarith)
  have ht := lt_trans (one_div_pos.mpr hδ') ht'
  refine ⟨t,ht,ht2,fun hbad => ?_⟩
  obtain ⟨g,hg,hs⟩ := heightBox φ
  have hw := windows ℓ d B δ t g hd hB ht hg ((div_lt_iff₀ hδ').mp ht')
  obtain ⟨n,⟨T,S,a,f,hk,_,ha,hb,hj,hp⟩,hw'⟩ := (hlarge.and hw).exists
  let C := ⌊(d:ℝ)^n / (2:ℝ)^(δ*n)⌋₊
  have hC : (C:ℝ)*(2:ℝ)^(δ*n) ≤ (d:ℝ)^n :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  obtain ⟨w⟩ := hw' S.card C hk hC
  obtain ⟨c,hc,hint⟩ := hs (B^n)
  have hh (x) : BoundedInt (c * valL φ (a x)) (g*(B:ℝ)^n) := by
    simpa only [Nat.cast_pow] using hint (a x) (hb x).2
  obtain ⟨centres⟩ := assemble hΞ hφ hv S a f ha (B^n) (2^n) C _ c hc hh
    (fun x => (hb x).1) hj (fun τ => Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (hp τ)))
  have hK : 0 < S.card := by have := pow_pos hd n; omega
  exact exclude w centres hK (by positivity) (by positivity) (by positivity) ht hΞ hbad

theorem conjugate_exclusion {z : ℚ_[ℓ]} (hz : ‖z‖ ≤ ‖(ℓ:ℚ_[ℓ])‖^2) (hne : z ≠ 0)
    (u : (E →ₐ[ℚ] PadicComplex ℓ) → Eˣ)
    (hu : ∀ τ : E →ₐ[ℚ] PadicComplex ℓ, τ (u τ) = evalP z) :
    ∃ (e : ℕ) (t : ℝ), 0 < e ∧ 0 < t ∧ t < 2 ∧ ¬ TooGood ((e:ℚ_[ℓ])*z) t := by
  obtain ⟨e,r,φ,v,he,hi,hv⟩ := directions (fun τ => Additive.ofMul (u τ))
  have hx := (nat_mul_small e z).trans hz
  have hn := mul_ne_zero (show (e:ℚ_[ℓ]) ≠ 0 by exact_mod_cast he.ne') hne
  have H (τ : E →ₐ[ℚ] PadicComplex ℓ) : τ (valL φ (v τ)) = evalP ((e:ℚ_[ℓ])*z) := by
    rw [evalP_pow hz,← hu τ,← map_pow,valL,hv]
    change τ (↑(u τ ^ e) : E) = _
    simp
  obtain ⟨t,ht,ht',h⟩ := multiplicative_exclusion hx hn φ hi v H
  exact ⟨e,t,he,ht,ht',h⟩

end
end AHProof
