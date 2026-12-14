import Proof.Packing

open Finset Filter Topology
namespace AHProof
noncomputable section

lemma interior_size (m k C : ℕ) (hc : 0 < C) :
    ∃ n : ℕ, 0 < n ∧ (C-1)*(n+2*m)^k < C*n^k := by
  have h : Tendsto (fun n : ℕ => (1 + 2*(m:ℝ)/n)^k) atTop (𝓝 1) := by
    have hh := ((tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=2*(m:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))))
    simpa using hh.pow k
  have ht := h.const_mul ((C:ℝ)-1)
  obtain ⟨n,hn,hN⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (show ((C:ℝ)-1)*1 < C by linarith)))).exists
  refine ⟨n,hn,?_⟩
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  change ((C:ℝ)-1)*(1+2*m/(n:ℝ))^k < C at hN
  rw [show 1+2*m/(n:ℝ) = (n+2*m)/(n:ℝ) by rw [add_div,div_self hnr.ne'], div_pow,← mul_div_assoc,
    div_lt_iff₀ (by positivity)] at hN
  rw [show (C:ℝ)-1 = ((C-1:ℕ):ℝ) by rw [Nat.cast_sub hc,Nat.cast_one]] at hN
  exact_mod_cast hN

variable {ι G : Type} [Fintype ι] [Fintype G] [Nonempty ι]

def projection {D : Type} (a : D → ι → ℤ) (b : D → Bool)
    (v : ι → ℤ) (z : D) := a z - if b z then v else 0

/-- Existence of a single labelled digit alphabet in the lattice, for
arbitrary finitely many nonzero directions, with no independence condition. -/
theorem lattice_digits (v : G → ι → ℤ) (hv : ∀ g, v g ≠ 0) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (a : D → ι → ℤ) (b : D → Bool),
      Function.Injective a ∧ ∃ δ : ℝ, 1/2 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n → D),
      (Fintype.card D)^n ≤ 2*S.card ∧
      ∀ g, ((S.image (fun w i => projection a b (v g) (w i))).card:ℝ) * (2:ℝ)^(δ*n) ≤
        (Fintype.card D:ℝ)^n := by
  classical
  obtain ⟨m,hm⟩ := Finite.exists_le (fun z : G × ι => (v z.1 z.2).natAbs)
  let I := ι → Fin (m+1)
  obtain ⟨n,hn,hsize⟩ := interior_size m (Fintype.card ι) (2^Fintype.card I) (by positivity)
  let L := n + 2*m
  have hL : 0 < L := by unfold L; omega
  let X := ι → Fin L
  let _ : Nonempty X := ⟨fun _ => ⟨0,hL⟩⟩
  let C (x : X) : I := fun i => ⟨(x i).val % (m+1), Nat.mod_lt _ (by omega)⟩
  let f (x : ι → Fin n) : X := fun i => ⟨(x i).val+m,by unfold L; omega⟩
  have hf : Function.Injective f := by
    intro x y h
    funext i
    have he : (x i).val + m = (y i).val + m := congrArg Fin.val (congrFun h i)
    exact Fin.ext (by omega)
  let E := univ.image f
  let u (g : G) (x : X) : X := fun i =>
    ⟨((x i).val + v g i : ℤ).toNat % L, Nat.mod_lt _ hL⟩
  have step (g) (x) (hx : x ∈ E) (i : ι) :
      ((u g x i).val:ℤ) = (x i).val + v g i := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    have hh : (v g i).natAbs ≤ m := hm (g,i)
    change (((((w i).val + m:ℕ):ℤ) + v g i).toNat % L:ℕ) = (((w i).val+m:ℕ):ℤ) + v g i
    rw [Nat.mod_eq_of_lt (by unfold L; omega)]
    omega
  have hu (g) : Set.InjOn (u g) ↑E := by
    intro x hx y hy he
    funext i
    have h := step g x hx i
    rw [he,step g y hy] at h
    exact Fin.ext (by omega)
  have hC (g) (x) (hx : x ∈ E) : C x ≠ C (u g x) := by
    intro he
    apply hv g
    funext i
    have hr : (x i).val ≡ (u g x i).val [MOD m+1] :=
      congrArg Fin.val (congrFun he i)
    have hd := hr.dvd
    rw [step g x hx,add_sub_cancel_left] at hd
    have hh : (v g i).natAbs ≤ m := hm (g,i)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  have he : (2^Fintype.card I - 1)*Fintype.card X < 2^Fintype.card I * E.card := by
    unfold X E
    simp only [card_image_of_injective _ hf, card_univ, Fintype.card_fun, Fintype.card_fin] at *
    exact hsize
  let D := Colours I × X
  let rank := Fintype.equivFin (Colours I)
  let a (z : D) (i : ι) : ℤ := ((rank z.1).val * L + (z.2 i).val : ℕ)
  let b (z : D) := z.1.val (C z.2)
  have hi : Function.Injective a := by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    have hh (i : ι) : (rank s).val * L + (x i).val = (rank t).val * L + (y i).val :=
      Nat.cast_injective (R:=ℤ) (congrFun h i)
    have hxy : x = y := by
      funext i
      have hmod := congrArg (fun z => z % L) (hh i)
      apply Fin.ext
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (x i).isLt, Nat.mod_eq_of_lt (y i).isLt]
        using hmod
    subst y
    have hst := Nat.add_right_cancel (hh (Classical.arbitrary ι))
    exact Prod.ext (rank.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right hL hst))) rfl
  let _ : Nonempty (Colours I) :=
    ⟨⟨fun _ => true, fun he => Bool.false_ne_true (congrFun he (Classical.arbitrary I)).symm⟩⟩
  refine ⟨D,inferInstance,inferInstance,a,b,hi,packing C (fun _ => E) u hu hC (fun _ => he)
    (fun g => projection a b (v g)) ?_⟩
  intro g c x hx h0 h1
  unfold projection b
  simp only [h0,h1, Bool.false_eq_true,ite_false,ite_true,sub_zero]
  funext i
  simp only [Pi.sub_apply,a,Nat.cast_add,step g x hx]
  ring

end
end AHProof
