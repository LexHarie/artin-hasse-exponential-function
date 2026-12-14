-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Tactic.Abel
import OAI.Cluster.B015
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import OAI.Cluster.B011

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ProjectiveMonomialCech
section
namespace OAI

namespace PiExponent.ProjectiveMonomialCech

noncomputable section

open scoped BigOperators

variable {ι K : Type*} [Fintype ι] [AddCommGroup K]

def Monomial (ι : Type*) [Fintype ι] (d : ℤ) :=
  {a : ι → ℤ // ∑ i, a i = d}

abbrev Laurent (ι K : Type*) [Fintype ι] [Zero K] (d : ℤ) :=
  Monomial ι d →₀ K

def RegularOn {d : ℤ} (s : Set ι) (f : Laurent ι K d) : Prop :=
  ∀ a, f a ≠ 0 → ∀ k, a.val k < 0 → k ∈ s

def overlapSupport {d : ℤ} (c : ι → ι → Laurent ι K d) (i : ι) :
    Finset (Monomial ι d) := by
  classical
  exact Finset.univ.biUnion fun j => (c j i).support

def primitive {d : ℤ} (pivot : Monomial ι d → ι)
    (c : ι → ι → Laurent ι K d) (i : ι) : Laurent ι K d := by
  classical
  exact Finsupp.onFinset (overlapSupport c i)
    (fun a => c (pivot a) i a)
    (fun a ha => Finset.mem_biUnion.mpr
      ⟨pivot a, Finset.mem_univ _, Finsupp.mem_support_iff.mpr ha⟩)

@[simp] theorem primitive_apply {d : ℤ} (pivot : Monomial ι d → ι)
    (c : ι → ι → Laurent ι K d) (i : ι) (a : Monomial ι d) :
    primitive pivot c i a = c (pivot a) i a := rfl

theorem primitive_support_subset {d : ℤ} (pivot : Monomial ι d → ι)
    (c : ι → ι → Laurent ι K d) (i : ι) :
    (primitive pivot c i).support ⊆ overlapSupport c i := by
  classical
  exact Finsupp.support_onFinset_subset

theorem primitive_regular {d : ℤ} (pivot : Monomial ι d → ι)
    (hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a))
    (c : ι → ι → Laurent ι K d)
    (hregular : ∀ i j, RegularOn {i, j} (c i j)) (i : ι) :
    RegularOn {i} (primitive pivot c i) := by
  intro a ha k hk
  have hmem := hregular (pivot a) i a ha k hk
  rcases hmem with h | h
  · subst k
    exact False.elim ((not_lt_of_ge (hpivot a)) hk)
  · exact h

theorem primitive_coboundary {d : ℤ} (pivot : Monomial ι d → ι)
    (c : ι → ι → Laurent ι K d)
    (hcocycle : ∀ i j k, c i j + c j k = c i k) (i j : ι) :
    c i j = primitive pivot c j - primitive pivot c i := by
  ext a
  have h := congrArg (fun f : Laurent ι K d => f a) (hcocycle (pivot a) i j)
  simp only [Finsupp.add_apply] at h
  simp only [Finsupp.sub_apply, primitive_apply]
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h)

theorem exists_primitive_of_pivot {d : ℤ} (pivot : Monomial ι d → ι)
    (hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a))
    (c : ι → ι → Laurent ι K d)
    (hregular : ∀ i j, RegularOn {i, j} (c i j))
    (hcocycle : ∀ i j k, c i j + c j k = c i k) :
    ∃ b : ι → Laurent ι K d,
      (∀ i, RegularOn {i} (b i)) ∧ (∀ i j, c i j = b j - b i) := by
  exact ⟨primitive pivot c, primitive_regular pivot hpivot c hregular,
    primitive_coboundary pivot c hcocycle⟩

theorem exists_nonnegative_coordinate [Nonempty ι] {d : ℤ}
    (hd : 0 ≤ d) (a : Monomial ι d) : ∃ i, 0 ≤ a.val i := by
  by_contra h
  have hneg : ∀ i, a.val i < 0 := fun i => lt_of_not_ge (fun hi => h ⟨i, hi⟩)
  have htotal : (∑ i, a.val i) < 0 :=
    Finset.sum_neg (fun i _ => hneg i) Finset.univ_nonempty
  rw [a.property] at htotal
  exact (not_lt_of_ge hd) htotal

theorem nonnegative_twist_cech_exact {d : ℤ} (hd : 0 ≤ d)
    (c : ι → ι → Laurent ι K d)
    (hregular : ∀ i j, RegularOn {i, j} (c i j))
    (hcocycle : ∀ i j k, c i j + c j k = c i k) :
    ∃ b : ι → Laurent ι K d,
      (∀ i, RegularOn {i} (b i)) ∧ (∀ i j, c i j = b j - b i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr h =>
      let pivot : Monomial ι d → ι :=
        fun a => Classical.choose (exists_nonnegative_coordinate hd a)
      have hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a) :=
        fun a => Classical.choose_spec (exists_nonnegative_coordinate hd a)
      exact exists_primitive_of_pivot pivot hpivot c hregular hcocycle

end
end PiExponent.ProjectiveMonomialCech

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.ProjectiveMonomialCechHigher
section
namespace OAI

namespace PiExponent.ProjectiveMonomialCechHigher

noncomputable section
open scoped BigOperators
open ProjectiveMonomialCech

variable {ι A K : Type*} [AddCommGroup A]

abbrev Cochain (ι A : Type*) (q : ℕ) := (Fin (q + 1) → ι) → A

def differential {q : ℕ} (c : Cochain ι A q) : Cochain ι A (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • c (t ∘ k.succAbove)

theorem differential_cons {q : ℕ} (c : Cochain ι A (q + 1))
    (p : ι) (t : Fin (q + 2) → ι) :
    differential c (Fin.cons p t) =
      c t - differential (fun s : Fin (q + 1) → ι => c (Fin.cons p s)) t := by
  rw [differential, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ,
    Fin.succAbove_zero, Fin.cons_comp_succ, Fin.cons_comp_succ_succAbove]
  change c t + (∑ k : Fin (q + 2), (-1 : ℤ) ^ (k.val + 1) •
    c (Fin.cons p (t ∘ k.succAbove))) =
    c t - differential (fun s : Fin (q + 1) → ι => c (Fin.cons p s)) t
  rw [differential, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ, mul_neg_one, neg_zsmul]

theorem differential_sub {q : ℕ} (c e : Cochain ι A q) :
    differential (c - e) = differential c - differential e := by
  funext t
  simp only [differential, Pi.sub_apply, zsmul_sub, Finset.sum_sub_distrib]

@[simp] theorem differential_zero {q : ℕ} :
    differential (0 : Cochain ι A q) = 0 := by
  funext t
  simp only [differential, Pi.zero_apply, zsmul_zero, Finset.sum_const_zero]

theorem differential_squared {q : ℕ} (c : Cochain ι A q) :
    differential (differential c) = 0 := by
  induction q with
  | zero =>
      funext t
      simp only [differential, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul,
        Fin.val_succ, Fin.sum_univ_zero, add_zero]
      have hsingleton (f : Fin 1 → ι) : f = fun _ => f 0 := by
        funext i
        exact congrArg f (Subsingleton.elim i 0)
      simp only [hsingleton, Function.comp_apply]
      simp [Fin.succAbove]
      abel
  | succ q ih =>
      funext t
      let p := t 0
      let u := Fin.tail t
      have ht : t = Fin.cons p u := (Fin.cons_self_tail t).symm
      rw [ht, differential_cons]
      have hfun : (fun s : Fin (q + 1 + 1) → ι => differential c (Fin.cons p s)) =
          c - differential (fun s : Fin (q + 1) → ι => c (Fin.cons p s)) := by
        funext s
        exact differential_cons c p s
      rw [hfun, differential_sub, ih]
      simp

variable [Fintype ι] [AddCommGroup K]

def Regular {d : ℤ} {q : ℕ} (c : Cochain ι (Laurent ι K d) q) : Prop :=
  ∀ t, RegularOn (Set.range t) (c t)

def insertionSupport {d : ℤ} {q : ℕ} (c : Cochain ι (Laurent ι K d) (q + 1))
    (t : Fin (q + 1) → ι) : Finset (Monomial ι d) := by
  classical
  exact Finset.univ.biUnion fun p : ι => (c (Fin.cons p t)).support

def contraction {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (c : Cochain ι (Laurent ι K d) (q + 1)) : Cochain ι (Laurent ι K d) q := by
  classical
  exact fun t => Finsupp.onFinset (insertionSupport c t)
    (fun a => c (Fin.cons (pivot a) t) a)
    (fun a ha => Finset.mem_biUnion.mpr
      ⟨pivot a, Finset.mem_univ _, Finsupp.mem_support_iff.mpr ha⟩)

@[simp] theorem contraction_apply {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (c : Cochain ι (Laurent ι K d) (q + 1))
    (t : Fin (q + 1) → ι) (a : Monomial ι d) :
    contraction pivot c t a = c (Fin.cons (pivot a) t) a := rfl

theorem contraction_support_subset {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (c : Cochain ι (Laurent ι K d) (q + 1)) (t : Fin (q + 1) → ι) :
    (contraction pivot c t).support ⊆ insertionSupport c t := by
  classical
  exact Finsupp.support_onFinset_subset

theorem contraction_regular {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a))
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c) :
    Regular (contraction pivot c) := by
  intro t a ha k hk
  obtain ⟨j, hj⟩ := hc (Fin.cons (pivot a) t) a ha k hk
  cases j using Fin.cases with
  | zero =>
      simp only [Fin.cons_zero] at hj
      rw [← hj] at hk
      exact False.elim ((not_lt_of_ge (hpivot a)) hk)
  | succ j => exact ⟨j, by simpa only [Fin.cons_succ] using hj⟩

theorem differential_apply {d : ℤ} {q : ℕ} (c : Cochain ι (Laurent ι K d) q)
    (t : Fin (q + 2) → ι) (a : Monomial ι d) :
    differential c t a = differential (fun s => c s a) t := by
  simp only [differential, Finsupp.finsetSum_apply, Finsupp.smul_apply]

theorem differential_regular {d : ℤ} {q : ℕ}
    (c : Cochain ι (Laurent ι K d) q) (hc : Regular c) :
    Regular (differential c) := by
  intro t a ha k hk
  by_contra hnot
  apply ha
  rw [differential_apply]
  unfold differential
  apply Finset.sum_eq_zero
  intro i _
  have hz : c (t ∘ i.succAbove) a = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := hc (t ∘ i.succAbove) a hne k hk
    exact hnot ⟨i.succAbove j, hj⟩
  change (-1 : ℤ) ^ i.val • c (t ∘ i.succAbove) a = 0
  rw [hz, smul_zero]

theorem contraction_identity {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (c : Cochain ι (Laurent ι K d) (q + 1)) :
    contraction pivot (differential c) + differential (contraction pivot c) = c := by
  funext t
  ext a
  simp only [Pi.add_apply, Finsupp.add_apply, contraction_apply, differential_apply]
  have h := differential_cons (fun s => c s a) (pivot a) t
  rw [h]
  exact sub_add_cancel _ _

theorem exact_of_pivot {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a))
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hcocycle : differential c = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q, Regular b ∧ differential b = c := by
  refine ⟨contraction pivot c, contraction_regular pivot hpivot c hc, ?_⟩
  have h := contraction_identity pivot c
  rw [hcocycle] at h
  have hz : contraction pivot (0 : Cochain ι (Laurent ι K d) (q + 2)) = 0 := by
    funext t
    ext a
    rfl
  rw [hz, zero_add] at h
  exact h

theorem nonnegative_twist_cech_exact_all_positive {d : ℤ} (hd : 0 ≤ d) {q : ℕ}
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hcocycle : differential c = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q, Regular b ∧ differential b = c := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
      refine ⟨fun t => isEmptyElim (t 0), ?_, ?_⟩
      · intro t
        exact isEmptyElim (t 0)
      · funext t
        exact isEmptyElim (t 0)
  | inr h =>
      let pivot : Monomial ι d → ι :=
        fun a => Classical.choose (exists_nonnegative_coordinate hd a)
      have hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a) :=
        fun a => Classical.choose_spec (exists_nonnegative_coordinate hd a)
      exact exact_of_pivot pivot hpivot c hc hcocycle

end
end PiExponent.ProjectiveMonomialCechHigher

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.CechHigher
section
namespace OAI

namespace PiExponent.GeometrySupport.CechHigher

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace Abelian
open PiExponentSeshadri.ModuleFlasque
open CechOne
open scoped BigOperators

universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R)

def intersection {n : ℕ} (t : Fin n → J) : Opens X := ⨅ i, U (t i)

theorem intersectionLE {m n : ℕ} (t : Fin n → J) (f : Fin m → Fin n) :
    intersection U t ≤ intersection U (t ∘ f) :=
  le_iInf fun i => iInf_le (fun j => U (t j)) (f i)

theorem faceLE {q : ℕ} (t : Fin (q + 2) → J) (k : Fin (q + 2)) :
    intersection U t ≤ intersection U (t ∘ k.succAbove) :=
  intersectionLE U t k.succAbove

abbrev Cochain (q : ℕ) :=
  ∀ t : Fin (q + 1) → J, freeOpen R (intersection U t) ⟶ M

def differential {q : ℕ} (c : Cochain R U M q) : Cochain R U M (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    restrictHom R (faceLE U t k) (c (t ∘ k.succAbove))

def HasPrimitives (q : ℕ) : Prop :=
  ∀ c : Cochain R U M (q + 1), differential R U M c = 0 →
    ∃ b : Cochain R U M q, differential R U M b = c

@[simp] theorem restrictHom_refl {W : Opens X} (f : freeOpen R W ⟶ M) :
    restrictHom R le_rfl f = f := by
  change (PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor R).map (𝟙 W) ≫ f = f
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp f

@[simp] theorem restrictHom_sum {W V : Opens X} (h : W ≤ V)
    {T : Type*} (s : Finset T) (f : T → (freeOpen R V ⟶ M)) :
    restrictHom R h (∑ i ∈ s, f i) = ∑ i ∈ s, restrictHom R h (f i) := by
  simp only [restrictHom, Preadditive.comp_sum]

@[simp] theorem restrictHom_zsmul {W V : Opens X} (h : W ≤ V)
    (z : ℤ) (f : freeOpen R V ⟶ M) :
    restrictHom R h (z • f) = z • restrictHom R h f := by
  simp only [restrictHom, Preadditive.comp_zsmul]

def evaluate {L : Type*} (W : Opens X) (f : L → J)
    (hf : ∀ l, W ≤ U (f l)) {q : ℕ} (c : Cochain R U M q) :
    ProjectiveMonomialCechHigher.Cochain L (freeOpen R W ⟶ M) q :=
  fun t => restrictHom R (le_iInf fun i => hf (t i)) (c (f ∘ t))

theorem evaluate_differential {L : Type*} (W : Opens X) (f : L → J)
    (hf : ∀ l, W ≤ U (f l)) {q : ℕ} (c : Cochain R U M q) :
    evaluate R U M W f hf (differential R U M c) =
      ProjectiveMonomialCechHigher.differential (evaluate R U M W f hf c) := by
  funext t
  simp only [evaluate, differential, ProjectiveMonomialCechHigher.differential]
  erw [restrictHom_sum]
  apply Finset.sum_congr rfl
  intro k _
  erw [restrictHom_zsmul, restrictHom_restrictHom]
  rfl

theorem differential_squared {q : ℕ} (c : Cochain R U M q) :
    differential R U M (differential R U M c) = 0 := by
  funext t
  let W := intersection U t
  have hf : ∀ i, W ≤ U (t i) := fun i => iInf_le (fun j => U (t j)) i
  have h := congrFun (ProjectiveMonomialCechHigher.differential_squared
    (evaluate R U M W t hf c)) id
  rw [← evaluate_differential, ← evaluate_differential] at h
  change restrictHom R le_rfl (differential R U M (differential R U M c) t) = 0 at h
  simpa only [restrictHom_refl, Pi.zero_apply] using h

def map {N : SheafOfModules.{u} R} (g : M ⟶ N) {q : ℕ}
    (c : Cochain R U M q) : Cochain R U N q := fun t => c t ≫ g

theorem map_differential {N : SheafOfModules.{u} R} (g : M ⟶ N) {q : ℕ}
    (c : Cochain R U M q) :
    map R U M g (differential R U M c) = differential R U N (map R U M g c) := by
  funext t
  simp only [map, differential, Preadditive.sum_comp, Preadditive.zsmul_comp,
    restrictHom_comp]

@[simp] theorem differential_zero {q : ℕ} :
    differential R U M (0 : Cochain R U M q) = 0 := by
  funext t
  simp only [differential, Pi.zero_apply, restrictHom, comp_zero, smul_zero,
    Finset.sum_const_zero]

theorem differential_sub {q : ℕ} (c e : Cochain R U M q) :
    differential R U M (c - e) = differential R U M c - differential R U M e := by
  funext t
  simp only [differential, Pi.sub_apply, restrictHom_sub, smul_sub, Finset.sum_sub_distrib]

@[simp] theorem map_zero {N : SheafOfModules.{u} R} (g : M ⟶ N) {q : ℕ} :
    map R U M g (0 : Cochain R U M q) = 0 := by
  funext t
  exact zero_comp

theorem map_sub {N : SheafOfModules.{u} R} (g : M ⟶ N) {q : ℕ}
    (c e : Cochain R U M q) :
    map R U M g (c - e) = map R U M g c - map R U M g e := by
  funext t
  exact Preadditive.sub_comp _ _ _

theorem map_injective {N : SheafOfModules.{u} R} (g : M ⟶ N) [Mono g] {q : ℕ} :
    Function.Injective (map R U M g (q := q)) := by
  intro c e h
  funext t
  exact (cancel_mono g).mp (congrFun h t)

theorem lift_cochain (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (q : ℕ)
    (hzero : ∀ (t : Fin (q + 1) → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) S.X₁ 1), x = 0)
    (c : Cochain R U S.X₃ q) :
    ∃ b : Cochain R U S.X₂ q, map R U S.X₂ S.g b = c := by
  classical
  choose b hb using fun t =>
    lift_of_ext_one_zero R S hS (intersection U t) (hzero t) (c t)
  exact ⟨b, funext hb⟩

theorem lift_kernel_cochain (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) {q : ℕ} (c : Cochain R U S.X₂ q)
    (hc : map R U S.X₂ S.g c = 0) :
    ∃ b : Cochain R U S.X₁ q, map R U S.X₁ S.f b = c := by
  let : Mono S.f := hS.mono_f
  have hz (t : Fin (q + 1) → J) : c t ≫ S.g = 0 := congrFun hc t
  exact ⟨fun t => hS.exact.lift (c t) (hz t),
    funext (fun t => hS.exact.lift_f (c t) (hz t))⟩

theorem connecting_cocycle (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) {q : ℕ}
    (hzero : ∀ (t : Fin (q + 1) → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) S.X₁ 1), x = 0)
    (c : Cochain R U S.X₃ q) (hc : differential R U S.X₃ c = 0) :
    ∃ (b : Cochain R U S.X₂ q) (a : Cochain R U S.X₁ (q + 1)),
      map R U S.X₂ S.g b = c ∧
      map R U S.X₁ S.f a = differential R U S.X₂ b ∧
      differential R U S.X₁ a = 0 := by
  let : Mono S.f := hS.mono_f
  obtain ⟨b, hb⟩ := lift_cochain R U S hS q hzero c
  have hdb : map R U S.X₂ S.g (differential R U S.X₂ b) = 0 := by
    rw [map_differential, hb, hc]
  obtain ⟨a, ha⟩ := lift_kernel_cochain R U S hS _ hdb
  refine ⟨b, a, hb, ha, ?_⟩
  apply map_injective R U S.X₁ S.f
  rw [map_differential, ha, differential_squared, map_zero]

theorem primitives_of_shortExact (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) (q : ℕ)
    (hzero : ∀ (t : Fin (q + 2) → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) S.X₁ 1), x = 0)
    (hkernel : HasPrimitives R U S.X₁ (q + 1))
    (hmiddle : HasPrimitives R U S.X₂ q) : HasPrimitives R U S.X₃ q := by
  intro c hc
  obtain ⟨b, a, hb, ha, hclosed⟩ := connecting_cocycle R U S hS hzero c hc
  obtain ⟨e, he⟩ := hkernel a hclosed
  have hcorrected : differential R U S.X₂ (b - map R U S.X₁ S.f e) = 0 := by
    rw [differential_sub, ← map_differential, he, ha, sub_self]
  obtain ⟨v, hv⟩ := hmiddle _ hcorrected
  refine ⟨map R U S.X₂ S.g v, ?_⟩
  rw [← map_differential, hv, map_sub, hb]
  have hz : map R U S.X₂ S.g (map R U S.X₁ S.f e) = 0 := by
    funext t
    change (e t ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, comp_zero]
  rw [hz, sub_zero]

theorem insertLE (p : J) (hp : ∀ i, U i ≤ U p) {q : ℕ} (t : Fin (q + 1) → J) :
    intersection U t ≤ intersection U (Fin.cons p t) := by
  apply le_iInf
  intro i
  cases i using Fin.cases with
  | zero => exact (iInf_le (fun j => U (t j)) 0).trans (hp (t 0))
  | succ i => exact iInf_le (fun j => U (t j)) i

def contraction (p : J) (hp : ∀ i, U i ≤ U p) {q : ℕ}
    (c : Cochain R U M (q + 1)) : Cochain R U M q :=
  fun t => restrictHom R (insertLE U p hp t) (c (Fin.cons p t))

theorem restrict_cochain_congr {q : ℕ} (c : Cochain R U M q)
    {t t' : Fin (q + 1) → J} (ht : t = t') {W : Opens X}
    (h : W ≤ intersection U t) (h' : W ≤ intersection U t') :
    restrictHom R h (c t) = restrictHom R h' (c t') := by
  subst t'
  rfl

theorem contraction_differential (p : J) (hp : ∀ i, U i ≤ U p) {q : ℕ}
    (c : Cochain R U M (q + 1)) :
    contraction R U M p hp (differential R U M c) =
      c - differential R U M (contraction R U M p hp c) := by
  funext t
  simp only [contraction, differential, Pi.sub_apply]
  rw [Fin.sum_univ_succ]
  erw [restrictHom_add, restrictHom_sum]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, Fin.succAbove_zero]
  erw [restrictHom_restrictHom, restrictHom_refl]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  erw [restrictHom_zsmul, restrictHom_restrictHom]
  rw [pow_succ, mul_neg_one, neg_zsmul]
  exact congrArg (fun f : freeOpen R (intersection U t) ⟶ M => -((-1 : ℤ) ^ k.val • f))
    ((restrict_cochain_congr R U M c (Fin.cons_comp_succ_succAbove p t k)
      ((insertLE U p hp t).trans (faceLE U (Fin.cons p t) k.succ))
      ((faceLE U t k).trans (insertLE U p hp (t ∘ k.succAbove)))).trans
        (restrictHom_restrictHom R (faceLE U t k) (insertLE U p hp (t ∘ k.succAbove))
          (c (Fin.cons p (t ∘ k.succAbove)))).symm)

theorem hasPrimitives_of_containing_member (p : J) (hp : ∀ i, U i ≤ U p)
    (q : ℕ) : HasPrimitives R U M q := by
  intro c hc
  refine ⟨contraction R U M p hp c, ?_⟩
  have h := contraction_differential R U M p hp c
  rw [hc] at h
  have hz : contraction R U M p hp (0 : Cochain R U M (q + 2)) = 0 := by
    funext t
    exact comp_zero
  rw [hz] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem hasPrimitives_on_chart (p : J) (q : ℕ) :
    HasPrimitives R (fun i => U i ⊓ U p) M q := by
  apply hasPrimitives_of_containing_member R (fun i => U i ⊓ U p) M p
  intro i
  exact le_inf inf_le_right inf_le_right

def sectionZero (c : Cochain R U M 0) (i : J) : freeOpen R (U i) ⟶ M :=
  restrictHom R (le_iInf fun _ => le_rfl) (c (fun _ => i))

private theorem scalar_differential_zero_degree {B I : Type*} [AddCommGroup B]
    (c : ProjectiveMonomialCechHigher.Cochain I B 0) (i j : I) :
    ProjectiveMonomialCechHigher.differential c (Fin.cons i (fun _ => j)) =
      c (fun _ => j) - c (fun _ => i) := by
  have hsingleton (f : Fin 1 → I) : f = fun _ => f 0 := by
    funext k
    exact congrArg f (Subsingleton.elim k 0)
  simp only [ProjectiveMonomialCechHigher.differential]
  simp only [hsingleton, Function.comp_apply]
  simp [Fin.succAbove, sub_eq_add_neg]

theorem sectionZero_compatible (c : Cochain R U M 0)
    (hc : differential R U M c = 0) (i j : J) :
    restrictHom R inf_le_left (sectionZero R U M c i) =
      restrictHom R inf_le_right (sectionZero R U M c j) := by
  let W := U i ⊓ U j
  let f : Fin 2 → J := Fin.cons i (fun _ => j)
  have hf : ∀ l, W ≤ U (f l) := by
    intro l
    cases l using Fin.cases with
    | zero => exact inf_le_left
    | succ l => exact inf_le_right
  have h := evaluate_differential R U M W f hf c
  rw [hc] at h
  have h' := congrFun h (Fin.cons 0 (fun _ => 1))
  have hz : evaluate R U M W f hf (0 : Cochain R U M 1)
      (Fin.cons 0 (fun _ => 1)) = 0 := comp_zero
  rw [hz, scalar_differential_zero_degree] at h'
  have he := (sub_eq_zero.mp h'.symm).symm
  have h0 : f ∘ (fun _ : Fin 1 => (0 : Fin 2)) = (fun _ => i) := by
    funext k
    rfl
  have h1 : f ∘ (fun _ : Fin 1 => (1 : Fin 2)) = (fun _ => j) := by
    funext k
    rfl
  calc
    restrictHom R inf_le_left (sectionZero R U M c i) =
        evaluate R U M W f hf c (fun _ => 0) := by
      simp only [sectionZero, evaluate]
      erw [restrictHom_restrictHom]
      exact (restrict_cochain_congr R U M c h0 _ _).symm
    _ = evaluate R U M W f hf c (fun _ => 1) := he
    _ = restrictHom R inf_le_right (sectionZero R U M c j) := by
      simp only [sectionZero, evaluate]
      erw [restrictHom_restrictHom]
      exact restrict_cochain_congr R U M c h1 _ _

theorem glue_zero_cocycle (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (c : Cochain R U M 0)
    (hc : differential R U M c = 0) :
    ∃ g : freeOpen R V ⟶ M,
      ∀ i, restrictHom R (hUV i) g = sectionZero R U M c i := by
  exact hom_glue R U V hUV hcover M (sectionZero R U M c)
    (sectionZero_compatible R U M c hc)

def augmentation (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (f : freeOpen R V ⟶ M) : Cochain R U M 0 :=
  fun t => restrictHom R ((iInf_le (fun j => U (t j)) 0).trans (hUV (t 0))) f

@[simp] theorem augmentation_closed (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (f : freeOpen R V ⟶ M) : differential R U M (augmentation R U M V hUV f) = 0 := by
  funext t
  simp only [differential, augmentation, Pi.zero_apply]
  calc
    _ = ∑ k : Fin 2, (-1 : ℤ) ^ k.val •
        restrictHom R ((iInf_le (fun j => U (t j)) 0).trans (hUV (t 0))) f := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun g : freeOpen R (intersection U t) ⟶ M => (-1 : ℤ) ^ k.val • g)
        (restrictHom_restrictHom R _ _ f)
    _ = 0 := by rw [Fin.sum_univ_two]; simp

@[simp] theorem sectionZero_augmentation (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (f : freeOpen R V ⟶ M) (i : J) :
    sectionZero R U M (augmentation R U M V hUV f) i = restrictHom R (hUV i) f := by
  simp only [sectionZero, augmentation]
  exact restrictHom_restrictHom R _ _ f

theorem shortExact_global_lift (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i)
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (hzero : ∀ (t : Fin 1 → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) S.X₁ 1), x = 0)
    (hprimitive : HasPrimitives R U S.X₁ 0) (f : freeOpen R V ⟶ S.X₃) :
    ∃ g : freeOpen R V ⟶ S.X₂, g ≫ S.g = f := by
  let c := augmentation R U S.X₃ V hUV f
  obtain ⟨b, a, hb, ha, hclosed⟩ := connecting_cocycle R U S hS hzero c
    (augmentation_closed R U S.X₃ V hUV f)
  obtain ⟨e, he⟩ := hprimitive a hclosed
  have hcorrected : differential R U S.X₂ (b - map R U S.X₁ S.f e) = 0 := by
    rw [differential_sub, ← map_differential, he, ha, sub_self]
  obtain ⟨g, hg⟩ := glue_zero_cocycle R U S.X₂ V hUV hcover _ hcorrected
  refine ⟨g, ?_⟩
  apply hom_ext R U V hUV hcover S.X₃
  intro i
  rw [restrictHom_comp, hg i]
  change (restrictHom R _ (b (fun _ => i) - e (fun _ => i) ≫ S.f)) ≫ S.g = _
  erw [restrictHom_sub, Preadditive.sub_comp, ← restrictHom_comp,
    ← restrictHom_comp, Category.assoc, S.zero, comp_zero]
  simp only [restrictHom, comp_zero, sub_zero]
  have hi := congrFun hb (fun _ => i)
  change b (fun _ => i) ≫ S.g = c (fun _ => i) at hi
  rw [hi]
  exact sectionZero_augmentation R U S.X₃ V hUV f i

theorem ext_one_eq_zero (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i)
    (hzero : ∀ (t : Fin 1 → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) M 1), x = 0)
    (hprimitive : HasPrimitives R U M 0)
    (x : Ext.{u+1} (freeOpen R V) M 1) : x = 0 := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (freeOpen R V) hS x
    (Ext.eq_zero_of_injective _) rfl
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
  obtain ⟨g, rfl⟩ := shortExact_global_lift R U V hUV hcover S hS hzero hprimitive f
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Ext.comp_zero] at hy
  exact hy.symm

theorem ext_succ_eq_zero_of_injective_cech
    (V : Opens X) (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (hinjective : ∀ (I : SheafOfModules.{u} R) [Injective I] (q : ℕ),
      HasPrimitives R U I q)
    (n : ℕ)
    (hlocal : ∀ (q : ℕ) (t : Fin (q + 1) → J) (k : ℕ)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) M (k + 1)), x = 0)
    (hprimitive : HasPrimitives R U M n)
    (x : Ext.{u+1} (freeOpen R V) M (n + 1)) : x = 0 := by
  induction n generalizing M with
  | zero =>
      exact ext_one_eq_zero R U M V hUV hcover (fun t x => hlocal 0 t 0 x) hprimitive x
  | succ n ih =>
      let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
      have hlocal' : ∀ (q : ℕ) (t : Fin (q + 1) → J) (k : ℕ)
          (y : Ext.{u+1} (freeOpen R (intersection U t)) S.X₃ (k + 1)), y = 0 := by
        intro q t k y
        obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃
          (freeOpen R (intersection U t)) hS y (n₁ := k + 2) rfl (hlocal q t (k + 1) _)
        rw [Ext.eq_zero_of_injective z, Ext.zero_comp] at hz
        exact hz.symm
      have hprimitive' : HasPrimitives R U S.X₃ n :=
        primitives_of_shortExact R U S hS n
          (fun t y => hlocal (n + 1) t 0 y) hprimitive (hinjective S.X₂ n)
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (freeOpen R V) hS x
        (Ext.eq_zero_of_injective _) (n₀ := n + 1) rfl
      rw [ih S.X₃ hlocal' hprimitive' y, Ext.zero_comp] at hy
      exact hy.symm

private abbrev schemeFreeOpen (Y : Scheme.{u}) (V : Y.Opens) : Y.Modules :=
  freeOpen Y.ringCatSheaf V

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

theorem affine_ext_succ_eq_zero_of_injective_cech
    (Y : Scheme.{u}) [IsNoetherian Y] (A : Y.Modules) [A.IsQuasicoherent]
    (W : J → Y.Opens) (V : Y.Opens) (hWV : ∀ i, W i ≤ V)
    (hcover : V ≤ ⨆ i, W i)
    (haffine : ∀ (q : ℕ) (t : Fin (q + 1) → J), IsAffineOpen (intersection W t))
    (hinjective : ∀ (I : Y.Modules) [Injective I] (q : ℕ),
      HasPrimitives Y.ringCatSheaf W I q)
    (n : ℕ) (hprimitive : HasPrimitives Y.ringCatSheaf W A n)
    (x : Ext.{u+1} (C := Y.Modules) (schemeFreeOpen Y V) A (n + 1)) : x = 0 := by
  exact ext_succ_eq_zero_of_injective_cech Y.ringCatSheaf W A V hWV hcover
    hinjective n (fun q t k y =>
      PiExponentSeshadri.FiniteCoverCohomology.affine_open_ext_zero
        (intersection W t) (haffine q t) A k y) hprimitive x

end
end PiExponent.GeometrySupport.CechHigher

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.FreeCechResolution
section
namespace OAI

namespace PiExponent.GeometrySupport.FreeCechResolution

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology TopologicalSpace

universe u

def tupleSimplex (V : Type u) : SimplicialObject (Type u) where
  obj n := ToType n.unop → V
  map f := ↾fun t => t ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

def tupleAugmented (V : Type u) : SimplicialObject.Augmented (Type u) :=
  (tupleSimplex V).augmentOfIsTerminal Types.isTerminalPUnit

def tupleExtraDegeneracy {V : Type u} (p : V) :
    (tupleAugmented V).ExtraDegeneracy where
  s' := ↾fun _ _ => p
  s n := ↾fun t => Fin.cons p t
  s'_comp_ε := rfl
  s₀_comp_δ₁ := by
    ext t
    funext i
    fin_cases i
    rfl
  s_comp_δ₀ n := by
    ext t
    funext i
    rfl
  s_comp_δ n i := by
    ext t
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · change (Fin.cons p t : Fin (n + 3) → V) (i.succ.succAbove j.succ) = t (i.succAbove j)
      simp only [Fin.succ_succAbove_succ]
      rfl
  s_comp_σ n i := by
    ext t
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · change (Fin.cons p t : Fin (n + 2) → V) (i.succ.predAbove j.succ) = t (i.predAbove j)
      simp only [Fin.succ_predAbove_succ]
      rfl

def freeTupleComplex (R : RingCat.{u}) (V : Type u) : ChainComplex (ModuleCat R) ℕ :=
  AlternatingFaceMapComplex.obj (tupleSimplex V ⋙ ModuleCat.free R)

theorem freeTupleComplex_exact (R : RingCat.{u}) (V : Type u) (q : ℕ) :
    (freeTupleComplex R V).ExactAt (q + 1) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    let : IsEmpty (Fin (q + 2) → V) := ⟨fun t => isEmptyElim (t 0)⟩
    change ((freeTupleComplex R V).sc (q + 1)).Exact
    apply ShortComplex.exact_of_isZero_X₂
    have hz : Subsingleton (((Fin (q + 2) → V) →₀ R)) := inferInstance
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R ((Fin (q + 2) → V) →₀ R))
  | inr h =>
    let p : V := Classical.choice h
    let e := ((tupleExtraDegeneracy p).map (ModuleCat.free R)).homotopyEquiv
    apply (exactAt_iff_of_quasiIsoAt e.hom (q + 1)).2
    exact HomologicalComplex.exactAt_single_obj (ComplexShape.down ℕ) 0 _
      (q + 1) (by omega)

def coverVertices {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X) :
    (Opens X)ᵒᵖ ⥤ Type u where
  obj W := {i : ι // W.unop ≤ U i}
  map f := ↾fun i => ⟨i.val, (leOfHom f.unop).trans i.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def tuplePresheaf {C : Type u} [Category.{u} C] (V : Cᵒᵖ ⥤ Type u) :
    SimplicialObject (Cᵒᵖ ⥤ Type u) where
  obj n :=
    { obj W := ToType n.unop → V.obj W
      map f := ↾fun t i => V.map f (t i)
      map_id W := by ext t i; simp
      map_comp f g := by ext t i; simp }
  map f := { app W := ↾fun t => t ∘ f.unop.toOrderHom }
  map_id _ := rfl
  map_comp _ _ := rfl

def freePresheafComplex {C : Type u} [Category.{u} C] (R : Cᵒᵖ ⥤ RingCat.{u})
    (V : Cᵒᵖ ⥤ Type u) : ChainComplex (PresheafOfModules.{u} R) ℕ :=
  AlternatingFaceMapComplex.obj (tuplePresheaf V ⋙ PresheafOfModules.free R)

theorem exact_of_objectwise {C : Type u} [Category.{u} C]
    (R : Cᵒᵖ ⥤ RingCat.{u}) (S : ShortComplex (PresheafOfModules.{u} R))
    (hS : ∀ W, (S.map (PresheafOfModules.evaluation R W)).Exact) : S.Exact := by
  simp only [ShortComplex.exact_iff_isZero_homology] at hS ⊢
  rw [IsZero.iff_id_eq_zero]
  ext1 W
  apply (IsZero.of_iso (hS W)
    (S.mapHomologyIso (PresheafOfModules.evaluation R W)).symm).eq_of_src

theorem evaluation_freePresheafComplex {C : Type u} [Category.{u} C]
    (R : Cᵒᵖ ⥤ RingCat.{u}) (V : Cᵒᵖ ⥤ Type u) (W : Cᵒᵖ) :
    ((PresheafOfModules.evaluation R W).mapHomologicalComplex _).obj
      (freePresheafComplex R V) = freeTupleComplex (R.obj W) (V.obj W) := by
  change ((alternatingFaceMapComplex _ ⋙
    (PresheafOfModules.evaluation R W).mapHomologicalComplex _).obj
      (tuplePresheaf V ⋙ PresheafOfModules.free R)) = _
  rw [map_alternatingFaceMapComplex]
  rfl

theorem freePresheafComplex_exact {C : Type u} [Category.{u} C]
    (R : Cᵒᵖ ⥤ RingCat.{u}) (V : Cᵒᵖ ⥤ Type u) (q : ℕ) :
    (freePresheafComplex R V).ExactAt (q + 1) := by
  change ((freePresheafComplex R V).sc (q + 1)).Exact
  apply exact_of_objectwise R
  intro W
  have h := freeTupleComplex_exact (R.obj W) (V.obj W) q
  rw [← evaluation_freePresheafComplex R V W] at h
  exact h

def freeSheafComplex {X : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (V : (Opens X)ᵒᵖ ⥤ Type u) : ChainComplex (SheafOfModules.{u} R) ℕ :=
  ((PresheafOfModules.sheafification (𝟙 R.obj)).mapHomologicalComplex _).obj
    (freePresheafComplex R.obj V)

theorem freeSheafComplex_exact {X : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (V : (Opens X)ᵒᵖ ⥤ Type u) (q : ℕ) :
    (freeSheafComplex R V).ExactAt (q + 1) := by
  change (((freePresheafComplex R.obj V).sc (q + 1)).map
    (PresheafOfModules.sheafification (𝟙 R.obj))).Exact
  exact (freePresheafComplex_exact R.obj V q).map _

end
end PiExponent.GeometrySupport.FreeCechResolution

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.Cohomology.FreeCechSections
section
namespace OAI

namespace PiExponent.GeometrySupport.FreeCechSections

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open CechHigher FreeCechResolution
open scoped Simplicial BigOperators

universe u
variable {X : TopCat.{u}} {J : Type u} (U : J → Opens X)

def canonicalTuple {q : ℕ} (t : Fin (q + 1) → J) :
    ((tuplePresheaf (coverVertices U)).obj (op ⦋q⦌)).obj (op (intersection U t)) :=
  fun i => ⟨t i, iInf_le (fun j => U (t j)) i⟩

def tupleNatEquiv (F : (Opens X)ᵒᵖ ⥤ Type u) (q : ℕ) :
    (((tuplePresheaf (coverVertices U)).obj (op ⦋q⦌)) ⟶ F) ≃
      (∀ t : Fin (q + 1) → J, F.obj (op (intersection U t))) where
  toFun a t := a.app _ (canonicalTuple U t)
  invFun s :=
    { app W := ↾fun v =>
        F.map (homOfLE (le_iInf fun i => (v i).property)).op (s (fun i => (v i).val))
      naturality W V f := by
        ext v
        let t : Fin (q + 1) → J := fun i => (v i).val
        let h : W.unop ≤ intersection U t := le_iInf fun i => (v i).property
        exact F.map_comp_apply (homOfLE h).op f (s t) }
  left_inv a := by
    ext W v
    let t : Fin (q + 1) → J := fun i => (v i).val
    let h : W.unop ≤ intersection U t := le_iInf fun i => (v i).property
    have he : (((tuplePresheaf (coverVertices U)).obj (op ⦋q⦌)).map
        (homOfLE h).op) (canonicalTuple U t) = v := by
      funext i
      apply Subtype.ext
      rfl
    have hn := NatTrans.naturality_apply a (homOfLE h).op (canonicalTuple U t)
    rw [he] at hn
    exact hn.symm
  right_inv s := by
    funext t
    change F.map (𝟙 (op (intersection U t))) (s t) = s t
    rw [CategoryTheory.Functor.map_id]
    rfl

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (M : SheafOfModules.{u} R)

def freeTerm (q : ℕ) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj ((tuplePresheaf (coverVertices U)).obj (op ⦋q⦌)))

def sectionValuesEquiv (q : ℕ) : (freeTerm U R q ⟶ M) ≃
    (∀ t : Fin (q + 1) → J, M.val.obj (op (intersection U t))) :=
  ((PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).trans
    PresheafOfModules.freeHomEquiv).trans (tupleNatEquiv U _ q)

def sectionsEquiv (q : ℕ) : (freeTerm U R q ⟶ M) ≃ Cochain R U M q :=
  (sectionValuesEquiv U R M q).trans
    (Equiv.piCongrRight fun t => (freeOpenEquiv R M (intersection U t)).symm)

def tupleEmbedding {q : ℕ} (t : Fin (q + 1) → J) :
    yoneda.obj (intersection U t) ⟶ (tuplePresheaf (coverVertices U)).obj (op ⦋q⦌) :=
  yonedaEquiv.symm (canonicalTuple U t)

def generator {q : ℕ} (t : Fin (q + 1) → J) :
    freeOpen R (intersection U t) ⟶ freeTerm U R q :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map
    ((PresheafOfModules.free R.obj).map (tupleEmbedding U t))

theorem sectionsEquiv_apply (q : ℕ) (f : freeTerm U R q ⟶ M) (t : Fin (q + 1) → J) :
    sectionsEquiv U R M q f t = generator U R t ≫ f := by
  apply (freeOpenEquiv R M (intersection U t)).injective
  simp only [sectionsEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.apply_symm_apply]
  let g := (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)) f
  change (PresheafOfModules.freeHomEquiv g).app _ (canonicalTuple U t) =
    PresheafOfModules.freeYonedaEquiv
      ((PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)) (generator U R t ≫ f))
  symm
  have hs := congrArg PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_left
      ((PresheafOfModules.free R.obj).map (tupleEmbedding U t)) f)
  have hf := congrArg yonedaEquiv
    ((PresheafOfModules.freeAdjunction R.obj).homEquiv_naturality_left
      (tupleEmbedding U t) g)
  exact hs.trans (hf.trans (yonedaEquiv_comp (tupleEmbedding U t)
    (PresheafOfModules.freeHomEquiv g)))

theorem tupleEmbedding_face {q : ℕ} (t : Fin (q + 2) → J) (k : Fin (q + 2)) :
    tupleEmbedding U t ≫ (tuplePresheaf (coverVertices U)).δ k =
      yoneda.map (homOfLE (faceLE U t k)) ≫ tupleEmbedding U (t ∘ k.succAbove) := by
  simp only [tupleEmbedding]
  ext W v
  funext i
  apply Subtype.ext
  rfl

def freeFace (q : ℕ) (k : Fin (q + 2)) : freeTerm U R (q + 1) ⟶ freeTerm U R q :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map
    ((PresheafOfModules.free R.obj).map ((tuplePresheaf (coverVertices U)).δ k))

theorem generator_face {q : ℕ} (t : Fin (q + 2) → J) (k : Fin (q + 2)) :
    generator U R t ≫ freeFace U R q k =
      freeOpenMap R (homOfLE (faceLE U t k)) ≫ generator U R (t ∘ k.succAbove) := by
  simp only [generator, freeFace]
  let F : ((Opens X)ᵒᵖ ⥤ Type u) ⥤ SheafOfModules.{u} R :=
    PresheafOfModules.free R.obj ⋙ PresheafOfModules.sheafification (𝟙 R.obj)
  change F.map (tupleEmbedding U t) ≫ F.map ((tuplePresheaf (coverVertices U)).δ k) =
    F.map (yoneda.map (homOfLE (faceLE U t k))) ≫ F.map (tupleEmbedding U (t ∘ k.succAbove))
  exact (F.map_comp _ _).symm.trans
    ((congrArg (fun f => F.map f) (tupleEmbedding_face U t k)).trans (F.map_comp _ _))

def boundary (q : ℕ) : freeTerm U R (q + 1) ⟶ freeTerm U R q :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map
    ((freePresheafComplex R.obj (coverVertices U)).d (q + 1) q)

theorem boundary_eq_sum (q : ℕ) :
    boundary U R q = ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • freeFace U R q k := by
  let : (PresheafOfModules.sheafification (𝟙 R.obj)).Additive :=
    CategoryTheory.Functor.additive_of_preserves_binary_products _
  dsimp only [boundary, freePresheafComplex, freeTerm]
  rw [AlternatingFaceMapComplex.obj_d_eq]
  rw [CategoryTheory.Functor.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [CategoryTheory.Functor.map_zsmul]
  rfl

theorem boundary_squared (q : ℕ) : boundary U R (q + 1) ≫ boundary U R q = 0 := by
  unfold boundary
  erw [← CategoryTheory.Functor.map_comp, HomologicalComplex.d_comp_d,
    CategoryTheory.Functor.map_zero]
  rfl

def termShortComplex (q : ℕ) : ShortComplex (SheafOfModules.{u} R) :=
  ShortComplex.mk (boundary U R (q + 1)) (boundary U R q) (boundary_squared U R q)

theorem sectionsEquiv_boundary (q : ℕ) (f : freeTerm U R q ⟶ M) :
    sectionsEquiv U R M (q + 1) (boundary U R q ≫ f) =
      differential R U M (sectionsEquiv U R M q f) := by
  funext t
  rw [sectionsEquiv_apply, ← Category.assoc, boundary_eq_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, generator_face,
    Category.assoc, CechHigher.differential, sectionsEquiv_apply, CechOne.restrictHom]

theorem hasPrimitives_of_exact [Injective M] (q : ℕ)
    (hexact : (termShortComplex U R q).Exact) : HasPrimitives R U M q := by
  intro c hc
  let f := (sectionsEquiv U R M (q + 1)).symm c
  have hf : boundary U R (q + 1) ≫ f = 0 := by
    apply (sectionsEquiv U R M (q + 2)).injective
    rw [sectionsEquiv_boundary]
    have he : sectionsEquiv U R M (q + 1) f = c :=
      (sectionsEquiv U R M (q + 1)).apply_symm_apply c
    rw [he, hc]
    funext t
    rw [sectionsEquiv_apply, comp_zero]
    rfl
  let g : freeTerm U R q ⟶ M := hexact.descToInjective f hf
  refine ⟨sectionsEquiv U R M q g, ?_⟩
  rw [← sectionsEquiv_boundary]
  exact (congrArg (fun f : freeTerm U R (q + 1) ⟶ M => sectionsEquiv U R M (q + 1) f)
    (hexact.comp_descToInjective f hf)).trans
      ((sectionsEquiv U R M (q + 1)).apply_symm_apply c)

theorem injective_hasPrimitives [Injective M] (q : ℕ) : HasPrimitives R U M q := by
  apply hasPrimitives_of_exact U R M q
  have h := freeSheafComplex_exact R (coverVertices U) q
  exact (HomologicalComplex.exactAt_iff'
    (K := freeSheafComplex R (coverVertices U)) (i := q + 2) (j := q + 1) (k := q)
    (by simp) (by simp)).mp h

theorem ext_succ_eq_zero (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (n : ℕ)
    (hlocal : ∀ (q : ℕ) (t : Fin (q + 1) → J) (k : ℕ)
      (x : CategoryTheory.Abelian.Ext.{u+1}
        (freeOpen R (intersection U t)) M (k + 1)), x = 0)
    (hprimitive : HasPrimitives R U M n)
    (x : CategoryTheory.Abelian.Ext.{u+1} (freeOpen R V) M (n + 1)) : x = 0 := by
  exact ext_succ_eq_zero_of_injective_cech R U M V hUV hcover
    (fun I _ q => injective_hasPrimitives U R I q) n hlocal hprimitive x

private abbrev schemeFreeOpen (Y : AlgebraicGeometry.Scheme.{u}) (V : Y.Opens) : Y.Modules :=
  freeOpen Y.ringCatSheaf V

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

theorem affine_ext_succ_eq_zero
    (Y : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsNoetherian Y]
    (A : Y.Modules) [A.IsQuasicoherent]
    (W : J → Y.Opens) (V : Y.Opens) (hWV : ∀ i, W i ≤ V)
    (hcover : V ≤ ⨆ i, W i)
    (haffine : ∀ (q : ℕ) (t : Fin (q + 1) → J),
      AlgebraicGeometry.IsAffineOpen (intersection W t))
    (n : ℕ) (hprimitive : HasPrimitives Y.ringCatSheaf W A n)
    (x : CategoryTheory.Abelian.Ext.{u+1} (C := Y.Modules)
      (schemeFreeOpen Y V) A (n + 1)) : x = 0 := by
  exact affine_ext_succ_eq_zero_of_injective_cech Y A W V hWV hcover haffine
    (fun I hI q => @injective_hasPrimitives _ _ W Y.ringCatSheaf I hI q) n hprimitive x

end
end PiExponent.GeometrySupport.FreeCechSections

end OAI
end
