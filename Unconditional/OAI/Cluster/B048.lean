-- Combined from the vendored rational-log library, keeping the original declaration bodies.
import OAI.Cluster.B047

-- Begin OAI.NumberTheory.PiExponent.Geometry.CurveImageOpenLocus
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace PiExponent.CurveBlowupImage
variable {C X : Scheme.{0}}

theorem nonconstant_of_closedImmersion_on_open (f : C ⟶ X)
    (hdim : topologicalKrullDim C = 1) (U : X.Opens)
    [IsClosedImmersion (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    ¬ ∃ x : X, Set.range f ⊆ {x} := by
  rintro ⟨x, hx⟩
  have he : ∀ c : C, f c = x := fun c => hx ⟨c, rfl⟩
  obtain ⟨q⟩ := hU
  have hxU : x ∈ U := (he q.1) ▸ q.2
  let : Subsingleton C := ⟨fun a b => by
    have ha : f a ∈ U := (he a).symm ▸ hxU
    have hb : f b ∈ U := (he b).symm ▸ hxU
    have hab : (f ∣_ U) (⟨a,ha⟩ : (f ⁻¹ᵁ U).toScheme) =
        (f ∣_ U) (⟨b,hb⟩ : (f ⁻¹ᵁ U).toScheme) := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe f U ⟨a, ha⟩).trans
        ((he a).trans ((he b).symm.trans (morphismRestrict_base_coe f U ⟨b, hb⟩).symm))
    exact congrArg Subtype.val ((f ∣_ U).isEmbedding.injective hab)⟩
  have hh := topologicalKrullDim_zero_of_discreteTopology C
  rw [hdim] at hh
  norm_num at hh

theorem exists_image_outside_closed_points [IsIntegral C] (f : C ⟶ X)
    (Z : Set X) (hZ : ∀ x ∈ Z, IsClosed ({x} : Set X))
    (hn : ¬ ∃ x : X, Set.range f ⊆ {x}) : ∃ c : C, f c ∉ Z := by
  by_contra h
  push Not at h
  have hc := hZ (f (genericPoint C)) (h (genericPoint C))
  apply hn
  refine ⟨f (genericPoint C), ?_⟩
  rintro _ ⟨c,rfl⟩
  have hh := ((genericPoint_spec C).specializes (Set.mem_univ c)).map f.continuous
  have hm := hh.mem_closure
  rwa [hc.closure_eq] at hm

end PiExponent.CurveBlowupImage

end

end OAI
end

-- Begin OAI.NumberTheory.PiExponent.LocalAlgebra.OpenIsoFunctionField
section
namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace PiExponent.CurveBlowupImage
variable {C X : Scheme.{0}} [IsIntegral C] [IsIntegral X]

def functionFieldMap (f : C ⟶ X) [IsDominant f] : X.functionField ⟶ C.functionField :=
  eqToHom (congrArg (fun x => X.presheaf.stalk x)
    (genericPoint_eq_of_isDominant f).symm) ≫ f.stalkMap (genericPoint C)

theorem functionFieldMap_isIso (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    IsIso (functionFieldMap f) := by
  have hx : f (genericPoint C) ∈ U := by
    apply ((genericPoint_spec C).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr
    obtain ⟨q⟩ := hU
    exact ⟨q.1, trivial, q.2⟩
  let := stalkMap_isIso_of_restrict f U (genericPoint C) hx
  unfold functionFieldMap
  infer_instance

def functionFieldIso (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    X.functionField ≅ C.functionField :=
  letI := functionFieldMap_isIso f U hU
  asIso (functionFieldMap f)

private theorem eqToHom_fromSpecStalk (X : Scheme.{0}) {x y : X} (h : x = y) :
    Spec.map (eqToHom (congrArg (fun z => X.presheaf.stalk z) h)) ≫
      X.fromSpecStalk x = X.fromSpecStalk y := by
  subst y
  simp

theorem functionFieldMap_fromSpecStalk (f : C ⟶ X) [IsDominant f] :
    Spec.map (functionFieldMap f) ≫ X.fromSpecStalk (genericPoint X) =
      C.fromSpecStalk (genericPoint C) ≫ f := by
  unfold functionFieldMap
  rw [Spec.map_comp, Category.assoc,
    eqToHom_fromSpecStalk X (genericPoint_eq_of_isDominant f).symm]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk f

theorem functionFieldIso_fromSpecStalk (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    Spec.map (functionFieldIso f U hU).hom ≫ X.fromSpecStalk (genericPoint X) =
      C.fromSpecStalk (genericPoint C) ≫ f :=
  functionFieldMap_fromSpecStalk f

end PiExponent.CurveBlowupImage

end

end OAI
end
