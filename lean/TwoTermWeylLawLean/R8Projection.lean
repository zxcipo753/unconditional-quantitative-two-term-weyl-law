module
public import TwoTermWeylLawLean.R8Glide

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

/-- Project coefficientwise onto a subfield, fixing every coefficient
of the given system. No finite extension hypothesis is needed. -/
theorem project_field (B : Subfield F) :
    ∃ L : F →ₗ[B] F, (∀ x, L x ∈ B) ∧ ∀ x ∈ B, L x = x := by
  let f := Algebra.linearMap (↥B) F
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective f from Subtype.val_injective))
  refine ⟨f.comp g,fun x => (g x).property,fun x hx => ?_⟩
  have h := DFunLike.congr_fun hg (⟨x,hx⟩ : B)
  exact congrArg f h

theorem project_product (B : Subfield F) (L : F →ₗ[B] F)
    (M : Matrix (Fin d) (Fin d) F) (hm : ∀ i k, M i k ∈ B) (x : Coord d F) :
    L ∘ (M *ᵥ x) = M *ᵥ (L ∘ x) := by
  funext i
  simp only [Function.comp_apply,mulVec,dotProduct,map_sum]
  exact Finset.sum_congr rfl fun k _ => L.map_smul (⟨_,hm i k⟩ : B) (x k)

/-- Descent of the translation parallel to the fixed space of M. -/
theorem glide_descent (hr : Anisotropic F) (B : Subfield F)
    (M : Matrix (Fin d) (Fin d) F) (ho : ∀ x y, (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y)
    (x b u : Coord d F) (hu : M *ᵥ u = u) (hx : M *ᵥ x + b = x - u)
    (hm : ∀ i k, M i k ∈ B) (hb : ∀ i, b i ∈ B) : ∀ i, u i ∈ B := by
  obtain ⟨L,hl,h⟩ := project_field B
  have hw : L ∘ u - u = 0 := by
    apply glide_unique hr M ho (L ∘ x - x)
    · rw [mulVec_sub,← project_product B L M hm,hu]
    have ha : M *ᵥ (L ∘ x) + b = L ∘ x - L ∘ u := by
      rw [← project_product B L M hm]
      funext i
      simpa only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,map_add,map_sub,h _ (hb i)]
        using congrArg L (congrFun hx i)
    rw [mulVec_sub,eq_sub_of_add_eq ha,eq_sub_of_add_eq hx]
    abel
  intro i
  rw [← sub_eq_zero.mp hw]
  exact hl (u i)

end Weyl.Jet.Infinite
