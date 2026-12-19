module
public import TwoTermWeylLawLean.R9Ivrii.GraphRelations
public import TwoTermWeylLawLean.R9Ivrii.FreeEndpoints

/-! ## Embedding the ray with one transcendental height -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {L M : Type} [Field L] [Field M] {E : Subfield L}
    {e : E →+* M} {y : L} {z : M}

theorem rename_height (ht : Transcendental E y) (hz : Transcendental e.fieldRange z) :
    ∃ f : insertRoot E y →+* M, (∀ r : E, Rep f (r : L) (e r)) ∧ Rep f y z := by
  let _ := e.toAlgebra
  have hi : AlgebraicIndependent E (Subtype.val : ({y} : Set L) → L) := by
    rw [algebraicIndependent_unique_type_iff]
    exact ht
  have hu : AlgebraicIndependent E (fun _ : ({y} : Set L) => z) := by
    apply independent_along e
    rw [algebraicIndependent_unique_type_iff]
    exact hz
  obtain ⟨f,hf,hv⟩ := map_adjoin (K := E) (v := fun _ : ({y} : Set L) => z)
    (fun p => (map_eq_zero_iff _ hi).trans (map_eq_zero_iff _ hu).symm)
  exact ⟨f,fun r => ⟨le_insertRoot _ _ r.2,hf r⟩,root_mem _ _,hv ⟨_,mem_singleton y⟩⟩

namespace RayPlane
variable {R : RayPlane L} {T : RayPlane M} {g : L →+* M} {h : R.Ground E}

structure Placement (h : R.Ground E) (T : RayPlane M) (y : L)
    (e : E →+* M) (g : L →+* M) : Prop where
  slope : e h.a = T.a
  offset : e h.b = T.b
  left : Intertwines e R.A T.A
  right : Intertwines e R.B T.B
  common : ∀ r : R.consts, e (h.incl r) = g r
  point : g (R.x y) = T.x (g y)
  pencil : ∀ v, T.D (g y) (g v) = 0
  along : ∀ v, T.B (g v) = T.B (g y) * g (R.G y v)

theorem Placement.rational (p : Placement h T y e g)
    (hy : R.D y y = 0) (ht : Transcendental E y) (hz : Transcendental e.fieldRange (g y)) :
    ∃ f : insertRoot E y →+* M, (∀ r : E, Rep f (r : L) (e r)) ∧ Rep f y (g y) ∧
      Rep f (R.x y) (g (R.x y)) ∧ Intertwines f (R.D y) (T.D (g y)) := by
  obtain ⟨f,hf,hv⟩ := rename_height ht hz
  refine ⟨f,hf,hv,?_,?_⟩
  · rw [p.point,x,x]
    have ha : Rep f R.a T.a := p.slope ▸ hf h.a
    have hb : Rep f R.b T.b := p.offset ▸ hf h.b
    exact hb.add (hv.mul ha)
  · refine intertwined_generated (S := {y}) (E := E) ?_ ?_
    · intro z hz u hu
      rw [hu.unique (hf ⟨z,hz⟩),D_apply,D_apply]
      exact ((p.left ⟨z,hz⟩).through hf).sub (hv.mul ((p.right ⟨z,hz⟩).through hf))
    · rintro z hz u hu
      rw [mem_singleton_iff.mp hz] at hu ⊢
      rw [hu.unique hv,p.pencil,hy]
      exact Rep.zero _

end RayPlane
end Ivrii.Formal
