module
public import TwoTermWeylLawLean.R9Ivrii.PencilExtension

/-! ## Restricting a ray to one slope and one intercept -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal

structure RayPlane (L : Type) [Field L] where
  A : Derivation ℤ L L
  B : Derivation ℤ L L
  a : L
  b : L
  commute : ∀ x, A (B x) = B (A x)
  Aa : A a = 1
  Bb : B b = 1
  Ab : A b = 0
  Ba : B a = 0

namespace RayPlane

variable {L : Type} [Field L] (R : RayPlane L)

def consts := stationary (fun _ : Unit => R.A) ⊓ stationary (fun _ : Unit => R.B)

def D (y : L) := R.A - y • R.B

def fixedField (y : L) := stationary (fun _ : Unit => R.D y)

def x (y : L) := R.b + y * R.a

structure Base (E : Subfield L) : Prop where
  a_mem : R.a ∈ E
  b_mem : R.b ∈ E
  left : ∀ z ∈ E, R.A z ∈ E
  right : ∀ z ∈ E, R.B z ∈ E

theorem consts_iff (z : L) : z ∈ R.consts ↔ R.A z = 0 ∧ R.B z = 0 :=
  ⟨fun h => ⟨h.1 (),h.2 ()⟩,fun h => ⟨fun _ => h.1,fun _ => h.2⟩⟩

theorem fixed_iff (y z : L) : z ∈ R.fixedField y ↔ R.D y z = 0 :=
  ⟨fun h => h (),fun h _ => h⟩

theorem D_apply (y z : L) : R.D y z = R.A z - y * R.B z := rfl

theorem C_fixed (y : L) : R.consts ≤ R.fixedField y := by
  intro z hz _
  rw [D_apply, (R.consts_iff z |>.mp hz).1, (R.consts_iff z |>.mp hz).2,mul_zero,sub_zero]

theorem x_fixed {y : L} (h : R.D y y = 0) : R.x y ∈ R.fixedField y := by
  intro _
  rw [x,map_add,Derivation.leibniz,h,D_apply,D_apply,R.Ab,R.Bb,R.Aa,R.Ba,smul_eq_mul,
    smul_zero,mul_one,mul_zero,sub_zero,mul_one,add_zero,zero_sub,neg_add_cancel]

variable {R} {E : Subfield L} {y : L}

theorem Base.const_closure (h : R.Base E) : R.Base (generated E (R.consts : Set L)) := by
  have f (d : Derivation ℤ L L) (he : ∀ z ∈ E, d z ∈ E) (hc : ∀ z ∈ R.consts, d z = 0) :
      DiffClosed (fun _ : Unit => d) (generated E (R.consts : Set L)) := by
    apply diffClosed_adjoin
    · exact fun _ z => le_generated _ _ (he z z.2)
    · intro _ z hz
      rw [hc z hz]
      exact (generated E (R.consts : Set L)).zero_mem
  exact ⟨le_generated _ _ h.a_mem,le_generated _ _ h.b_mem,
    f R.A h.left (fun z hz => ((R.consts_iff z).mp hz).1) (),
    f R.B h.right (fun z hz => ((R.consts_iff z).mp hz).2) ()⟩

theorem Base.pencil (h : R.Base E) (hy : R.D y y = 0) :
    DiffClosed (fun _ : Unit => R.D y) (insertRoot E y) := by
  apply diffClosed_adjoin
  · intro _ z
    rw [D_apply]
    exact (insertRoot E y).sub_mem (le_insertRoot _ _ (h.left _ z.2))
      ((insertRoot E y).mul_mem (root_mem E y) (le_insertRoot _ _ (h.right _ z.2)))
  · intro _ z hz
    rw [mem_singleton_iff.mp hz,hy]
    exact (insertRoot E y).zero_mem

theorem Base.integrals [CharZero L] (h : R.Base E) (ht : Transcendental E y)
    (hy : R.D y y = 0) :
    insertRoot E y ⊓ R.fixedField y = insertRoot (insertRoot (E ⊓ R.consts) y) (R.x y) := by
  let a := fun _ : Unit => R.a
  let b := fun _ : Unit => R.b
  let A := fun _ : Unit => R.A
  let B := fun _ : Unit => R.B
  have hr := rational_integrals (a := a) (b := b) (A := A) (B := B) ht
    (fun _ => h.left) (fun _ => h.right) (fun _ _ _ => rfl) (fun _ _ => R.commute)
    (fun _ _ _ => rfl) (by simp [A,a,R.Aa])
    (by simp [B,b,R.Bb]) (fun _ _ => R.Ab) (fun _ _ => R.Ba)
    (fun _ => h.a_mem) (fun _ => h.b_mem) (fun _ => hy)
  change insertRoot E y ⊓ R.fixedField y = pointField (E ⊓ R.consts) a b y at hr
  rw [hr]
  let K := E ⊓ R.consts
  refine le_antisymm (generated_le ((le_insertRoot _ _).trans (le_insertRoot _ _)) ?_)
    (insertRoot_le (insertRoot_le (le_generated _ _) (pointField_y K a b y))
      (pointField_x K a b y ()))
  rintro _ (rfl | ⟨_,rfl⟩)
  · exact le_insertRoot _ _ (root_mem K _)
  · exact root_mem _ _

end RayPlane
end Ivrii.Formal
