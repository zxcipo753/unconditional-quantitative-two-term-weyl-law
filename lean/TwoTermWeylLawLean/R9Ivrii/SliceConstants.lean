module
public import TwoTermWeylLawLean.R9Ivrii.SliceBase

/-! ## A free contact stays free after extending the constants of the slice -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.RayPlane

variable {L : Type} [Field L] [CharZero L] {R : RayPlane L} {E : Subfield L} {y : L}

theorem Base.enlarged (h : R.Base E) (ht : Transcendental E y) (hy : R.D y y = 0)
    (hy' : Transcendental R.consts y) (hx : Transcendental (insertRoot R.consts y) (R.x y)) :
    Transcendental (generated E (R.consts : Set L)) y := by
  apply extend_by_constants (show E ⊓ R.consts ≤ E from inf_le_left) ht
  intro J v hv hm
  have h1 := independent_height (show E ⊓ R.consts ≤ R.consts from inf_le_right) hy' hv hm
  have hle : insertRoot (E ⊓ R.consts) y ≤ insertRoot R.consts y :=
    insertRoot_le (inf_le_right.trans (le_insertRoot _ _)) (root_mem _ _)
  have h2 := independent_height hle hx h1 (fun i => le_insertRoot _ _ (hm i))
  rw [← h.integrals ht hy] at h2
  exact independent_constants h2 (h.pencil hy)
    (fun i => R.C_fixed y (hm i)) (fun _ h3 h4 => ⟨h3,h4⟩)

theorem intercept_free (h : R.Base E) (ht : Transcendental E y) :
    Transcendental (insertRoot (E ⊓ stationary (fun _ : Unit => R.B)) y) (R.x y) := by
  let K := E ⊓ stationary (fun _ : Unit => R.B)
  have hb : Transcendental K R.b := by
    intro hz
    exact one_ne_zero (R.Bb.symm.trans
      (algebraic_is_constant hz R.B (fun z => z.2.2 ())))
  have ha : R.a ∈ insertRoot K y :=
    le_insertRoot _ _ ⟨h.a_mem,fun _ => R.Ba⟩
  have hx : y * R.a ∈ insertRoot K y := (insertRoot K y).mul_mem (root_mem K y) ha
  intro hz
  apply powers_extend (show K ≤ E from inf_le_left) ht hb h.b_mem
  have hs := hz.sub (isAlgebraic_algebraMap (A := L) (⟨_,hx⟩ : insertRoot K y))
  change IsAlgebraic (insertRoot K y) (R.b + y * R.a - y * R.a) at hs
  rwa [add_sub_cancel_right] at hs

theorem height_free (R : RayPlane L) (hb : R.B y ≠ 0) : Transcendental R.consts y :=
  fun h => hb (algebraic_is_constant h R.B (fun z => z.2.2 ()))

end Ivrii.Formal.RayPlane
