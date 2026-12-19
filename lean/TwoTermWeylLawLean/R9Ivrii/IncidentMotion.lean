module
public import TwoTermWeylLawLean.R9Ivrii.IncidentEmbedding
import Mathlib.Tactic.Ring

/-! ## Both line derivatives commute with the embedding of the incident field -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.RayPlane

variable {L M : Type} [Field L] [Field M] {E : Subfield L}
    {e : E →+* M} {y : L} {R : RayPlane L} {T : RayPlane M}
    {g : L →+* M} {h : R.Ground E} {j : R.incident E y →+* M}

theorem Placement.speed (p : Placement h T y e g) :
    T.B (g y) = (g (R.slope y) - T.a)⁻¹ := by
  have he := p.along (R.x y)
  rw [p.point,x,map_add,T.Bb,Derivation.leibniz,T.Ba,smul_zero,zero_add,smul_eq_mul] at he
  have hh : T.B (g y) * (g (R.slope y) - T.a) = 1 := by
    rw [mul_sub,RayPlane.slope,← he,mul_comm (T.B (g y)),add_sub_cancel_right]
  exact eq_inv_of_mul_eq_one_left hh

theorem OnIncident.height (q : OnIncident R y e g j) (p : Placement h T y e g)
    (hy : R.D y y = 0) (hb : R.B y ≠ 0) : Rep j (R.B y) (T.B (g y)) := by
  have ha : Rep j R.a T.a := p.slope ▸ q.base h.a
  have he := ((q.fixed _ (slope_fixed hy hb)).sub ha).inv
  rw [← p.speed,slope_formula hb,add_sub_cancel_left,inv_inv] at he
  exact he

theorem OnIncident.fixed_right (q : OnIncident R y e g j) (p : Placement h T y e g)
    (hy : R.D y y = 0) (hb : R.B y ≠ 0) (v) (hv : v ∈ R.fixedField y) :
    Rep j (R.B v) (T.B (g v)) := by
  have he := (q.height p hy hb).mul (q.fixed _ (G_closed hy hb v hv))
  rw [← p.along,G_apply,mul_inv_cancel_left₀ hb] at he
  exact he

theorem OnIncident.motion (q : OnIncident R y e g j) (p : Placement h T y e g)
    (hy : R.D y y = 0) (hb : R.B y ≠ 0) :
    Intertwines j R.A T.A ∧ Intertwines j R.B T.B := by
  constructor
  · apply intertwined_generated (E := E) (S := (R.fixedField y : Set L))
    · intro x hx u hu
      rw [hu.unique (q.base ⟨x,hx⟩)]
      exact (p.left ⟨x,hx⟩).through q.base
    · intro x hx u hu
      rw [hu.unique (q.fixed _ hx),
        sub_eq_zero.mp (show R.A x - y * R.B x = 0 from hx ()),
        sub_eq_zero.mp (show T.A (g x) - g y * T.B (g x) = 0 from p.pencil _)]
      exact (q.fixed _ (fun _ => hy)).mul (q.fixed_right p hy hb _ hx)
  · apply intertwined_generated (E := E) (S := (R.fixedField y : Set L))
    · intro x hx u hu
      rw [hu.unique (q.base ⟨x,hx⟩)]
      exact (p.right ⟨x,hx⟩).through q.base
    · intro x hx u hu
      rw [hu.unique (q.fixed _ hx)]
      exact q.fixed_right p hy hb _ hx

theorem OnIncident.range_le (q : OnIncident R y e g j) :
    j.fieldRange ≤ generated e.fieldRange (g.fieldRange : Set M) := by
  let F := generated e.fieldRange (g.fieldRange : Set M)
  intro z hz
  obtain ⟨⟨x,hx⟩,rfl⟩ := RingHom.mem_fieldRange.mp hz
  clear hz
  change x ∈ IntermediateField.adjoin E (R.fixedField y : Set L) at hx
  change j ⟨x,hx⟩ ∈ F
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    have hv : g x ∈ F := generated_mem _ (RingHom.mem_fieldRange.mpr ⟨_,rfl⟩)
    exact (q.fixed _ hx).choose_spec.symm ▸ hv
  | algebraMap r =>
    have hv : e r ∈ F := le_generated _ _ (RingHom.mem_fieldRange.mpr ⟨_,rfl⟩)
    exact (q.base r).choose_spec.symm ▸ hv
  | add x y hx hy h1 h2 =>
    rw [show j ⟨x+y,_⟩ = _ from map_add j ⟨x,hx⟩ ⟨y,hy⟩]
    exact F.add_mem h1 h2
  | mul x y hx hy h1 h2 =>
    rw [show j ⟨x*y,_⟩ = _ from map_mul j ⟨x,hx⟩ ⟨y,hy⟩]
    exact F.mul_mem h1 h2
  | inv x hx h1 =>
    rw [show j ⟨x⁻¹,_⟩ = _ from map_inv₀ j ⟨x,hx⟩]
    exact F.inv_mem h1

end Ivrii.Formal.RayPlane
