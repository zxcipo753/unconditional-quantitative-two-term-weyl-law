module
public import TwoTermWeylLawLean.R9Ivrii.IncidentMotion

/-! ## Descent from the intersection of two incident fields -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.RayPlane

variable {L M : Type} [Field L] [Field M] {E F : Subfield L} {y : L} {R : RayPlane L}

theorem Base.free_intersection [CharZero L] (h : R.Base F)
    (he : E ≤ F) (ha : R.a ∈ E) (hb : R.b ∈ E) (hc : F ⊓ R.consts ≤ E)
    (ht : Transcendental F y) (hy : R.D y y = 0) :
    F ⊓ R.incident E y ≤ E := by
  let A := insertRoot E y
  have hm : R.x y ∈ A :=
    A.add_mem (le_insertRoot _ _ hb) (A.mul_mem (root_mem _ _) (le_insertRoot _ _ ha))
  have h0 : ∀ x ∈ insertRoot F y, (∀ _ : Unit, R.D y x = 0) → x ∈ A := by
    intro x hx hd
    have hx' : x ∈ insertRoot F y ⊓ R.fixedField y := ⟨hx,hd⟩
    rw [h.integrals ht hy] at hx'
    exact insertRoot_le (insertRoot_le (hc.trans (le_insertRoot _ _)) (root_mem _ _)) hm hx'
  have hj : E ≤ R.incident E y := le_generated _ _
  have hu := free_disjoint he ht (h.pencil hy) h0 (H := overBase hj)
    (generated_le ((le_insertRoot _ _).trans (le_generated _ _)) (fun _ hx => generated_mem _ hx))
  intro z hz
  have hh : z ∈ overBase he ⊓ overBase hj := hz
  rw [hu.inf_eq_bot] at hh
  obtain ⟨v,rfl⟩ := IntermediateField.mem_bot.mp hh
  exact v.2

variable {T : RayPlane M} {e : E →+* M} {g : L →+* M} {h : R.Ground E}
    {j : R.incident E y →+* M}

theorem OnIncident.base_le (q : OnIncident R y e g j) : e.fieldRange ≤ j.fieldRange := by
  intro z hz
  obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hz
  exact RingHom.mem_fieldRange.mpr ⟨_,(q.base r).choose_spec⟩

theorem OnIncident.base_of_range (q : OnIncident R y e g j) (v : R.incident E y)
    (hv : j v ∈ e.fieldRange) : (v : L) ∈ E := by
  obtain ⟨r,hr⟩ := RingHom.mem_fieldRange.mp hv
  have he := j.injective ((q.base r).choose_spec.trans hr)
  exact (congrArg Subtype.val he : (r : L) = (v : L)) ▸ r.2

theorem OnIncident.ray_base (q : OnIncident R y e g j) (p : Placement h T y e g)
    (hy : R.D y y = 0) (hb : R.B y ≠ 0) :
    T.Base j.fieldRange ∧ T.a ∈ e.fieldRange ∧ T.b ∈ e.fieldRange ∧
      j.fieldRange ⊓ T.consts ≤ e.fieldRange := by
  obtain ⟨h1,h2⟩ := q.motion p hy hb
  have ha : T.a ∈ e.fieldRange := RingHom.mem_fieldRange.mpr ⟨_,p.slope⟩
  have hb' : T.b ∈ e.fieldRange := RingHom.mem_fieldRange.mpr ⟨_,p.offset⟩
  refine ⟨⟨q.base_le ha,q.base_le hb',?_,?_⟩,ha,hb',?_⟩
  · exact range_closed (D := R.A) (fun r => ⟨(h1 r).mem,(h1 r).choose_spec.symm⟩) ()
  · exact range_closed (D := R.B) (fun r => ⟨(h2 r).mem,(h2 r).choose_spec.symm⟩) ()
  · intro z hz
    obtain ⟨v,rfl⟩ := RingHom.mem_fieldRange.mp hz.1
    obtain ⟨hA,hB⟩ := (T.consts_iff _).mp hz.2
    have hA' : R.A v = 0 := congrArg Subtype.val (j.injective
      ((h1 v).choose_spec.trans (hA.trans (map_zero _).symm)))
    have hB' : R.B v = 0 := congrArg Subtype.val (j.injective
      ((h2 v).choose_spec.trans (hB.trans (map_zero _).symm)))
    have hv : (v : L) ∈ E := h.contains ((R.consts_iff _).mpr ⟨hA',hB'⟩)
    exact RingHom.mem_fieldRange.mpr ⟨⟨v,hv⟩,((q.base ⟨v,hv⟩).eval v.2).symm⟩

end Ivrii.Formal.RayPlane
