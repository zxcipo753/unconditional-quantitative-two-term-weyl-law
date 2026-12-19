module
public import TwoTermWeylLawLean.R9Ivrii.ContactPlacement

/-! ## Consistency of the two maps on the field of all pencil integrals -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal.RayPlane

variable {L M : Type} [Field L] [Field M] {E : Subfield L}
    {e : E →+* M} {y : L} {R : RayPlane L} {T : RayPlane M}
    {g : L →+* M} {h : R.Ground E}

def incident (R : RayPlane L) (E : Subfield L) (y : L) :=
  generated E (R.fixedField y : Set L)

theorem incident_eq (E : Subfield L) (hy : R.D y y = 0) :
    R.incident E y = generated (insertRoot E y) (R.fixedField y : Set L) :=
  le_antisymm (generated_le ((le_insertRoot _ _).trans (le_generated _ _))
    (fun _ hz => generated_mem _ hz)) (generated_le
    (insertRoot_le (le_generated _ _) (generated_mem _ ((R.fixed_iff _ _).mpr hy)))
    (fun _ hz => generated_mem _ hz))

structure OnIncident (R : RayPlane L) (y : L) (e : E →+* M) (g : L →+* M)
    (j : R.incident E y →+* M) : Prop where
  base : ∀ r : E, Rep j (r : L) (e r)
  fixed : ∀ x ∈ R.fixedField y, Rep j x (g x)

theorem Placement.join [CharZero L] (p : Placement h T y e g)
    (hy : R.D y y = 0) (ht : Transcendental E y) (hz : Transcendental e.fieldRange (g y)) :
    ∃ j, OnIncident R y e g j := by
  obtain ⟨f,hf,hv,hx,hd⟩ := p.rational hy ht hz
  have he : ∀ r : insertRoot E y, (r : L) ∈ R.fixedField y → f r = g r := by
    intro r hr
    have hm : (r : L) ∈ insertRoot E y ⊓ R.fixedField y := ⟨r.2,hr⟩
    rw [h.integrals ht hy] at hm
    have hk (z) (hz : z ∈ E ⊓ R.consts) : Rep f z (g z) := by
      have h' := hf (h.incl ⟨z,hz.2⟩)
      rw [p.common] at h'
      exact h'
    have h1 := Rep.generated (S := {y}) g hk (by
      rintro _ (rfl : _ = y)
      exact hv)
    have h2 := Rep.generated (S := {R.x y}) g h1 (by
      rintro _ (rfl : _ = R.x y)
      exact hx)
    exact (h2 _ hm).eval r.2
  obtain ⟨j,hj,hj'⟩ := differential_join (f := f) (D := R.D y) (d := T.D (g y))
    (fun r => ⟨(hd r).mem,(hd r).choose_spec.symm⟩) (R.fixed_iff y) (fun x _ => p.pencil x) he
  have aux : ∃ j : generated (insertRoot E y) (R.fixedField y : Set L) →+* M,
      (∀ r : E, Rep j (r : L) (e r)) ∧ ∀ z ∈ R.fixedField y, Rep j z (g z) :=
    ⟨j,fun r => (hf r).through (fun v => ⟨le_generated _ _ v.2,hj v⟩),
      fun z hz' => ⟨generated_mem _ hz',hj' ⟨z,hz'⟩⟩⟩
  rw [← incident_eq E hy] at aux
  obtain ⟨j',h1,h2⟩ := aux
  exact ⟨j',h1,h2⟩

end Ivrii.Formal.RayPlane
