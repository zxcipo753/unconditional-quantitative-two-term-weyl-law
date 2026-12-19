module
public import TwoTermWeylLawLean.R9Ivrii.ParameterCount

/-! ## One-contact field in outgoing coordinates -/

public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem one_contact_coordinates (h : Valid 1 P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    let ι := algebraMap (R n) L
    let K := (algebraMap ℝ L).fieldRange
    let J := ((P.graph 0).markField ι K (P.p 1)).toSubfield
    ∃ a : Fin n → L, (pathField ℝ ι c 1 P).toSubfield = generated J (range a) := by
  intro ι K J
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨b,d,hb,hd,_⟩ := h.full_at 1 le_rfl
  let a := fun i : Fin n => ι (d (.inl i))
  let E := generated J (range a)
  let F := (pathField ℝ ι c 1 P).toSubfield
  let x := scale ι (P.u 1) b
  have hje : J ≤ E := le_generated _ _
  have hke : K ≤ E := (le_generated _ _).trans hje
  have hm : ContainsMarks ι E 1 P := by
    constructor
    · intro r
      rw [phase_constants]
      exact hke (RingHom.mem_fieldRange.mpr ⟨r,rfl⟩)
    · intro i hi j
      obtain rfl : i = 0 := by omega
      exact hje (generated_mem K (Or.inl ⟨j,rfl⟩))
    · intro i hi is
      obtain rfl : i = 0 := by omega
      exact hje (generated_mem K (Or.inr ⟨is,rfl⟩))
  obtain ⟨h1,h2⟩ := scale_components inj hb (fun i => (hd i).1)
  have hx : x ≠ 0 := left_ne_zero_of_mul (h1.trans_ne one_ne_zero)
  have hs : Scaled ι E x (P.u 1) := by
    intro j
    obtain ⟨o,rfl⟩ := b.surjective j
    cases o with
    | none => rw [h1]; exact E.one_mem
    | some i => rw [h2]; exact generated_mem J (mem_range_self i)
  obtain ⟨hu,hp⟩ := hm.supports.unwind h inj hx hs
    (CoordsIn.anchor (hm.position 0 Nat.one_pos) _)
  have hc := ray_coordinates_mem inj hp hu hx he ha
  refine ⟨a,le_antisymm ?_ ?_⟩
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      exact hke (RingHom.mem_fieldRange.mpr ⟨r,rfl⟩)
    rintro _ (⟨j,rfl⟩|⟨z,⟨i,hi,⟨j,rfl⟩|⟨is,rfl⟩⟩,rfl⟩)
    · exact hc j
    · exact hm.position i hi j
    · exact hm.jets i hi is
  · have m : ContainsMarks ι F 1 P :=
      path_contains (K := ℝ) (fun r => ⟨r,phase_constants n L r⟩)
    have hf : J ≤ F := by
      apply generated_le
      · rintro z hz
        obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hz
        exact (pathField ℝ ι c 1 P).algebraMap_mem _
      rintro _ (⟨j,rfl⟩|⟨is,rfl⟩)
      · exact m.position 0 Nat.one_pos j
      · exact m.jets 0 Nat.one_pos is
    have ho : Scaled ι F (scale ι (P.u 0) e) (P.u 0) := fun k =>
      line_le_path (scale_rational_direction (K := ℝ) inj he (fun i => (ha i).1) k)
    have hn := left_ne_zero_of_mul
      ((scale_components inj he (fun i => (ha i).1)).1.trans_ne one_ne_zero)
    have hv := propagate_normals inj h m.supports.normals ho (i := 1) le_rfl
    have hr := ray_coordinates_mem inj (CoordsIn.anchor (m.position 0 Nat.one_pos) _) hv hn hb hd
    exact generated_le hf (range_subset_iff.mpr fun i => hr (.inl i))

end Ivrii.Formal
