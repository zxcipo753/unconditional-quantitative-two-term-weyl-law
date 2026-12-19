module
public import TwoTermWeylLawLean.R9Ivrii.RealChord
public import TwoTermWeylLawLean.R9Ivrii.PairRoot

/-! ## The initial ray is rational in the two successive marked contacts

The travel may have zero constant term. Only its nonvanishing as a
formal series is used to recover the direction. -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] {ι : R n →+* L} {F E : Subfield L}

theorem joint_contains (hE : ∀ r : ℝ, ι (C r) ∈ E) :
    ContainsMarks ι (jointMarks ι E (P.graph 0) (P.graph 1) (P.p 1) (P.p 2)) 2 P := by
  let A := ((P.graph 1).markField ι E (P.p 2)).toSubfield
  let B := ((P.graph 0).markField ι E (P.p 1)).toSubfield
  let U := generated A (B : Set L)
  have hl : B ≤ U := fun _ h => generated_mem _ h
  have hr : A ≤ U := le_generated _ _
  have hf (i : ℕ) (hi : i < 2) :
      ((P.graph i).markField ι E (P.p (i+1))).toSubfield ≤ U := by
    interval_cases i
    · exact hl
    · exact hr
  exact ⟨fun r => hr (le_generated _ _ (hE r)),
    fun i hi k => hf i hi (generated_mem _ (Or.inl ⟨k,rfl⟩)),
    fun i hi is => hf i hi (Graph.jet_mem _ _ _ _ _)⟩

theorem chord_scaled (h : Valid 2 P) (m : ContainsMarks ι F 2 P) :
    Scaled ι F (ι (P.travel 1)) (P.u 1) := by
  intro k
  have h1 := F.sub_mem (m.position 1 (by decide) k) (m.position 0 (by decide) k)
  rwa [h.line 1 (by decide),Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,
    add_sub_cancel_left,map_mul] at h1

theorem chord_unwind (h : Valid 2 P) (m : ContainsMarks ι F 2 P)
    (inj : Function.Injective ι) (ht : P.travel 1 ≠ 0) :
    Scaled ι F (ι (P.travel 1)) (P.u 0) ∧ Anchored ι F (P.p 0) (P.u 0) := by
  have m' : ContainsMarks ι F 1 P :=
    ⟨m.constants,fun i hi => m.position i (by omega),fun i hi => m.jets i (by omega)⟩
  exact m'.supports.unwind (h.prefix (by decide)) inj
    (fun hz => ht (inj (hz.trans (map_zero ι).symm))) (chord_scaled h m)
    (CoordsIn.anchor (m.position 0 (by decide)) _)

variable (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem path_le_joint (h : Valid 2 P) (ht : P.travel 1 ≠ 0)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    let ι := algebraMap (R n) L
    let K := (algebraMap ℝ L).fieldRange
    (pathField ℝ ι c 2 P).toSubfield ≤
      jointMarks ι K (P.graph 0) (P.graph 1) (P.p 1) (P.p 2) := by
  intro ι K
  let U := jointMarks ι K (P.graph 0) (P.graph 1) (P.p 1) (P.p 2)
  have m : ContainsMarks ι U 2 P := joint_contains (fun r =>
    RingHom.mem_fieldRange.mpr ⟨r,(phase_constants n L r).symm⟩)
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨hu,hp⟩ := chord_unwind h m inj ht
  have hn : ι (P.travel 1) ≠ 0 := fun hz => ht (inj (hz.trans (map_zero _).symm))
  apply IntermediateField.adjoin_le_subfield
  · rintro _ ⟨r,rfl⟩
    rw [← phase_constants n L]
    exact m.constants _
  rintro _ (⟨i,rfl⟩|⟨_,⟨i,hi,⟨k,rfl⟩|⟨k,rfl⟩⟩,rfl⟩)
  · exact ray_coordinates_mem inj hp hu hn he ha i
  · exact m.position i hi k
  · exact m.jets i hi k

end Ivrii.Formal
