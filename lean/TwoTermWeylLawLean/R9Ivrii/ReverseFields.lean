module
public import TwoTermWeylLawLean.R9Ivrii.SecondFree

/-! ## Reversal preserves the field of a marked word and orientation recovery -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e b : Axes n} {c d : Vars n → R n}
    {L : Type} [Field L] {ι : R n →+* L} {F : Subfield L}

theorem marks_reverse (P : Path n) (q : ℕ) : marks (P.back q) q = marks P q := by
  ext x
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [P.back_contact hi] at hx
    exact ⟨q-(i+1),by omega,hx⟩
  · rintro ⟨i,hi,hx⟩
    refine ⟨q-(i+1),by omega,?_⟩
    rw [P.back_contact (by omega : q-(i+1) < q),Path.back]
    simp only [show q-(q-(i+1)+1) = i by omega]
    exact hx

theorem contains_reverse (m : ContainsMarks ι F q (P.back q)) :
    ContainsMarks ι F q P := by
  have hm (x) (hx : x ∈ marks P q) : ι x ∈ F := by
    rw [← marks_reverse] at hx
    obtain ⟨i,hi,⟨j,rfl⟩|⟨is,rfl⟩⟩ := hx
    · exact m.position i hi j
    · exact m.jets i hi is
  exact ⟨m.constants,fun i hi j => hm _ ⟨i,hi,Or.inl ⟨j,rfl⟩⟩,
    fun i hi is => hm _ ⟨i,hi,Or.inr ⟨is,rfl⟩⟩⟩

variable (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem forward_to_reverse (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (b none)) ≠ 0)
    (hd : ∀ i, P.u q (b (some i)) = d (.inl i) * P.u q (b none) ∧
      P.p q (b (some i)) = d (.inr i) + d (.inl i) * P.p q (b none)) :
    let ι := algebraMap (R n) L
    let A := pathField ℝ ι c q P
    let B := pathField ℝ ι d q (P.back q)
    A ≤ B ∧ (scale ι (P.u 0) e ∈ A → scale ι (P.u q) b ∈ B) := by
  intro ι A B
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  let y := scale ι (P.u q) b
  have hx : y ≠ 0 := left_ne_zero_of_mul
    ((scale_components inj hb (fun i => (hd i).1)).1.trans_ne one_ne_zero)
  have m : ContainsMarks ι B.toSubfield q P :=
    contains_reverse (path_contains (K := ℝ) (fun r => ⟨r,phase_constants n L r⟩))
  have hs : Scaled ι B.toSubfield y (P.u q) :=
    fun j => line_le_path (scale_rational_direction (K := ℝ) inj hb (fun i => (hd i).1) j)
  have hp : Anchored ι B.toSubfield (P.p q) (P.u q) :=
    initial_anchor hb hd (fun i => line_le_path (IntermediateField.subset_adjoin ℝ _ (mem_range_self i)))
  obtain ⟨hu,hw⟩ := m.supports.unwind h inj hx hs hp
  have hc := ray_coordinates_mem inj hw hu hx he ha
  have hl : A ≤ B := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨z,hz,rfl⟩)
    · exact hc i
    · rw [← marks_reverse] at hz
      exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨_,hz,rfl⟩)
  refine ⟨hl,fun h0 => ?_⟩
  have hm := B.mul_mem (hl h0) (hu (e none))
  rw [mul_left_comm,(scale_components inj he (fun i => (ha i).1)).1,mul_one] at hm
  exact hm

theorem reversed_field (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (b none)) ≠ 0)
    (hd : ∀ i, P.u q (b (some i)) = d (.inl i) * P.u q (b none) ∧
      P.p q (b (some i)) = d (.inr i) + d (.inl i) * P.p q (b none)) :
    let ι := algebraMap (R n) L
    let A := pathField ℝ ι c q P
    let B := pathField ℝ ι d q (P.back q)
    A = B ∧ (scale ι (P.u 0) e ∈ A ↔ scale ι (P.u q) b ∈ B) := by
  intro ι A B
  obtain ⟨hl,ht⟩ := forward_to_reverse L h he ha hb hd
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  let x := scale ι (P.u 0) e
  have hx : x ≠ 0 := left_ne_zero_of_mul
    ((scale_components inj he (fun i => (ha i).1)).1.trans_ne one_ne_zero)
  have m : ContainsMarks ι A.toSubfield q P :=
    path_contains (K := ℝ) (fun r => ⟨r,phase_constants n L r⟩)
  have hs : Scaled ι A.toSubfield x (P.u 0) :=
    fun j => line_le_path (scale_rational_direction (K := ℝ) inj he (fun i => (ha i).1) j)
  have hp : Anchored ι A.toSubfield (P.p 0) (P.u 0) :=
    initial_anchor he ha (fun i => line_le_path (IntermediateField.subset_adjoin ℝ _ (mem_range_self i)))
  have hu := propagate_normals inj h m.supports.normals hs (i := q) le_rfl
  have hw := m.supports.anchor_at h inj hx hs hp q le_rfl
  have hc := ray_coordinates_mem inj hw hu hx hb hd
  have hr : B ≤ A := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨z,hz,rfl⟩)
    · exact hc i
    · rw [marks_reverse] at hz
      exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨_,hz,rfl⟩)
  refine ⟨le_antisymm hl hr,ht,fun h0 => ?_⟩
  have hm := A.mul_mem (hr h0) (hu (b none))
  rw [mul_left_comm,(scale_components inj hb (fun i => (hd i).1)).1,mul_one] at hm
  exact hm

end Ivrii.Formal
