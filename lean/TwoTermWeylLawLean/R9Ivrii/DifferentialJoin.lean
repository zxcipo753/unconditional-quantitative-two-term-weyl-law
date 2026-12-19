module
public import TwoTermWeylLawLean.R9Ivrii.PairSpan

/-! ## Gluing a differential field to an independent copy of its constants -/

public section
noncomputable section
open Set Submodule
namespace Ivrii.Formal

variable {L M : Type} [Field L] [Field M] {A H : Subfield L}
    {f : A →+* M} {g : L →+* M} {D : Derivation ℤ L L} {d : Derivation ℤ M M}

theorem range_closed (hd : ∀ r : A, ∃ h : D (r : L) ∈ A, d (f r) = f ⟨_,h⟩) :
    DiffClosed (fun _ : Unit => d) f.fieldRange := by
  intro _ z hz
  obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hz
  obtain ⟨hr,he⟩ := hd r
  exact RingHom.mem_fieldRange.mpr ⟨⟨_,hr⟩,he.symm⟩

theorem differential_join
    (hd : ∀ r : A, ∃ h : D (r : L) ∈ A, d (f r) = f ⟨_,h⟩)
    (hc : ∀ z, z ∈ H ↔ D z = 0)
    (hg : ∀ z ∈ H, d (g z) = 0)
    (he : ∀ r : A, (r : L) ∈ H → f r = g r) :
    ∃ j : generated A (H : Set L) →+* M,
      (∀ r : A, j ⟨r,le_generated _ _ r.2⟩ = f r) ∧
      ∀ r : H, j ⟨r,generated_mem _ r.2⟩ = g r := by
  let K := A ⊓ H
  have hle : K ≤ A := inf_le_left
  obtain ⟨s,hs,hsp,hi⟩ := exists_linearIndependent K (H : Set L)
  let v := fun i : s => (i : L)
  have hA : DiffClosed (fun _ : Unit => D) A := fun _ z hz => (hd ⟨z,hz⟩).choose
  have hv : LinearIndependent A v := independent_constants hi hA
    (fun i _ => (hc _).mp (hs i.2)) (fun _ hz hh => ⟨hz,(hc _).mpr (hh ())⟩)
  have hconst : ∀ x ∈ f.fieldRange, (∀ _ : Unit, d x = 0) → x ∈ K.map g := by
    intro x hx hh
    obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hx
    obtain ⟨hr,h'⟩ := hd r
    have h0 : D (r : L) = 0 := congrArg Subtype.val
      (f.injective (h'.symm.trans ((hh ()).trans (map_zero _).symm)))
    have hk := (hc _).mpr h0
    exact Subfield.mem_map.mpr ⟨_,⟨r.2,hk⟩,(he r hk).symm⟩
  have hw : LinearIndependent f.fieldRange (g ∘ v) :=
    independent_constants (image_independent g hi) (range_closed hd)
      (fun i _ => hg _ (hs i.2)) hconst
  let _ := f.toAlgebra
  have hw' : LinearIndependent A (g ∘ v) := by
    apply linearIndependent_iff'.mpr
    intro t a ha j hj
    let u : A →+* f.fieldRange := f.codRestrict f.fieldRange
      (fun x => RingHom.mem_fieldRange.mpr ⟨x,rfl⟩)
    have hz : ∑ i ∈ t, (u ∘ a) i • (g ∘ v) i = 0 := by
      simp only [Algebra.smul_def] at ha
      exact ha
    exact u.injective ((linearIndependent_iff'.mp hw t _ hz j hj).trans (map_zero _).symm)
  have hs' : span K (H : Set L) ≤ span K (range v) := by
    rw [show range v = s from Subtype.range_coe,hsp]
  exact map_adjoin (v := fun z : H => g z) (K := A) (fun p =>
    span_zero hv hw' (span_polynomial g hle hs' (fun r => he _ r.2.2) p))

end Ivrii.Formal
