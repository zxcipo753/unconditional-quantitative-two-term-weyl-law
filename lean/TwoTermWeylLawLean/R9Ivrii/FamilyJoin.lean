module
public import TwoTermWeylLawLean.R9Ivrii.PairSpan

/-! ## Independent specializations with a family of differential operators -/

public section
noncomputable section
open Set Submodule
namespace Ivrii.Formal

variable {I L M : Type} [Field L] [Field M] {A H : Subfield L}
    {f : A →+* M} {g : L →+* M} {D : I → Derivation ℤ L L} {d : I → Derivation ℤ M M}

theorem family_range_closed (hd : ∀ i, ∀ r : A, ∃ h : D i (r : L) ∈ A, d i (f r) = f ⟨_,h⟩) :
    DiffClosed d f.fieldRange := by
  intro i z hz
  obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hz
  obtain ⟨hr,he⟩ := hd i r
  exact RingHom.mem_fieldRange.mpr ⟨⟨_,hr⟩,he.symm⟩

theorem family_join
    (hd : ∀ i, ∀ r : A, ∃ h : D i (r : L) ∈ A, d i (f r) = f ⟨_,h⟩)
    (hk : H ≤ stationary D)
    (hc : ∀ z ∈ A, (∀ i, D i z = 0) → z ∈ H)
    (hg : ∀ z ∈ H, ∀ i, d i (g z) = 0)
    (he : ∀ r : A, (r : L) ∈ H → f r = g r) :
    ∃ j : generated A (H : Set L) →+* M,
      (∀ r : A, j ⟨r,le_generated _ _ r.2⟩ = f r) ∧
      ∀ r : H, j ⟨r,generated_mem _ r.2⟩ = g r := by
  let K := A ⊓ H
  have hle : K ≤ A := inf_le_left
  obtain ⟨s,hs,hsp,hi⟩ := exists_linearIndependent K (H : Set L)
  let v := fun i : s => (i : L)
  have hA : DiffClosed D A := fun i z hz => (hd i ⟨z,hz⟩).choose
  have hv : LinearIndependent A v := independent_constants hi hA
    (fun i => hk (hs i.2)) (fun _ hz hh => ⟨hz,hc _ hz hh⟩)
  have hconst : ∀ x ∈ f.fieldRange, (∀ i, d i x = 0) → x ∈ K.map g := by
    intro x hx hh
    obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hx
    have hk : (r : L) ∈ H := by
      apply hc _ r.2
      intro i
      obtain ⟨hr,h'⟩ := hd i r
      exact congrArg Subtype.val (f.injective (h'.symm.trans ((hh i).trans (map_zero _).symm)))
    exact Subfield.mem_map.mpr ⟨_,⟨r.2,hk⟩,(he r hk).symm⟩
  have hw : LinearIndependent f.fieldRange (g ∘ v) :=
    independent_constants (image_independent g hi) (family_range_closed hd)
      (fun i => hg _ (hs i.2)) hconst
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
