module
public import TwoTermWeylLawLean.R9Ivrii.DifferentiatingHit

/-! ## The actual tower of fields of marked positions and individual jets -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {p u : V n} {G : Graph n}
    {L : Type} [Field L] {ι : R n →+* L} {D : Vars n → Derivation ℤ L L}
    {W : Vars n → Weights n} {F : Subfield L} {x : L}

theorem Graph.mark_stable (hg : G.Incident p)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (inj : Function.Injective ι) (hD : ∀ i f, D i (ι f) = ι (vary (W i) f))
    (hF : DiffClosed D F) (hb : Anchored ι F p u) (hs : Scaled ι F x u) (hx : x ≠ 0) :
    DiffClosed D (G.markField ι F p).toSubfield := by
  let E := (G.markField ι F p).toSubfield
  have hle : F ≤ E := fun _ hy => (G.markField ι F p).algebraMap_mem ⟨_,hy⟩
  have hp : CoordsIn ι E p := fun j =>
    IntermediateField.subset_adjoin F _ (Or.inl ⟨j,rfl⟩)
  have hj (is) : ι (G.jet p is) ∈ E :=
    IntermediateField.subset_adjoin F _ (Or.inr ⟨is,rfl⟩)
  have hn := (one_jet_support hp hj).1
  have hd (i) := derivative_hit i (hD i) hF hle inj hg ht hb hs hx hp hn
  apply diffClosed_adjoin
  · intro i r
    exact hle (hF i _ r.2)
  intro i z hz
  rcases hz with ⟨j,rfl⟩ | ⟨is,rfl⟩
  · exact hd i j
  · rw [Function.comp_apply,hD,Graph.vary_jet hg,map_sum]
    apply E.sum_mem
    intro j _
    rw [map_mul,← hD]
    exact E.mul_mem (hd i _) (hj _)

variable (K : Type) [Field K] [Algebra K L] (ι : R n →+* L) (c : Vars n → R n)

theorem path_zero (P : Path n) : pathField K ι c 0 P = lineField K ι c := by
  have h0 : marks P 0 = ∅ := by ext x; simp [marks]
  simp only [pathField,h0,image_empty,union_empty,lineField]

theorem path_mono {j : ℕ} (h : j ≤ q) :
    pathField K ι c j P ≤ pathField K ι c q P := by
  apply IntermediateField.adjoin.mono
  apply union_subset_union (Subset.refl _)
  apply image_mono
  rintro y ⟨i,hi,hh⟩
  exact ⟨i,hi.trans_le h,hh⟩

theorem path_succ (P : Path n) (q : ℕ) :
    (pathField K ι c (q+1) P).toSubfield =
      ((P.graph q).markField ι (pathField K ι c q P).toSubfield (P.p (q+1))).toSubfield := by
  let H := pathField K ι c q P
  let E := (P.graph q).markField ι H.toSubfield (P.p (q+1))
  have hle : H.toSubfield ≤ E.toSubfield := fun _ hx => E.algebraMap_mem ⟨_,hx⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      exact hle (H.algebraMap_mem _)
    rintro _ (⟨i,rfl⟩|⟨x,⟨i,hi,hx⟩,rfl⟩)
    · exact hle (IntermediateField.subset_adjoin K _ (Or.inl (mem_range_self i)))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil|rfl
    · exact hle (IntermediateField.subset_adjoin K _ (Or.inr ⟨x,⟨i,hil,hx⟩,rfl⟩))
    rcases hx with ⟨j,rfl⟩|⟨is,rfl⟩
    · exact IntermediateField.subset_adjoin H.toSubfield _ (Or.inl ⟨j,rfl⟩)
    · exact IntermediateField.subset_adjoin H.toSubfield _ (Or.inr ⟨is,rfl⟩)
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨x,rfl⟩
      exact path_mono K ι c (Nat.le_succ q) x.2
    rintro _ (⟨j,rfl⟩|⟨is,rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inr
        ⟨_,⟨q,Nat.lt_succ_self q,Or.inl ⟨j,rfl⟩⟩,rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inr
        ⟨_,⟨q,Nat.lt_succ_self q,Or.inr ⟨is,rfl⟩⟩,rfl⟩)

end Ivrii.Formal
