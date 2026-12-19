module
public import TwoTermWeylLawLean.R9Ivrii.ImpactDichotomy

/-! ## A rational expression in independent parameters which belongs to
the larger coefficient field descends to the smaller coefficient field -/

public section
noncomputable section
open MvPolynomial Set
namespace Ivrii.Formal

variable {I L : Type} [Field L] {F M : Subfield L} {a : I → L} {z : L}

theorem aeval_inclusion (h : F ≤ M) (a : I → L) (p : MvPolynomial I F) :
    aeval a (MvPolynomial.map (Subfield.inclusion h) p) = aeval a p := by
  rw [aeval_def,eval₂_map,aeval_def]
  rfl

theorem specialize_coordinates (hle : F ≤ M) (ha : AlgebraicIndependent M a)
    (hz : z ∈ M) (hm : z ∈ IntermediateField.adjoin F (range a)) : z ∈ F := by
  obtain ⟨r,hr,s,hs,he⟩ := IntermediateField.mem_adjoin_iff_div.mp hm
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨p,rfl⟩ := hr
  obtain ⟨q,rfl⟩ := hs
  change z = aeval a p / aeval a q at he
  by_cases h0 : aeval a q = 0
  · rw [he,h0,div_zero]
    exact F.zero_mem
  let f := Subfield.inclusion hle
  have hi : C (⟨z,hz⟩ : M) * MvPolynomial.map f q = MvPolynomial.map f p := by
    apply (show Function.Injective (aeval a : MvPolynomial I M →ₐ[M] L) from ha)
    rw [map_mul,aeval_C,aeval_inclusion,aeval_inclusion]
    exact (eq_div_iff h0).mp he
  have hq : q ≠ 0 := fun h => h0 (by rw [h,map_zero])
  obtain ⟨m,hm⟩ := support_nonempty.mpr hq
  have hn : (q.coeff m : L) ≠ 0 := fun h => (mem_support_iff.mp hm) (Subtype.ext h)
  have hd := congrArg (fun t : MvPolynomial I M => t.coeff m) hi
  rw [coeff_C_mul,coeff_map,coeff_map] at hd
  have hv : z * (q.coeff m : L) = (p.coeff m : L) := congrArg Subtype.val hd
  rw [(eq_div_iff hn).mpr hv]
  exact F.div_mem (p.coeff m).2 (q.coeff m).2

theorem stationary_coordinates [DecidableEq I] [CharZero L]
    {D : I → Derivation ℤ L L} (h : F ≤ stationary D)
    (hd : ∀ i j, D i (a j) = (Pi.single i 1 : I → L) j)
    (hz : z ∈ stationary D) (hm : z ∈ IntermediateField.adjoin F (range a)) : z ∈ F :=
  specialize_coordinates h (stationary_independent D hd) hz hm

end Ivrii.Formal
