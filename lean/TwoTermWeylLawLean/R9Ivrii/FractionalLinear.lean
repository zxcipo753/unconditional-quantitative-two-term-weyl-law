module
public import TwoTermWeylLawLean.R9Ivrii.CoupledValues
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! ## Two mutually rational transcendental parameters are related by a fractional linear map -/

public section
noncomputable section
open Set Polynomial IntermediateField
namespace Ivrii.Formal

variable {L : Type} [Field L] {F : Subfield L} {x v : L}

theorem rational_inverse_degree (hx : Transcendental F x)
    (hv : v ∈ insertRoot F x) (hu : x ∈ insertRoot F v) :
    ∃ r : RatFunc F, r.num.natDegree ≤ 1 ∧ r.denom.natDegree ≤ 1 ∧
      v = aeval x r.num / aeval x r.denom := by
  let E := IntermediateField.adjoin F ({x} : Set L)
  let e := RatFunc.algEquivOfTranscendental x hx
  let ρ := E.val.comp e.toAlgHom
  let r := e.symm ⟨v,hv⟩
  have hr : ρ r = v := congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
  have hX : ρ RatFunc.X = x := RatFunc.algEquivOfTranscendental_X x hx
  let T := IntermediateField.adjoin F ({r} : Set (RatFunc F))
  have hl : insertRoot F v ≤ T.toSubfield.map ρ.toRingHom := by
    apply insertRoot_le
    · intro a ha
      exact Subfield.mem_map.mpr ⟨algebraMap F (RatFunc F) ⟨a,ha⟩,
        T.algebraMap_mem _,ρ.commutes _⟩
    · exact Subfield.mem_map.mpr ⟨r,IntermediateField.subset_adjoin F _ (Set.mem_singleton r),hr⟩
  obtain ⟨w,hw,he⟩ := Subfield.mem_map.mp (hl hu)
  have he' : w = RatFunc.X := ρ.injective (he.trans hX.symm)
  have ht : T = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_simple_le_iff.mpr (he' ▸ hw)
  have hd : max r.num.natDegree r.denom.natDegree = 1 := by
    unfold T at ht
    rw [← RatFunc.finrank_eq_max_natDegree,ht,IntermediateField.finrank_top]
  exact ⟨r,(le_max_left _ _).trans hd.le,(le_max_right _ _).trans hd.le,
    hr.symm.trans (RatFunc.algEquivOfTranscendental_apply _ _ r)⟩

theorem fractional_linear (hx : Transcendental F x)
    (hv : v ∈ insertRoot F x) (hu : x ∈ insertRoot F v) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F,
      c*x+d ≠ 0 ∧ v*(c*x+d) = a*x+b := by
  obtain ⟨r,hn,hd,he⟩ := rational_inverse_degree hx hv hu
  have h0 : aeval x r.denom ≠ 0 := fun h => r.denom_ne_zero
    ((transcendental_iff_injective.mp hx) (h.trans (map_zero _).symm))
  have h1 := (eq_div_iff h0).mp he
  rw [eq_X_add_C_of_natDegree_le_one hd] at h0 h1
  rw [eq_X_add_C_of_natDegree_le_one hn] at h1
  simp only [map_add,map_mul,aeval_C,aeval_X] at h0 h1
  exact ⟨_,(r.num.coeff 1).2,_,(r.num.coeff 0).2,_,(r.denom.coeff 1).2,_,
    (r.denom.coeff 0).2,h0,h1⟩

end Ivrii.Formal
