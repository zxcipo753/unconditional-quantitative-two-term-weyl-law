module
public import TwoTermWeylLawLean.R9Ivrii.DifferentialFrame

/-! ## Linear independence of constants under differential base change (§1.4) -/

public section
noncomputable section
namespace Ivrii.Formal

variable {I J L : Type} [Field L] {D : I → Derivation ℤ L L}
    {F M : Subfield L} {v : J → L}

theorem constant_dependence (hf : LinearIndependent F v) (hm : DiffClosed D M)
    (hc : ∀ j i, D i (v j) = 0) (h0 : ∀ x ∈ M, (∀ i, D i x = 0) → x ∈ F)
    (s : Finset J) (a : J → L) (ha : ∀ j, a j ∈ M) (hs : ∑ j ∈ s, a j * v j = 0) :
    ∀ j ∈ s, a j = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro j hj
    by_contra hn
    let b := fun k => a k / a j
    have hb (k) : b k ∈ M := M.div_mem (ha _) (ha _)
    have hj' : b j = 1 := div_self hn
    have hz : ∑ k ∈ s, b k * v k = 0 := by
      simp only [b,div_mul_eq_mul_div,← Finset.sum_div,hs,zero_div]
    have hd (i : I) : ∑ k ∈ s, D i (b k) * v k = 0 := by
      simpa only [map_sum,Derivation.leibniz,hc,smul_eq_mul,mul_zero,zero_add,add_zero,map_zero,
        mul_comm] using congrArg (D i) hz
    have he (k) (hk : k ∈ s) (i : I) : D i (b k) = 0 := by
      have h1 : D i (b j) = 0 := by rw [hj',Derivation.map_one_eq_zero]
      by_cases hkj : k = j
      · exact hkj.symm ▸ h1
      have hh : ∑ r ∈ s.erase j, D i (b r) * v r = 0 := by
        rw [Finset.sum_erase_eq_sub hj,hd,h1,zero_mul,sub_zero]
      exact ih _ (Finset.erase_ssubset hj) (fun r => D i (b r))
        (fun r => hm i _ (hb r)) hh k (Finset.mem_erase.mpr ⟨hkj,hk⟩)
    let f := fun k => if hk : k ∈ s then (⟨b k,h0 _ (hb k) (he k hk)⟩ : F) else 0
    have hsum : ∑ k ∈ s, f k • v k = 0 := by
      refine (Finset.sum_congr rfl ?_).trans hz
      intro k hk
      rw [show f k = _ from dite_eq_left hk]
      rfl
    have hfj := linearIndependent_iff'.mp hf s f hsum j hj
    have hbj : b j = 0 := by
      simpa only [f,dite_eq_left hj,Subfield.coe_zero] using congrArg Subtype.val hfj
    exact one_ne_zero (hj'.symm.trans hbj)

theorem independent_constants (hf : LinearIndependent F v) (hm : DiffClosed D M)
    (hc : ∀ j i, D i (v j) = 0) (h0 : ∀ x ∈ M, (∀ i, D i x = 0) → x ∈ F) :
    LinearIndependent M v := by
  apply linearIndependent_iff'.mpr
  intro s a hs j hj
  exact Subtype.ext (constant_dependence hf hm hc h0 s (fun i => a i)
    (fun i => (a i).2) hs j hj)

end Ivrii.Formal
