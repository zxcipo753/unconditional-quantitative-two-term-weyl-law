module
public import TwoTermWeylLawLean.R9Ivrii.FreeIncidence

/-! ## Full column rank of mixed derivatives (§1.6)

Ordered derivatives let the proof work even without commutativity.
The empty word gives the undifferentiated row. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {I J L : Type} [Field L] {D : I → Derivation ℤ L L} {v : J → L}

def derivativeRow (D : I → Derivation ℤ L L) (x : L) : List I → L
  | [] => x
  | i :: w => D i (derivativeRow D x w)

theorem derivative_relation (hf : LinearIndependent (stationary D) v)
    (s : Finset J) (a : J → L) (hs : ∀ w, ∑ j ∈ s, a j * derivativeRow D (v j) w = 0) :
    ∀ j ∈ s, a j = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro j hj
    by_contra hn
    let b := fun k => a k / a j
    have hj' : b j = 1 := div_self hn
    have hz (w) : ∑ k ∈ s, b k * derivativeRow D (v k) w = 0 := by
      simp only [b,div_mul_eq_mul_div,← Finset.sum_div,hs,zero_div]
    have hd (i : I) (w) : ∑ k ∈ s, D i (b k) * derivativeRow D (v k) w = 0 := by
      have ht := congrArg (D i) (hz w)
      simp only [map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,map_zero] at ht
      have h0 := hz (i::w)
      simp only [derivativeRow] at h0
      rw [h0,zero_add] at ht
      simpa only [mul_comm] using ht
    have he (k) (hk : k ∈ s) (i : I) : D i (b k) = 0 := by
      have h1 : D i (b j) = 0 := by rw [hj',Derivation.map_one_eq_zero]
      by_cases hkj : k = j
      · exact hkj.symm ▸ h1
      have hh (w) : ∑ r ∈ s.erase j, D i (b r) * derivativeRow D (v r) w = 0 := by
        rw [Finset.sum_erase_eq_sub hj,hd,h1,zero_mul,sub_zero]
      exact ih _ (Finset.erase_ssubset hj) (fun r => D i (b r)) hh k
        (Finset.mem_erase.mpr ⟨hkj,hk⟩)
    let f := fun k => if hk : k ∈ s then (⟨b k,he k hk⟩ : stationary D) else 0
    have hsum : ∑ k ∈ s, f k • v k = 0 := by
      refine (Finset.sum_congr rfl ?_).trans (hz [])
      intro k hk
      rw [show f k = _ from dite_eq_left hk,derivativeRow]
      rfl
    have hfj := linearIndependent_iff'.mp hf s f hsum j hj
    have hbj : b j = 0 := by
      simpa only [f,dite_eq_left hj,Subfield.coe_zero] using congrArg Subtype.val hfj
    exact one_ne_zero (hj'.symm.trans hbj)

theorem taylor_independent (hf : LinearIndependent (stationary D) v) :
    LinearIndependent L (fun j => derivativeRow D (v j)) := by
  apply linearIndependent_iff'.mpr
  intro s a hs j hj
  apply derivative_relation hf s a _ j hj
  intro w
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hs w

theorem taylor_independent_extension (M : Type*) [Field M] [Algebra L M]
    (hf : LinearIndependent (stationary D) v) :
    LinearIndependent M (fun j => algebraMap L M ∘ derivativeRow D (v j)) :=
  by
    let f := Algebra.linearMap L M
    obtain ⟨π,hπ⟩ := f.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap L M).injective)
    apply linearIndependent_iff'.mpr
    intro s a hs j hj
    by_contra hn
    let b := fun k => π (a k / a j)
    have hh (w) : ∑ i ∈ s, b i * derivativeRow D (v i) w = 0 := by
      have hw := congrFun hs w
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        Function.comp_apply] at hw
      have ht := congrArg π (show (∑ i ∈ s, a i *
        algebraMap L M (derivativeRow D (v i) w)) / a j = 0 by rw [hw,zero_div])
      rw [Finset.sum_div,map_sum,map_zero] at ht
      refine (Finset.sum_congr rfl ?_).trans ht
      intro i _
      rw [← div_mul_eq_mul_div,mul_comm (a i / a j),← Algebra.smul_def,map_smul,
        smul_eq_mul,mul_comm]
    have he := derivative_relation hf s b hh j hj
    have h1 : π (algebraMap L M 1) = 1 := DFunLike.congr_fun hπ (1 : L)
    rw [map_one] at h1
    exact one_ne_zero (by simpa only [b,div_self hn,h1] using he)

end Ivrii.Formal
