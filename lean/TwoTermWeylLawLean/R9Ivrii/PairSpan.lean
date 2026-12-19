module
public import TwoTermWeylLawLean.R9Ivrii.AdjoinMap

/-! ## Comparing polynomial relations by expanding the constants in a basis -/

public section
noncomputable section
open Set Submodule MvPolynomial
namespace Ivrii.Formal

variable {L M I : Type} [Field L] [Field M]

theorem span_zero {A : Type} [Field A] [Algebra A L] [Algebra A M]
    {v : I → L} {w : I → M} {x : L} {y : M} (h : LinearIndependent A v)
    (h' : LinearIndependent A w)
    (hm : (x,y) ∈ span A (range (fun i => (v i,w i)))) :
    x = 0 ↔ y = 0 := by
  rw [← Finsupp.range_linearCombination] at hm
  obtain ⟨l,hl⟩ := hm
  have hx : Finsupp.linearCombination A v l = x := by
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Prod.fst_sum,Prod.smul_fst] using
      congrArg Prod.fst hl
  have hy : Finsupp.linearCombination A w l = y := by
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Prod.snd_sum,Prod.smul_snd] using
      congrArg Prod.snd hl
  rw [← hx,← hy]
  exact ⟨fun he => by rw [h (he.trans (map_zero _).symm),map_zero],
    fun he => by rw [h' (he.trans (map_zero _).symm),map_zero]⟩

variable {K A H : Subfield L}

theorem span_polynomial [Algebra A M] (g : L →+* M) {v : I → L}
    (hle : K ≤ A) (hs : span K (H : Set L) ≤ span K (range v))
    (ha : ∀ r : K, algebraMap A M (Subfield.inclusion hle r) = g r)
    (p : MvPolynomial H A) :
    (aeval (Subtype.val : H → L) p,aeval (fun z : H => g z) p) ∈
      span A (range (fun i => (v i,g (v i)))) := by
  let P := span A (range (fun i => (v i,g (v i))))
  have hm (z) (hz : z ∈ span K (range v)) : (z,g z) ∈ P := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact subset_span (mem_range_self i)
    | zero =>
      rw [map_zero]
      exact P.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add]
      exact P.add_mem hx hy
    | smul c x _ hx =>
      have h := P.smul_mem (Subfield.inclusion hle c) hx
      change ((c : L)*x,Subfield.inclusion hle c • g x) ∈ P at h
      rw [Algebra.smul_def] at h
      rw [ha,← map_mul] at h
      exact h
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    let z := d.prod fun i k => (i : L)^k
    have hz : z ∈ H := H.prod_mem fun i _ => H.pow_mem i.2 _
    have he := P.smul_mem r (hm z (hs (subset_span hz)))
    rw [aeval_monomial,aeval_monomial]
    unfold z at he
    simp only [map_finsuppProd,map_pow] at he
    rw [← Algebra.smul_def,← Algebra.smul_def]
    exact he
  | add p q hp hq =>
    rw [map_add,map_add]
    exact P.add_mem hp hq

end Ivrii.Formal
