module
public import TwoTermWeylLawLean.R9Ivrii.ChosenRoot
public import TwoTermWeylLawLean.R9Ivrii.FieldExchange

/-! ## Independent residual parameters prevent loss of nonzero algebraic elements -/

public section
noncomputable section
open Set MvPolynomial
namespace Ivrii.Formal.NullArc.Origin

variable {K M : Type} [Field K] [Field M] [Algebra (PowerSeries K) M] {o : Origin K M}
    {I F : Type} [Field F] [Algebra F K] [Algebra F M]
    {v : I → M} {u : I → K}
    (hc : ∀ c : F, o.Res (algebraMap F M c) (algebraMap F K c))
    (hv : ∀ i, o.Res (v i) (u i))

include hc hv

theorem polynomial (p : MvPolynomial I F) :
    o.Res (aeval v p) (aeval u p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [aeval_C,aeval_C]; exact hc r
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul,map_mul,aeval_X,aeval_X]; exact hp.mul (hv i)

theorem independent (hi : AlgebraicIndependent F u) : AlgebraicIndependent F v := by
  apply algebraicIndependent_iff.mpr
  intro p h
  have hp := polynomial hc hv p
  rw [h] at hp
  exact algebraicIndependent_iff.mp hi p (hp.unique o.zero)

theorem generated_residue (hi : AlgebraicIndependent F u) (x : Algebra.adjoin F (range v)) :
    ∃ a, o.Res (x : M) a ∧ (a = 0 → x = 0) := by
  obtain ⟨x,hx⟩ := x
  have hr : Algebra.adjoin F (range v) ≤ (aeval v : MvPolynomial I F →ₐ[F] M).range :=
    Algebra.adjoin_le (range_subset_iff.mpr fun i => ⟨X i,aeval_X _ _⟩)
  obtain ⟨p,hp⟩ := hr hx
  refine ⟨aeval u p,?_,fun hz => ?_⟩
  · change o.Res x _
    rw [← hp]
    exact polynomial hc hv p
  · apply Subtype.ext
    change x = 0
    rw [← hp,algebraicIndependent_iff.mp hi p hz,map_zero]

theorem algebraic_residue_ne (hi : AlgebraicIndependent F u)
    {x : M} {a : K} (h : o.Res x a) (hx : x ≠ 0)
    (ha : IsAlgebraic (IntermediateField.adjoin F (range v)).toSubfield x) : a ≠ 0 := by
  let A := Algebra.adjoin F (range v)
  have ht : IsAlgebraic A x := algebraic_adjoin_iff.mpr ha
  obtain ⟨t,ht,r,hr,he⟩ := ht.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hx)
  have hm : ∃ b, o.Res t b := by
    clear he
    induction ht using Algebra.adjoin_induction with
    | mem z hz => rw [mem_singleton_iff.mp hz]; exact ⟨_,h⟩
    | algebraMap z =>
      obtain ⟨b,hb,_⟩ := generated_residue hc hv hi z
      exact ⟨b,hb⟩
    | add x y _ _ h1 h2 =>
      obtain ⟨_,h1⟩ := h1
      obtain ⟨_,h2⟩ := h2
      exact ⟨_,h1.add h2⟩
    | mul x y _ _ h1 h2 =>
      obtain ⟨_,h1⟩ := h1
      obtain ⟨_,h2⟩ := h2
      exact ⟨_,h1.mul h2⟩
  obtain ⟨b,hb⟩ := hm
  obtain ⟨c,hc',hn⟩ := generated_residue hc hv hi r
  intro h0
  have hh := h.mul hb
  rw [he,h0,zero_mul] at hh
  exact hr (hn (hc'.unique hh))

end Ivrii.Formal.NullArc.Origin
