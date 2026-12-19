module
public import TwoTermWeylLawLean.R9Ivrii.FiniteBranch

/-! ## No new position equation at a residual point of full dimension -/

@[expose] public section
noncomputable section
open MvPolynomial Set
namespace Ivrii.Formal.NullArc

variable {I J K L : Type} [Field K] [Field L] [Algebra ℝ K] [Algebra ℝ L]
    {p : I → L} {z : I → K} {f : J → I}

def Specializes (p : I → L) (z : I → K) : Prop :=
  ∀ P : MvPolynomial I ℝ, aeval p P = 0 → aeval z P = 0

theorem Specializes.independent (h : Specializes p z) (hi : AlgebraicIndependent ℝ (z ∘ f)) :
    AlgebraicIndependent ℝ (p ∘ f) := by
  apply algebraicIndependent_iff.mpr
  intro P hp
  apply algebraicIndependent_iff.mp hi
  rw [← aeval_rename]
  exact h _ ((aeval_rename _ _ _).trans hp)

theorem rank_bound [Fintype I] [Fintype J] (hc : Fintype.card J + 1 = Fintype.card I)
    (hd : ¬ AlgebraicIndependent ℝ p) (hi : AlgebraicIndependent ℝ (p ∘ f))
    {x : L} (hx : x ∈ coords p) : IsAlgebraic (Algebra.adjoin ℝ (range (p ∘ f))) x := by
  by_contra h
  have he : AlgebraicIndependent ℝ (Sum.elim (fun _ : Unit => x) (p ∘ f)) :=
    AlgebraicIndependent.sumElim_iff.mpr
      ⟨hi,(algebraicIndependent_unique_type_iff (ι := Unit)).mpr h⟩
  apply hd
  refine exchange_of_mem he ?_ ?_
  · rw [Fintype.card_sum,Fintype.card_unit,add_comm,hc]
  · rintro (_|i)
    · exact hx
    · exact in_coords p (f i)

theorem Specializes.reverse [Fintype I] [Fintype J] (h : Specializes p z)
    (hc : Fintype.card J + 1 = Fintype.card I)
    (hd : ¬ AlgebraicIndependent ℝ p) (hi : AlgebraicIndependent ℝ (z ∘ f)) :
    Specializes z p := by
  intro P hz
  by_contra hp
  have ha := rank_bound hc hd (h.independent hi) (polynomial_mem (real_coords p) (in_coords p) P)
  obtain ⟨t,ht,r,hr,he⟩ := ha.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hp)
  have ht' : t ∈ Algebra.adjoin ℝ (range p) := by
    clear he
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      rw [mem_singleton_iff.mp hx,Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P,rfl⟩
    | algebraMap x => exact Algebra.adjoin_mono (range_comp_subset_range _ _) x.2
    | add _ _ _ _ h1 h2 => exact Subalgebra.add_mem _ h1 h2
    | mul _ _ _ _ h1 h2 => exact Subalgebra.mul_mem _ h1 h2
  let u : L := r
  have hr' : u ∈ Algebra.adjoin ℝ (range (p ∘ f)) := r.2
  rw [Algebra.adjoin_range_eq_range_aeval] at ht' hr'
  obtain ⟨Q,hQ⟩ := ht'
  obtain ⟨R,hR⟩ := hr'
  change aeval p Q = t at hQ
  change aeval (p ∘ f) R = u at hR
  have heq : aeval p (P * Q - rename f R) = 0 := by
    rw [map_sub,map_mul,hQ,he,aeval_rename,hR]
    exact sub_self _
  have hv := h _ heq
  rw [map_sub,map_mul,hz,zero_mul,zero_sub,neg_eq_zero,aeval_rename] at hv
  apply hr
  apply Subtype.ext
  rw [algebraicIndependent_iff.mp hi R hv,map_zero] at hR
  exact hR.symm

end Ivrii.Formal.NullArc
