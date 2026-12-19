module
public import TwoTermWeylLawLean.R9Ivrii.RationalIntegrals

/-! ## Separating coefficients of a family independent after scalar extension -/

public section
noncomputable section
open Set Submodule
namespace Ivrii.Formal

variable {I J L : Type} [Field L] {K M : Subfield L} {e : J → L}
    {x : L} {v : I → L}

theorem span_image (hle : K ≤ M) (π : L →ₗ[M] L) (hπ : ∀ i, π (e i) ∈ K)
    (hx : x ∈ span K (range e)) : π x ∈ K := by
  induction hx using span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact hπ i
  | zero => rw [map_zero]; exact K.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact K.add_mem ha hb
  | smul c a _ ha =>
    change π ((c : L)*a) ∈ K
    rw [coeffMap_left π (hle c.2)]
    exact K.mul_mem c.2 ha

theorem span_separate (hle : K ≤ M) (he : LinearIndependent M e)
    (hx : x ∈ span K (range e)) (hn : x ≠ 0) :
    ∃ π : L →ₗ[M] L, π x ≠ 0 ∧ ∀ t ∈ span K (range e), π t ∈ K := by
  classical
  let f := Finsupp.linearCombination M e
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp he))
  have hge (j) : g (e j) = Finsupp.single j 1 := by
    have hv : g (f (Finsupp.single j 1)) = Finsupp.single j 1 :=
      DFunLike.congr_fun hg _
    simpa only [f,Finsupp.linearCombination_single,one_smul] using hv
  have he' : f (g x) = x := by
    clear hn
    induction hx using span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      rw [hge,Finsupp.linearCombination_single,one_smul]
    | zero => rw [map_zero,map_zero]
    | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
    | smul c a _ ha =>
      change f (g ((Subfield.inclusion hle c) • a)) = (Subfield.inclusion hle c) • a
      rw [map_smul,map_smul,ha]
  have hn' : g x ≠ 0 := fun hz => hn (by rw [← he',hz,map_zero])
  obtain ⟨i,hi : g x i ≠ 0⟩ := Finsupp.ne_iff.mp hn'
  let π := (Algebra.linearMap M L).comp ((FunLike.evalLinearMap M (J →₀ ↥M) i).comp g)
  have hp (t : L) : π t = (g t i : L) := rfl
  refine ⟨π,fun h => hi (Subtype.ext h),fun t ht => span_image hle π ?_ ht⟩
  intro j
  rw [hp,hge,Finsupp.single_apply]
  split
  · exact K.one_mem
  · exact K.zero_mem

end Ivrii.Formal
