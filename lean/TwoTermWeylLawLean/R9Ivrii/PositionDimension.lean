module
public import TwoTermWeylLawLean.R9Ivrii.FreeDirection

/-! ## The position of a full marking contributes at least n parameters

The ordinary line through the marking already has 2n independent
coordinates. If the position satisfies a polynomial equation, a relation
of least degree gives a nonsingular equation over the actual field. -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {K I : Type} [Field K] [Algebra ℝ K] {n : ℕ} {z : Axis n → K}

theorem regular_relation {v : I → K} (h : ¬ AlgebraicIndependent ℝ v) :
    ∃ F : MvPolynomial I ℝ, aeval v F = 0 ∧ gradient F v ≠ 0 := by
  by_contra hm
  apply h
  apply algebraicIndependent_iff.mpr
  intro f
  induction f using WellFounded.induction (measure (fun p : MvPolynomial I ℝ =>
    p.totalDegree)).wf with
  | h f ih =>
    intro hf
    have he : gradient f v = 0 := by
      by_contra hn
      exact hm ⟨f,hf,hn⟩
    have hp : ∀ i, pderiv i f = 0 := by
      intro i
      by_contra hi
      exact hi (ih _ (partial_degree_lt hi) (congrFun he i))
    rw [constant_of_partials_zero f hp] at hf ⊢
    rw [aeval_C] at hf
    rw [(algebraMap ℝ K).injective (hf.trans (map_zero _).symm),map_zero]

def FullPosition (z : Axis n → K) : Prop :=
  ∃ e : Axes n, ∃ c : Vars n → K, AlgebraicIndependent ℝ c ∧
    ∀ i, z (e (some i)) = c (.inr i) + c (.inl i) * z (e none)

theorem FullPosition.side_free (h : FullPosition z) {f : Axes n}
    (ht : coords z ≤ hull (side f z)) : AlgebraicIndependent ℝ (side f z) := by
  obtain ⟨e,c,hi,hc⟩ := h
  let v : Vars n → K := Sum.elim (fun i => c (.inl i)) (side f z)
  let J := hull v
  have hj : coords z ≤ J := ht.trans (hull_le fun i => in_hull v (.inr i))
  have hz (i) := hj (in_coords z i)
  have hs (i) : c (.inl i) ∈ J := in_hull v (.inl i)
  have hm : ∀ j, c j ∈ J := by
    rintro (i|i)
    · exact hs i
    · rw [eq_sub_of_add_eq (hc i).symm]
      exact J.sub_mem (hz _) (J.mul_mem (hs i) (hz _))
  exact (exchange (w := v) hi rfl hm).1.comp Sum.inr Sum.inr_injective

theorem full_position {M : Type} [Field M] [Algebra ℝ M] {φ : R n →ₐ[ℝ] M}
    (inj : Function.Injective φ) {p u : V n} (h : Full p u) : FullPosition (φ ∘ p) := by
  obtain ⟨e,c,_,ha,hi⟩ := h.independent
  refine ⟨e,φ ∘ c,hi.map' inj,fun i => ?_⟩
  simp only [Function.comp_apply,(ha i).2,map_add,map_mul]

end Ivrii.Formal.NullArc
