module
public import TwoTermWeylLawLean.R9Ivrii.TopCoefficient

/-! ## From projective directions to independent affine coordinates on the cone -/

public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {I K : Type} [Field K] [Algebra ℝ K] {n : ℕ} {a b : Fin n → K}

theorem top_scale (P : MvPolynomial I ℝ) (s : K) (v : I → K) :
    aeval (s • v) (topForm P) = s ^ P.totalDegree * aeval v (topForm P) := by
  rw [topForm,homogeneousComponent_apply,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := (Finset.mem_filter.mp hd).2
  rw [aeval_monomial,aeval_monomial]
  simp only [Finsupp.prod,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,he]
  ring

theorem Generic.scaled_free (h : Generic a b) (e : Axes n) (r : Fin n) :
    ∃ f : Axes n, AlgebraicIndependent ℝ (side f (b r • vector e a)) := by
  let p : Option (Others r) → Others r ⊕ Fin n := fun j => j.elim (.inr r) Sum.inl
  have hp : Function.Injective p := by
    intro i j
    cases i <;> cases j <;> simp [p]
  let f := e.trans (Equiv.swap (e none) (e (some r)))
  have hf : f none = e (some r) := by simp [f]
  let z := b r • vector e a
  let T := coords (side f z)
  have hm (i : Axis n) (hi : i ≠ e (some r)) : z i ∈ T := by
    obtain ⟨_|j,rfl⟩ := f.surjective i
    · exact (hi hf).elim
    · exact in_coords (side f z) j
  have hb : b r ∈ T := by simpa [z,vector] using hm (e none) (by simp)
  have hn : b r ≠ 0 := (h.free r).ne_zero (.inr r)
  refine ⟨f,exchange_of_mem ((h.free r).comp p hp) ?_ ?_⟩
  · rw [Fintype.card_option,other_card,Fintype.card_fin]
    have hr := r.isLt
    omega
  · rintro (_|j)
    · exact hb
    · have ht := T.div_mem (hm (e (some j.val)) (by simp [j.2])) hb
      change a j.val ∈ T
      simpa [z,vector,hn,mul_comm] using ht

end Ivrii.Formal.NullArc
