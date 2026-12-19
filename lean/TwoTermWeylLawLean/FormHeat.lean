module

public import TwoTermWeylLawLean.FormMinMax

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology ComplexInnerProductSpace

namespace Weyl.Boundary
variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {J : H →L[ℂ] X} {A : H →L[ℂ] H} {s b : ℕ → ℝ} {u v : ℕ → H} {a t : ℝ}

/-- A form version of the Peierls inequality. Test vectors need not lie
in the operator domain. Only the reference heat series must be summable. -/
theorem Decomposition.heat (h : Decomposition J A (fun i => s i + a) u)
    (ha : ∀ x, 0 ≤ ⟪x,A x⟫.re) (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (hv : Orthonormal ℂ (fun j => J (v j)))
    (hb : ∀ j, ⟪v j,A (v j)⟫.re ≤ b j + a) (ht : 0 < t)
    (hz : Summable (fun i => exp (-t * s i))) :
    Summable (fun j => exp (-t * b j)) ∧
      (∑' j, exp (-t * b j)) ≤ ∑' i, exp (-t * s i) := by
  have hsp : (Submodule.span ℂ (range (fun i => J (u i))))ᗮ = ⊥ := by
    refine bot_unique fun y hy => (Submodule.mem_bot _).mpr (h.total y fun i => ?_)
    exact (Submodule.span ℂ (range (fun i => J (u i)))).inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self i)) hy
  let p := fun j i => ‖⟪J (u i),J (v j)⟫‖^2
  let E := fun j => ∑' i, (s i+a) * p j i
  let F := fun j i => exp (-t*b j) * ((1+t*(b j+a)) * p j i - t * ((s i+a) * p j i))
  let D := fun j => exp (-t*b j) * ((1+t*(b j+a)) * 1 - t * E j)
  have hrow (j) : HasSum (F j) (D j) := by
    have hh := (HilbertBasis.mkOfOrthogonalEqBot h.orth hsp).hasSum_norm_inner_sq (J (v j))
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot,hv.1 j,one_pow] at hh
    exact ((hh.mul_left (1+t*(b j+a))).sub
      ((h.bessel ha hs (v j)).1.hasSum.mul_left t)).mul_left _
  have hd (j) : exp (-t*b j) ≤ D j := by
    have he : E j ≤ b j+a := (h.bessel ha hs (v j)).2.trans (hb j)
    apply le_mul_of_one_le_right (exp_pos _).le
    nlinarith
  have htan (j i) : F j i ≤ exp (-t*s i) * p j i := by
    have hp : 0 ≤ p j i := sq_nonneg _
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (t*(b j-s i))) (exp_pos (-t*b j)).le) hp
    rw [← exp_add,show -t*b j+t*(b j-s i) = -t*s i by ring] at h₁
    unfold F
    exact le_trans (le_of_eq (by ring)) h₁
  have hsum (I : Finset ℕ) : ∑ j ∈ I, exp (-t*b j) ≤ ∑' i, exp (-t*s i) := by
    refine (Finset.sum_le_sum (fun j _ => hd j)).trans
      (hasSum_le ?_ (hasSum_sum fun j _ => hrow j) hz.hasSum)
    intro i
    refine (Finset.sum_le_sum fun j _ => htan j i).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_of_le_one_right (exp_pos _).le
    have hh := hv.sum_inner_products_le (s := I) (J (u i))
    rw [h.orth.1 i,one_pow] at hh
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      unfold p; rw [norm_inner_symm])) hh
  exact ⟨summable_of_sum_le (fun _ => (exp_pos _).le) hsum,
    tsum_le_of_sum_le' (tsum_nonneg fun _ => (exp_pos _).le) hsum⟩

end Weyl.Boundary
