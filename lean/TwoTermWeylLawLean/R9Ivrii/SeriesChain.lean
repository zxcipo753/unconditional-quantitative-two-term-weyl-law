module
public import TwoTermWeylLawLean.R9Ivrii.Action

/-! ## Algebraic chain rule for formal graphs

Continuity here is coefficientwise continuity with discrete coefficients.
There is no convergence assumption on the Taylor expansions. -/

public section
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology
namespace Ivrii.Formal

section Series
variable {K σ τ : Type} [CommRing K] [Fintype σ]
    {a : σ → MvPowerSeries τ K}

theorem continuous_partial [UniformSpace K] [DiscreteUniformity K] (i : τ) :
    Continuous (pderiv i : MvPowerSeries τ K → MvPowerSeries τ K) := by
  refine continuous_pi_iff.mpr fun d => ?_
  change Continuous fun f : MvPowerSeries τ K => coeff d (pderiv i f)
  simp_rw [coeff_pderiv]
  exact (continuous_coeff K _).mul continuous_const

theorem subst_partial (ha : HasSubst a) (j : τ) (f : MvPowerSeries σ K) :
    pderiv j (subst a f) = ∑ i, subst a (pderiv i f) * pderiv j (a i) := by
  classical
  let : UniformSpace K := ⊥
  refine (denseRange_toMvPowerSeries (R := K) (σ := σ)).induction_on
    (p := fun g => pderiv j (subst a g) =
      ∑ i, subst a (pderiv i g) * pderiv j (a i)) f ?_ ?_
  · have hf : Continuous (subst a : MvPowerSeries σ K → MvPowerSeries τ K) :=
      continuous_subst ha
    have hl : Continuous (fun b => pderiv j (subst a (b : MvPowerSeries σ K))) :=
      (continuous_partial j).comp hf
    have hr : Continuous (fun b : MvPowerSeries σ K =>
        ∑ i, subst a (pderiv i b) * pderiv j (a i)) := by
      apply continuous_finsetSum
      intro i _
      exact (hf.comp (continuous_partial i)).mul continuous_const
    exact isClosed_eq hl hr
  · intro p
    have hz : subst a (0 : MvPowerSeries σ K) = 0 :=
      (substAlgHom_apply ha 0).symm.trans (map_zero _)
    have ho : subst a (1 : MvPowerSeries σ K) = 1 :=
      (substAlgHom_apply ha 1).symm.trans (map_one _)
    induction p using MvPolynomial.induction_on with
    | C r => simp [hz]
    | add p q hp hq =>
      simp only [MvPolynomial.coe_add, subst_add ha, map_add, hp, hq, add_mul,
        Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hx : (∑ k, subst a (pderiv k (X i : MvPowerSeries σ K)) * pderiv j (a k)) =
          pderiv j (a i) := by
        rw [Finset.sum_eq_single i]
        · simp [ho]
        · intro b _ hbi
          rw [pderiv_X_of_ne (Ne.symm hbi), hz, zero_mul]
        · simp
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha,
        Derivation.leibniz, smul_eq_mul, hp, subst_add ha, add_mul,
        mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hx]
end Series

variable {n : ℕ}

@[expose] def diff (j : Vars n) (v : V n) : V n := fun i => pderiv j (v i)

/-- The derivative of a marked position is tangent to its own formal graph. -/
theorem Graph.normal_diff {G : Graph n} {p : V n} (h : G.Incident p) (j : Vars n) :
    G.normal p ⬝ᵥ diff j p = 0 := by
  have ht := congrArg (pderiv j) h.2
  rw [subst_partial (Graph.admissible h)] at ht
  unfold dotProduct
  rw [← Equiv.sum_comp G.axes, Fintype.sum_option]
  simp only [Graph.normal, Equiv.symm_apply_apply, diff, one_mul, ht, Graph.arg,
    map_sub, pderiv_C, sub_zero, neg_mul, Finset.sum_neg_distrib, add_neg_cancel]

end Ivrii.Formal
