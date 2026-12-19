module
public import TwoTermWeylLawLean.ConvexAnalyticChords
public import TwoTermWeylLawLean.R9Wavelength

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal

namespace Weyl.Tubes
variable {d : ℕ} {Ω : Set (V d)}

theorem collar_majorants (hΩ : Domain Ω) {ρ : ℝ} (hp : 0 < ρ)
    (h : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x) : ∃ M, Majorants Ω M := by
  let K := {x | |sd Ω x| ≤ ρ}
  have hc : IsCompact K := by
    obtain ⟨R,hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
    have hk : IsClosed K := isClosed_le (Collar.sd_cont Ω).abs continuous_const
    refine (isCompact_closedBall (0 : V d) (ρ+R)).of_isClosed_subset hk ?_
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Analytic.exists_frontier_dist_le_abs_sd hΩ x
    have hy' : y ∈ closedBall (0 : V d) R :=
      closure_minimal hR isClosed_closedBall (frontier_subset_closure hy)
    rw [mem_closedBall] at hy' ⊢
    refine (dist_triangle x y 0).trans (add_le_add ?_ hy')
    rw [dist_eq_norm]
    exact hxy.trans hx
  have hd (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j (sd Ω)) K :=
    fun x hx => ((h x hx).iteratedFDeriv_right (m:=0) (i:=j) (by simp)).continuousAt.continuousWithinAt
  choose B hb using fun j => hc.exists_bound_of_continuousOn (hd j)
  let N := fun j => ⌈B j⌉₊
  let M := fun k => max 2 ((Finset.range (k+1)).sup N)
  refine ⟨M,fun i j hij => max_le_max le_rfl (Finset.sup_mono
    (Finset.range_mono (Nat.succ_le_succ hij))),fun k => le_max_left _ _,ρ,hp,?_⟩
  intro x hx
  refine ⟨h x hx,fun k j hj I => ?_⟩
  have hN : N j ≤ M k := (Finset.le_sup (f:=N) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
  refine le_trans ?_ ((hb j x hx).trans ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr hN)))
  simpa [Jet.partialAt,axis] using (iteratedFDeriv ℝ j (sd Ω) x).le_opNorm
    (fun i => axis (I i))

theorem analytic_majorants (hΩ : Domain Ω) (ha : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    ∃ M, Majorants Ω M := by
  obtain ⟨ρ,_,hp,_,hc⟩ := Analytic.uniform_collar_deriv_bound hΩ ha 0
  exact collar_majorants hΩ hp fun x hx => (hc x hx).1

end Weyl.Tubes
