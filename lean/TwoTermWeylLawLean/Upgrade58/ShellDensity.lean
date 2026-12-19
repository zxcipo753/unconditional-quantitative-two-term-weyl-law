module
public import TwoTermWeylLawLean.Upgrade58.BandTests
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem l1_of_mass {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℝ → X → ℝ} {A : ℝ} (hi : ∀ r, Integrable (f r) μ)
    (hn : ∀ᶠ r in atTop, ∀ x, 0 ≤ f r x)
    (hp : ∀ᵐ x ∂μ, Tendsto (fun r => f r x) atTop (𝓝 A))
    (hm : Tendsto (fun r => ∫ x, f r x ∂μ) atTop (𝓝 (∫ _ : X, A ∂μ))) :
    Tendsto (fun r => ∫ x, |f r x - A| ∂μ) atTop (𝓝 0) := by
  have imin (r) : Integrable (fun x => min (f r x) A) μ :=
    (hi r).inf (integrable_const A)
  have hmin : Tendsto (fun r => ∫ x, min (f r x) A ∂μ) atTop (𝓝 (∫ _ : X, A ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |A|)
      (Eventually.of_forall fun r => (imin r).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [hn] with r hr
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨le_min ((neg_nonpos.mpr (abs_nonneg A)).trans (hr x)) (neg_abs_le _),
          (min_le_right _ _).trans (le_abs_self A)⟩
    · filter_upwards [hp] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := A))
  have h := (hm.add_const (∫ _ : X, A ∂μ)).sub (hmin.const_mul 2)
  rw [show (∫ _ : X, A ∂μ) + (∫ _ : X, A ∂μ) - 2 * (∫ _ : X, A ∂μ) = 0 by ring] at h
  refine h.congr fun r => ?_
  have ia : Integrable (fun x => f r x + A) μ := (hi r).add (integrable_const A)
  have ib : Integrable (fun x => 2*min (f r x) A) μ := (imin r).const_mul _
  rw [← integral_add (hi r) (integrable_const _),← integral_const_mul,
    ← integral_sub ia ib]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rcases le_total (f r x) A with hh|hh
    · rw [min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]; ring
    · rw [min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]; ring

def density (S : Spectrum d) (s r : ℝ) (x : V d) :=
  (diagonal S .closed (r+s) x - diagonal S .closed (r-s) x) / r^(d-1)

theorem diag_integrable {σ : V d → ℝ} (hs : BasisFor Ω D σ S) (r : ℝ) :
    Integrable (diagonal S .closed r) (dx Ω) := by
  rw [show diagonal S .closed r = fun x =>
    ∑ j ∈ (finite_below hs .closed r).toFinset, ‖(S.φ j).f x‖^2 from
      funext fun x => diagonal_finite .closed r x (finite_below hs .closed r)]
  exact integrable_finsetSum _ fun i _ => (hs.1 i).1.1.1.norm.integrable_sq

theorem density_integrable {σ : V d → ℝ} (hs : BasisFor Ω D σ S) (s r : ℝ) :
    Integrable (density S s r) (dx Ω) :=
  ((diag_integrable hs (r+s)).sub (diag_integrable hs (r-s))).div_const _

theorem shell_l1 (hΩ : Domain Ω) {σ : V d → ℝ} (hs : BasisFor Ω D σ S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x) {s : ℝ} (hp : 0 < s) :
    Tendsto (fun r => ∫ x, |density S s r x - a d * (2*d*s)| ∂dx Ω) atTop (𝓝 0) := by
  have := finite_dx hΩ.2.2.2.1
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  refine l1_of_mass (density_integrable hs s) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop s] with r hr
    intro x
    have hr' := hp.trans_le hr
    apply div_nonneg _ (by positivity)
    rw [diagonal_finite .closed _ _ (finite_below hs _ _),
      diagonal_finite .closed _ _ (finite_below hs _ _)]
    apply sub_nonneg.mpr
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro i hi
    simp only [Set.Finite.mem_toFinset,below,mem_ofPred_eq,Cut.test] at hi ⊢
    exact hi.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  · filter_upwards [hl] with x hx
    have h : twoTerms d (fun r => diagonal S .closed r x) (a d) 0 := by
      simpa only [LocalLaw,twoTerms,zero_mul,sub_zero] using hx
    exact h.band hd s
  · rw [integral_const,smul_eq_mul,show (dx Ω).real univ = vol Ω by
      simp [dx,vol,measureReal_def],show vol Ω * (a d * (2*d*s)) =
        a d * vol Ω * (2*d*s) by ring]
    refine ((twoTerms.counting hc).band hd s).congr fun r => ?_
    unfold density
    rw [integral_div,integral_sub (diag_integrable hs _) (diag_integrable hs _),
      trace_count hs,trace_count hs]

end Weyl.Upgrade58.NonlocalRobinTraceNorm

