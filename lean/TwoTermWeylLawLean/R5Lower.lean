module
public import TwoTermWeylLawLean.WindowMixed

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

/-- A sequential lower bound, also useful before boundedness is known. -/
def Lower (f : ℕ → ℝ) (c : ℝ) := ∀ b < c, ∀ᶠ n in atTop, b < f n

theorem lower_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (f n) μ)
    (hn : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hg : Integrable g μ) (hl : ∀ᵐ x ∂μ, Lower (fun n => f n x) (g x)) :
    Lower (fun n => ∫ x, f n x ∂μ) (∫ x, g x ∂μ) := by
  let F := fun n x => min (f n x) (g x)
  have ht : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|)
      (hi.mono fun n h => (h.inf hg).aestronglyMeasurable) ?_ hg.abs ?_
    · filter_upwards [hn] with n h
      filter_upwards [h] with x hx
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hx) (neg_abs_le _),
        (min_le_right _ _).trans (le_abs_self _)⟩
    filter_upwards [hl] with x hx
    apply tendsto_order.mpr
    exact ⟨fun b hb => (hx b hb).mono fun _ h => lt_min h hb,
      fun _ hb => Eventually.of_forall fun _ => (min_le_right _ _).trans_lt hb⟩
  intro b hb
  filter_upwards [hi,ht.eventually (lt_mem_nhds hb)] with n h h'
  exact h'.trans_le (integral_mono (h.inf hg) h (fun _ => min_le_left _ _))

theorem lower_shell (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    (hl : LocalBlocks Ω S) {w : V d → ℝ} (hw : Continuous w)
    (hp : ∀ x ∈ closure Ω, 0 ≤ w x) {p q : ℝ} (hpq : p ≤ q) :
    Lower (fun n => sample d (bulkTest Ω S w) (a d * ∫ x, w x ∂dx Ω) n q -
      sample d (bulkTest Ω S w) (a d * ∫ x, w x ∂dx Ω) n p)
      ((a d * ∫ x, w x ∂dx Ω) * (d*(q-p))) := by
  let F := fun (n : ℕ) (x : V d) =>
    (w x * diagonal S .closed (n+q) x - w x * diagonal S .closed (n+p) x)/(n:ℝ)^(d-1)
  let g := fun x => w x * (a d * (d*(q-p)))
  have hi : Integrable w (dx Ω) := (hw.continuousOn.integrableOn_compact
    hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  have hg : Integrable g (dx Ω) := hi.mul_const _
  have hf (n) : Integrable (F n) (dx Ω) :=
    ((real_int hΩ hS hw _).sub (real_int hΩ hS hw _)).div_const _
  have hn : ∀ᶠ n in atTop, ∀ᵐ x ∂dx Ω, 0 ≤ F n x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-p))]
      with n h
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (mono_cut (ordered_diagonal hS x) .closed (show 0 < (n:ℝ)+p by linarith)
        (show 0 < (n:ℝ)+q by linarith) (by linarith)) (hp x (subset_closure hx)))) (by positivity)
  have hh : ∀ᵐ x ∂dx Ω, Lower (fun n => F n x) (g x) := by
    filter_upwards [(localBlocks_iff hΩ hS).mp hl] with x hx
    have he : twoTerms d (fun t => diagonal S .closed t x) (a d) 0 := by
      simpa only [twoTerms,LocalLaw,zero_mul,sub_zero] using hx
    have hd : 1 ≤ d := le_trans (by decide) hΩ.1
    have ht : Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
      unfold g
      rw [show a d * (d*(q-p)) = a d * (d*q) - a d * (d*p) by ring]
      refine ((((he.translate hd q).sub (he.translate hd p)).const_mul (w x)).comp
        tendsto_natCast_atTop_atTop).congr fun n => ?_
      simp only [F,Function.comp_apply]
      ring
    exact fun _ hb => ht.eventually (lt_mem_nhds hb)
  have h := lower_integral (Eventually.of_forall hf) hn hg hh
  simp only [F,g,integral_div,integral_sub (real_int hΩ hS hw _) (real_int hΩ hS hw _),
    integral_mul_const] at h
  simp only [sample,← sub_div,sub_sub_sub_cancel_right,bulkTest]
  convert h using 1
  ring


end Weyl.Windows
