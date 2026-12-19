module
public import TwoTermWeylLawLean.WindowInterior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}

open Boundary Dirichlet

def RealTests (Ω D : Set (V d)) (S : Spectrum d) (w : V d → ℝ) :=
  twoTerms d (bulkTest Ω S w) (a d * (∫ x, w x ∂dx Ω))
    (b d * ((∫ x in frontier Ω \ D, w x ∂area Ω) - ∫ x in D, w x ∂area Ω))

def PositiveWeights (Ω D : Set (V d)) (S : Spectrum d) :=
  ∀ w : V d → ℝ, ContDiff ℝ ∞ w → (∀ x ∈ closure Ω, 0 ≤ w x) →
    Means d (bulkTest Ω S w) (a d * (∫ x, w x ∂dx Ω))
      (b d * ((∫ x in frontier Ω \ D, w x ∂area Ω) - ∫ x in D, w x ∂area Ω))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem wall_int (hΩ : Domain Ω) {w : V d → E} (hw : Continuous w) :
    Integrable w (area Ω) := by
  have := area_finite hΩ
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hw.continuousOn
  exact Integrable.mono' (integrable_const C) hw.aestronglyMeasurable
    ((wall_ae Ω).mono fun x hx => hC x hx.1)

theorem bulk_int (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {w : V d → E} (hw : Continuous w) (r : ℝ) :
    Integrable (fun x => diagonal S .closed r x • w x) (dx Ω) := by
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hw.continuousOn
  have hi := diag_integrable hS r
  refine (hi.norm.mul_const C).mono' (hi.aestronglyMeasurable.smul hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x (subset_closure hx)) (norm_nonneg _)

theorem real_int (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) {w : V d → ℝ}
    (hw : Continuous w) (r : ℝ) :
    Integrable (fun x => w x * diagonal S .closed r x) (dx Ω) := by
  simpa only [smul_eq_mul,mul_comm] using bulk_int hΩ hS hw r

theorem bulk_mono (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) {w : V d → ℝ}
    (hw : Continuous w) (hp : ∀ x ∈ closure Ω, 0 ≤ w x) :
    MonotoneOn (bulkTest Ω S w) (Ioi 0) := by
  intro r hr t ht hrt
  apply integral_mono_ae (real_int hΩ hS hw r) (real_int hΩ hS hw t)
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  exact mul_le_mul_of_nonneg_left (mono_cut (ordered_diagonal hS x) .closed hr ht hrt)
    (hp x (subset_closure hx))

theorem PositiveWeights.signed (h : PositiveWeights Ω D S)
    (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) {w : V d → ℝ} (hw : ContDiff ℝ ∞ w) :
    RealTests Ω D S w := by
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hw.continuous.continuousOn
  let g := fun _ : V d => |C|
  have hg : ContDiff ℝ ∞ g := contDiff_const
  have hf : ContDiff ℝ ∞ (w+g) := hw.add hg
  have hp (x) (_ : x ∈ closure Ω) : 0 ≤ g x := abs_nonneg _
  have hq (x) (hx : x ∈ closure Ω) : 0 ≤ (w+g) x := by
    change 0 ≤ w x + |C|
    have hl := hC x hx
    rw [Real.norm_eq_abs] at hl
    linarith [neg_le_abs (w x),le_abs_self C]
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have h₁ := (means_iff hd (bulk_mono hΩ hS hf.continuous hq)).mp (h _ hf hq)
  have h₂ := (means_iff hd (bulk_mono hΩ hS hg.continuous hp)).mp (h _ hg hp)
  have hi : Integrable w (dx Ω) := (hw.continuous.continuousOn.integrableOn_compact
    hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  have := finite_dx hΩ.2.2.2.1
  have hj : Integrable g (dx Ω) := integrable_const _
  have ha := wall_int hΩ hw.continuous
  have hb := wall_int hΩ hg.continuous
  refine IsLittleO.congr' (h₁.sub h₂) (Eventually.of_forall fun r => ?_) (EventuallyEq.refl ..)
  simp only [bulkTest,Pi.add_apply,add_mul,integral_add hi hj,
    integral_add ha.restrict hb.restrict,
    integral_add (real_int hΩ hS hw.continuous r) (real_int hΩ hS hg.continuous r)]
  ring

end Weyl.Windows
