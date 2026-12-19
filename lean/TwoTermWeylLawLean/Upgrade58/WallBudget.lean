module
public import TwoTermWeylLawLean.Upgrade58.EnergyBudget
public import TwoTermWeylLawLean.Upgrade58.CumulativeMass
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem wall_budget (hΩ : Domain Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ {D : Set (V d)} {μ r : ℝ} {u : Field d}
      (hu : ScalarMode Ω D 0 μ u), 1 ≤ r → μ ≤ r^2 →
      ∀ {k : V d → ℝ}, ContDiff ℝ ∞ k → (∀ x, 0 ≤ k x) →
        (∀ y ∈ frontier Ω, 1 ≤ k y) → (∀ i x, |slope k i x| ≤ r*k x) →
        ‖traceY hu.1.1‖^2 ≤ B*r*mass Ω (scaleField k u).f := by
  obtain ⟨C,hC,h⟩ := trace_bound hΩ
  refine ⟨C*(2+d*(1:ℝ)^2+1),by positivity,?_⟩
  intro D μ r u hu hr hμ k hk hn hb hs
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hv := (scaled hΩ hk hu.1).1
  have he := energy_budget hΩ hu hr hμ hk.continuous hk
    (fun x => (abs_of_nonneg (hn x)).le) (L:=1) (by simpa using hs)
  have hh := h ⟨_,mem_traceGraph hΩ hv⟩ r hr
  change ‖traceY hv‖^2 ≤ C * (‖liftData hv‖^2/r + r*‖liftData hv none‖^2) at hh
  have hm : ‖liftData hv none‖^2 = mass Ω (scaleField k u).f :=
    Clamped.mass_eq hv.1.coeFn_toLp
  rw [hm] at hh
  have hw : ‖traceY hu.1.1‖^2 ≤ ‖traceY hv‖^2 := by
    rw [← L2_sq,← L2_sq]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq ?_
    filter_upwards [wall_ae Ω,hu.1.1.2.1.coeFn_toLp,hv.2.1.coeFn_toLp] with y hy h₁ h₂
    change ‖traceY hu.1.1 y‖^2 ≤ ‖traceY hv y‖^2
    unfold traceY
    rw [h₁,h₂]
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖u.tr y‖ ≤ ‖(k y : ℂ)*u.tr y‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn y)]
    exact le_mul_of_one_le_left (norm_nonneg _) (hb y hy)
  refine ((hw.trans hh).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right he hp.le) _) hC.le)).trans_eq ?_
  field_simp

end Weyl.Upgrade58.NonlocalRobinTraceNorm

