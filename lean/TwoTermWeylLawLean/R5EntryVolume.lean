module
public import TwoTermWeylLawLean.R5Weights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {T U : Operator Ω}

def gaps (R S : Spectrum d) (c : Cut) (q : ℝ) (n : ℕ) :=
  diagGap R S c ((n:ℝ)+q)

theorem entry_volume (hΩ : Domain Ω) {hS : Realization Ω D T S}
    {hR : Realization Ω D U R} {c : Cut} {q ε δ : ℝ} {n : ℕ}
    (hr : 0 < ((n+1:ℕ):ℝ)+q) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (h : traceClose hS hR c (((n+1:ℕ):ℝ)+q) δ) :
    ε * (dx Ω).real (entry (gaps R S c q) ε n) ≤ δ := by
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  let t := ((n+1:ℕ):ℝ)+q
  have hi : Integrable (gaps R S c q (n+1)) (dx Ω) :=
    ((hR.integrable c t).sub (hS.integrable c t)).div_const _
  have hh : (∫ x, |gaps R S c q (n+1) x| ∂dx Ω) ≤ δ := by
    simp only [gaps,diagGap,abs_div,abs_of_pos (pow_pos hr (d-1)),integral_div]
    exact (div_le_iff₀ (pow_pos hr _)).mpr (h.l1 hr.le hd)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) he)
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hi.abs ε).trans hh)
  exact fun _ hx => hx.2.le

theorem entry_vanishes (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hs : BasisFor Ω D 0 S) (hu : UnitWeights Ω D S) (hb : LocalBlocks Ω S)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, ∀ q : ℝ, t ≤ ((n+1:ℕ):ℝ)+q → ∀ e : ℝ, 0 ≤ e →
      e * (dx Ω).real (entry (gaps R S c q) e n) ≤ ε := by
  have hS := (constantOp_iff hD 0).mpr hs
  have hc := natural_count hs ((hu.positive hΩ hs hb).complex hΩ hs contDiff_const)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (trace_of_local hΩ hD hS hc ((localBlocks_iff hΩ hs).mp hb) ht hR c he)
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with t h h'
  intro n q hq e he'
  exact entry_volume hΩ (h'.trans_le hq) he' he.le (hM _ (h.trans hq))


end Weyl.Windows
