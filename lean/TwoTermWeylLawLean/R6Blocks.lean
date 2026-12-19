module
public import TwoTermWeylLawLean.R6Offsets
public import TwoTermWeylLawLean.R6Spans

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {r : ℕ → ℝ} {R : Spectrum d}

theorem ae_offsets (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hr : Summable fun n => (r n)^2) :
    ∀ᵐ x ∂dx Ω, vanishes d r (sectionDiag S x) := by
  filter_upwards [offset hΩ h hr (-1),offset hΩ h hr 2] with x hx hy s hs
  simp only [mem_insert_iff,mem_singleton_iff] at hs
  rcases hs with rfl|rfl
  · exact hx
  exact hy

theorem weighted_gap (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    {τ : V d → ℝ} (hR : BasisFor Ω D τ R)
    (hn : ∀ n, 0 ≤ r n) (hr : Summable fun n => (r n)^2) :
    ∀ᵐ x ∂dx Ω, Tendsto (fun n => r n * spanGap R S n x) atTop (𝓝 0) := by
  filter_upwards [ae_offsets hΩ h hr,ae_offsets hΩ hR hr] with x hx hy
  exact span_zero (mono_cut (ordered_diagonal hR x) .closed)
    (mono_cut (ordered_diagonal h x) .closed) hn hy hx

theorem weighted_blocks (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hn : ∀ n, 0 < r n) (hr : Summable fun n => (r n)^2) :
    Blocks (dx Ω) Ω (fun n x => r n * bulkError S n x) 0 := by
  have := finite_dx hΩ.2.2.2.1
  apply blocks_of_limit
  · intro n q
    simpa only [sub_zero,abs_mul,abs_of_pos (hn n),div_lt_iff₀' (hn n)] using
      bulk_error_meas hΩ h n (q/r n)
  have hp : twoTerms d (principal d) (a d) 0 := by
    simp only [twoTerms,Windows.principal,sub_self,zero_mul]
    exact isLittleO_zero _ _
  have hv : vanishes d r (principal d) := by
    intro s hs
    norm_num at hs
    have hh := samples (le_trans (by decide) hΩ.1) hp
    rcases hs with rfl|rfl
    · simpa only [Rat.cast_neg,Rat.cast_one,zero_mul] using (zero_of_squares hr).mul (hh (-1))
    simpa only [Rat.cast_ofNat,zero_mul] using (zero_of_squares hr).mul (hh 2)
  filter_upwards [ae_offsets hΩ h hr] with x hx
  exact span_zero (mono_cut (ordered_diagonal h x) .closed) (principal_mono d)
    (fun n => (hn n).le) hx hv

end Weyl.Packets
