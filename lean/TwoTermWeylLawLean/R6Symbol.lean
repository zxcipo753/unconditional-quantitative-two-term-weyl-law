module
public import TwoTermWeylLawLean.R6Tails

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

def density (h : BasisFor Ω D σ S) (φ : Func d) (c : Cut) (t : ℝ) (ξ : V d) :=
  power h φ ξ (finite_below h c t).toFinset

def flat (d : ℕ) (m t : ℝ) := (ball (0 : V d) (radius t)).indicator (fun _ => m)

/-- A signed projector estimate. For interior frequencies Parseval recovers
the missing modes above the cut. Exterior frequencies use the low set itself. -/
theorem symbol_bound (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Cut) (t : ℝ), 1 ≤ t → ∀ ξ : V d,
      |density h φ c t ξ - flat d (mass Ω φ) t ξ| ≤ C * kernel d (radius t) ‖ξ‖ := by
  obtain ⟨C,hC,hc⟩ := tails hΩ h hp hs
  refine ⟨C,hC,fun c t ht ξ => ?_⟩
  let L := (finite_below h c t).toFinset
  by_cases hi : ξ ∈ ball (0 : V d) (radius t)
  · rw [density,flat,indicator_of_mem hi,abs_of_nonpos (sub_nonpos.mpr (power_le hΩ h hp ξ L)),
      neg_sub]
    rw [mem_ball,dist_zero_right] at hi
    have hr : rho ξ ≤ t := by
      simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hi.le
        (by positivity : 0 ≤ 2*Real.pi)
    have ha : Tendsto (power h φ ξ) atTop (𝓝 (mass Ω φ)) := packet_sum hΩ h hp ξ
    refine le_of_tendsto (ha.sub_const (power h φ ξ L)) ?_
    filter_upwards [eventually_ge_atTop L] with I hI
    have hf := Finset.sum_sdiff (show L ⊆ I from hI)
      (f:=fun j => ‖locF (vec h j) φ ξ‖^2)
    change power h φ ξ (I \ L) + power h φ ξ L = power h φ ξ I at hf
    rw [← hf,add_sub_cancel_right]
    apply hc t ht
    intro j hj
    have hn := (Finset.mem_sdiff.mp hj).2
    refine Or.inr ⟨?_,hr⟩
    cases c <;> simp only [L,Set.Finite.mem_toFinset,below,mem_ofPred_eq,Cut.test] at hn <;> linarith
  rw [flat,indicator_of_notMem hi,sub_zero,abs_of_nonneg (show 0 ≤ density h φ c t ξ from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [mem_ball,dist_zero_right,not_lt] at hi
  have hr : t ≤ rho ξ := by
    simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ 2*Real.pi)
  apply hc t ht
  intro j hj
  refine Or.inl ⟨?_,hr⟩
  have hj' := (finite_below h c t).mem_toFinset.mp hj
  cases c <;> simp only [below,mem_ofPred_eq,Cut.test] at hj' <;> linarith

end Weyl.Packets
