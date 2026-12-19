module
public import TwoTermWeylLawLean.R6Localized

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


theorem exhaust (hΩ : Domain Ω) :
    ∃ w : ℕ → V d → ℝ, (∀ n, ContDiff ℝ ∞ (w n) ∧ tsupport (w n) ⊆ Ω) ∧
      ∀ x ∈ Ω, ∃ n, w n x = 1 := by
  obtain ⟨f,hf,hb,hs,_⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) hΩ.2.2.1
    isClosed_empty (empty_subset _)
  have ex (n : ℕ) : ∃ w : V d → ℝ, ContDiff ℝ ∞ w ∧ tsupport w ⊆ Ω ∧
      ∀ x, 2 ≤ (n:ℝ)*f x → w x = 1 := by
    have hc : Continuous (fun x => (n:ℝ)*f x) := continuous_const.mul hf.continuous
    obtain ⟨w,hw,_,hw',he⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
      (isOpen_lt (continuous_const (y:=(1:ℝ))) hc)
      (isClosed_le (continuous_const (y:=(2:ℝ))) hc)
      (fun _ hx => lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hx)
    refine ⟨w,hw,?_,fun x => (he x).mp⟩
    rw [tsupport,hw']
    refine (closure_minimal (fun x hx => (show 1 < (n:ℝ)*f x from hx).le)
      (isClosed_le continuous_const hc)).trans ?_
    intro x hx
    rw [← hs,Function.mem_support]
    intro hz
    exact one_ne_zero (le_antisymm (show (1:ℝ) ≤ 0 by simpa only [hz,mul_zero] using
      (show 1 ≤ (n:ℝ)*f x from hx)) zero_le_one)
  choose w hw hs' he using ex
  refine ⟨w,fun n => ⟨hw n,hs' n⟩,fun x hx => ?_⟩
  have hp : 0 < f x := lt_of_le_of_ne (hb (mem_range_self x)).1 (Ne.symm
    (Function.mem_support.mp (hs.symm ▸ hx)))
  obtain ⟨n,hn⟩ := exists_nat_gt (2/f x)
  exact ⟨n,he n x ((div_lt_iff₀ hp).mp hn).le⟩

end Weyl.Packets
