module
public import TwoTermWeylLawLean.R10GradientCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz
variable {w : V d → ℝ}

theorem interior_part (hΩ : Domain Ω) (hw : ContDiff ℝ ∞ w)
    (hz : ∀ y ∈ frontier Ω, w y = 0) {v : V d → ℝ} (hv : ContDiff ℝ ∞ v)
    {r : ℝ} (hr : 0 < r) (he : ∀ x, |w x| ≤ r → v x = w x) :
    ∃ u : V d → ℝ, ContDiff ℝ ∞ u ∧ tsupport u ⊆ Ω ∧
      ∀ x ∈ Ω, w x = u x + v x := by
  let U := Ω ∩ {x | r/2 < |w x|}
  let F := closure Ω ∩ {x | r ≤ |w x|}
  have ho : IsOpen U := hΩ.2.2.1.inter (isOpen_lt continuous_const hw.continuous.abs)
  have hc : IsClosed F := isClosed_closure.inter (isClosed_le continuous_const hw.continuous.abs)
  have hn (x) (hx : x ∈ closure Ω) (h : 0 < |w x|) : x ∈ Ω := by
    by_contra hh
    rw [hz x ⟨hx,fun ha => hh (interior_subset ha)⟩,abs_zero] at h
    exact lt_irrefl _ h
  have hh : F ⊆ U := fun x hx => ⟨hn x hx.1 (hr.trans_le hx.2),(half_lt_self hr).trans_le hx.2⟩
  obtain ⟨j,hj,_,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) ho hc hh
  refine ⟨j*(w-v),hj.mul (hw.sub hv),tsupport_mul_subset_left.trans ?_,?_⟩
  · rw [tsupport,hs]
    intro x hx
    have ha := closure_mono (show U ⊆ Ω from inter_subset_left) hx
    have hb : r/2 ≤ |w x| := closure_minimal (show U ⊆ {x | r/2 ≤ |w x|} from
      fun y h => (show r/2 < |w y| from h.2).le) (isClosed_le continuous_const hw.continuous.abs) hx
    exact hn x ha ((half_pos hr).trans_le hb)
  intro x hx
  rcases le_total |w x| r with ha|ha
  · simp [he x ha]
  simp [(h1 x).mp ⟨subset_closure hx,ha⟩]

theorem saturation :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, |x| ≤ 1 → g x = x) := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨fun x => b x*x,b.contDiff.mul contDiff_id,b.hasCompactSupport.mul_right,?_⟩
  intro x hx
  change b x*x = x
  rw [b.one_of_mem_closedBall,one_mul]
  rwa [mem_closedBall_zero_iff,Real.norm_eq_abs]


end Weyl.Fringe
