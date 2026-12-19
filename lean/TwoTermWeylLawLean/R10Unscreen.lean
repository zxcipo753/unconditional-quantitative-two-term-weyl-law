module
public import TwoTermWeylLawLean.R10Window
public import TwoTermWeylLawLean.R10Symbol

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz
variable {w k : V d → ℝ} {r L : ℝ}

theorem remainder (hΩ : Domain Ω) (h : BasisFor Ω D 0 S) (hk : Continuous k)
    (hn : ∀ x, 0 ≤ w x) (hw : Screen Ω k w r L) :
    (∫ ξ, Packets.density h (1-realCut w) .closed r ξ) ≤
      4*∑ i ∈ (finite_below h .closed r).toFinset, mass Ω (scaleField k (S.φ i)).f := by
  have hf : ContDiff ℝ ∞ (1-realCut w) := contDiff_const.sub (Complex.ofRealCLM.contDiff.comp hw.smooth)
  let I := (finite_below h .closed r).toFinset
  unfold Packets.density power
  rw [integral_finsetSum I (fun j _ => (packet_energy hΩ h hf j).1),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [(packet_energy hΩ h hf j).2.2]
  have hh := multiply_loss hΩ hk hn hw (h.1 j).1.1.1
  simp only [mass,Pi.mul_apply,norm_mul,mul_pow] at hh
  simp only [mass,scaleField,norm_mul,mul_pow]
  exact hh

theorem unscreen (hΩ : Domain Ω) (h : BasisFor Ω D 0 S) (hk : Continuous k)
    (hn : ∀ x, 0 ≤ w x) (hw : Screen Ω k w r L)
    (U : Set (V d)) (c : Cut) :
    (∫ ξ in U, Packets.density h 1 c r ξ) ≤
      2*(∫ ξ in U, Packets.density h (realCut w) .closed r ξ) +
      8*∑ i ∈ (finite_below h .closed r).toFinset, mass Ω (scaleField k (S.φ i)).f := by
  have hf : ContDiff ℝ ∞ (realCut w) := Complex.ofRealCLM.contDiff.comp hw.smooth
  have hg : ContDiff ℝ ∞ (1-realCut w) := contDiff_const.sub hf
  have hi := (density_energy hΩ h (φ:=1) contDiff_const c r).1
  have hj := (density_energy hΩ h hf .closed r).1
  have hl := (density_energy hΩ h hg .closed r).1
  have he (ξ) : Packets.density h 1 c r ξ ≤ 2*Packets.density h (realCut w) .closed r ξ +
      2*Packets.density h (1-realCut w) .closed r ξ := by
    refine le_trans ?_ (power_split hΩ h hf ξ (finite_below h .closed r).toFinset)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro j hj'
    have hh := (finite_below h c r).mem_toFinset.mp hj'
    apply (finite_below h .closed r).mem_toFinset.mpr
    cases c
    · exact hh
    exact (show S.μ j < r^2 from hh).le
  refine (integral_mono hi.restrict ((hj.restrict.const_mul 2).add
    (hl.restrict.const_mul 2)) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hj.restrict.const_mul 2) (hl.restrict.const_mul 2),
    integral_const_mul,integral_const_mul]
  have hh := (setIntegral_le_integral (s:=U) hl (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (remainder hΩ h hk hn hw)
  linarith only [hh]


end Weyl.Fringe
