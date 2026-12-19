module
public import TwoTermWeylLawLean.R6Blend

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

variable {I : Finset ℕ} {w : V d → ℝ}

theorem blend_smooth (ho : IsOpen Ω) (h : BasisFor Ω D σ S)
    (z : Coefs I) (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) :
    ContDiff ℝ ∞ (trial S I w z) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · have hb : ContDiffAt ℝ ∞ (blend S I z) x := by
      rw [show blend S I z = fun y => ∑ i : I, z i * (S.φ i).f y from funext (blend_eval S z)]
      exact ContDiffAt.sum fun i _ => contDiffAt_const.mul
        ((h.1 i).2.1.contDiffAt (ho.mem_nhds hx))
    exact (Complex.ofRealCLM.contDiff.comp hw).contDiffAt.mul hb
  refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_tsupport w |>.isOpen_compl.mem_nhds (show x ∉ tsupport w from
    mt (@hs x) hx)] with y hy
  simp [trial_eval,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport w from hy)]

theorem clamped_trial (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (z : Coefs I) (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (m : ℕ) :
    clamped Ω m (trial S I w z) := by
  refine ⟨blend_smooth hΩ.2.2.1 h z hw hs,fun y hy j _ J => ?_⟩
  have hn : y ∉ tsupport w := mt (@hs y) (outside_frontier hΩ.2.2.1 hy)
  have he : trial S I w z =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hn] with x hx
    simp [trial_eval,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport w from hx)]
  rw [coordJet,(he.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  simp

theorem blend_transform (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (z : Coefs I) (hw : ContDiff ℝ ∞ w) (ξ : V d) :
    transform Ω (trial S I w z) ξ =
      ∑ i : I, z i * locF (vec h i) (fun x => (w x : ℂ)) ξ := by
  let a := fun x => (w x : ℂ)
  have hp : MemLp (a * phase ξ) 2 (dx Ω) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
    ((Complex.continuous_ofReal.comp hw.continuous).mul (phase_smooth ξ).continuous)
  rw [transform_eq hΩ.2.2.1]
  simp only [locF,act,← integral_const_mul]
  have hi (i : I) : Integrable (fun x => z i * (vec h i x * (a * phase ξ) x)) (dx Ω) :=
    ((Lp.memLp (vec h i)).integrable_mul hp).const_mul (z i)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i : I => vec_ae h i)] with x hx
  rw [trial_eval,blend_eval,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i,Pi.mul_apply]
  unfold a
  ring

theorem blend_estimate (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (z : Coefs I) (hz : ‖z‖ = 1) (hw : ContDiff ℝ ∞ w) (ξ : V d) :
    ‖transform Ω (trial S I w z) ξ‖^2 ≤ power h (fun x => (w x : ℂ)) ξ I := by
  rw [blend_transform hΩ h z hw]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [← PiLp.norm_sq_eq_of_L2 _ z,hz,one_pow,one_mul,power,← Finset.sum_coe_sort I]

end Weyl.Packets
