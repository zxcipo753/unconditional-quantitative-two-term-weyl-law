module
public import TwoTermWeylLawLean.R7CrossSquare
public import TwoTermWeylLawLean.R7DualBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem defect_neg (h : BasisFor Ω D σ S) (c : Cut) (t : ℝ) (ξ : V d) :
    defect h (-φ) c t ξ = defect h φ c t ξ := by
  simp [defect,density,power,locF,act,integral_neg,mass]

theorem dual_multiplier (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) {g : ℝ → V d → ℝ} (hg : Moderate g) :
    DualBound Ω (fun ψ c t ξ => g t ξ * (defect h (ψ+φ) c t ξ - defect h (ψ-φ) c t ξ)) := by
  obtain ⟨C,hC,hc⟩ := cross_square hΩ h hp hs
  obtain ⟨hcont,B,hB,hb⟩ := hg
  refine ⟨4*B*C*|shellConstant d|,by positivity,fun ψ hq c t ht => ?_⟩
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨hi,he⟩ := radial hd (radius_le ht) ht
  let M := 4*B*C*√(mass Ω ψ)*t
  have hM : 0 ≤ M := by unfold M; positivity
  let F := fun ξ => g t ξ * (defect h (ψ+φ) c t ξ - defect h (ψ-φ) c t ξ)
  have hm (ξ : V d) : |F ξ| ≤ M * kernel d (radius t) ‖ξ‖ := by
    unfold F
    rw [abs_mul,add_comm ψ,← neg_sub φ ψ,defect_neg]
    refine (mul_le_mul (hb t ht ξ) (hc ψ hq c t ht ξ) (abs_nonneg _) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (kernel_cancel (radius t) ‖ξ‖ d) hM)
    unfold M
    ring
  have hj := hi.const_mul M
  have hk := (defect_energy (φ:=ψ+φ) hΩ h (hq.add hp) c ht).1.sub
    (defect_energy (φ:=ψ-φ) hΩ h (hq.sub hp) c ht).1
  have hf : Integrable F :=
    hj.mono' ((hcont t).aestronglyMeasurable.mul hk.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hm ξ)
  refine ⟨hf,abs_integral_le_integral_abs.trans ((integral_mono hf.abs hj hm).trans ?_)⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he hM).trans ?_
  have hz : t^d = t^(d-1)*t := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [hz]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _)
    (by positivity : 0 ≤ t^(d-1))) hM).trans_eq ?_
  unfold M
  ring

end Weyl.Packets
