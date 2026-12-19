module
public import TwoTermWeylLawLean.R10Kernel
public import TwoTermWeylLawLean.R10Adaptive
public import TwoTermWeylLawLean.R10Polar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


theorem cross_kernel (hΩ : Domain Ω) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {D : Set (V d)} {S : Spectrum d} (h : BasisFor Ω D 0 S)
      {φ : Func d}, ContDiff ℝ ∞ φ → (∀ y ∈ frontier Ω, φ y = 0) →
      mass Ω φ ≤ 1 → (∑ i, mass Ω (partialAt i φ)) ≤ B →
      ∀ (c : Cut) (t : ℝ), 1 ≤ t → ∀ ξ : V d,
        |defect h (φ+1) c t ξ - defect h (φ-1) c t ξ| ≤
          clipped A (4*(Real.sqrt (mass Ω φ)*Real.sqrt (mass Ω 1))) (‖ξ‖-radius t) := by
  obtain ⟨C,hC,hc⟩ := tail hΩ
  let K := 2+72*B
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨4*(Real.sqrt K*Real.sqrt C),by positivity,?_⟩
  intro D S h φ hp hz hm he c t ht ξ
  refine defect_of_cross hΩ h hp contDiff_const c t ξ fun I hi => ?_
  refine (cross_both hΩ h hp (ψ:=1) contDiff_const ξ I).trans (le_min ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.sqrt_le_sqrt (power_le hΩ h hp ξ I))
      (Real.sqrt_le_sqrt (power_le hΩ h (φ:=1) contDiff_const ξ I))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  let x := ‖ξ‖-radius t
  have hn : 0 ≤ power h φ ξ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ho : 0 ≤ power h 1 ξ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : power h φ ξ I ≤ K/(1+|x|)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    have hl : (1+|x|)^2 ≤ 2+2*|rho ξ-t|^2 := by
      have hh : |x| ≤ |rho ξ-t| := distance_le ξ t
      nlinarith [abs_nonneg x,sq_nonneg (1-|rho ξ-t|)]
    refine (mul_le_mul_of_nonneg_right hl hn).trans ?_
    unfold K
    linarith only [(power_le hΩ h hp ξ I).trans hm,crossing_mass hΩ h hp hz ξ I ht hi,he]
  have h₂ : power h 1 ξ I ≤ C/(1+|x|) := hc h t ht ξ I hi
  apply le_of_sq_le_sq _ (by unfold major; positivity)
  simp only [mul_pow,Real.sq_sqrt hn,Real.sq_sqrt ho,Real.sq_sqrt hK,Real.sq_sqrt hC,major_sq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ ho (by positivity))
    (sq_nonneg (4:ℝ))).trans_eq ?_
  unfold x
  simp only [div_eq_mul_inv,← inv_pow]
  ring


end Weyl.Fringe
