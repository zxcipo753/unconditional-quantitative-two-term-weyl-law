module
public import TwoTermWeylLawLean.R8Matched
public import TwoTermWeylLawLean.R8Variational

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {J : H →L[ℂ] X} {A : H →L[ℂ] H} {s : ℕ → ℝ} {u : ℕ → H}
    {a E b : ℝ} {I : Finset ℕ}

omit [CompleteSpace X] in
theorem match_energy (h : Decomposition J A (fun i => s i + a) u)
    (I : Finset ℕ) (E b : ℝ) (y : H) :
    let x := residual J s u I E b y
    let p := matched J s u I E b y
    ⟪x,A p⟫.re - (b+a)*⟪J x,J p⟫.re =
      ∑ i ∈ I, (E-s i)*‖⟪J (u i),J x⟫‖^2 := by
  intro x p
  have he : ⟪x,A p⟫ - ((b+a:ℝ):ℂ)*⟪J x,J p⟫ =
      ((∑ i ∈ I, (E-s i)*‖⟪J (u i),J x⟫‖^2:ℝ):ℂ) := by
    unfold p matched
    simp only [map_sum,map_smul,inner_sum,inner_smul_right,h.eigen,Finset.mul_sum,
      ← Finset.sum_sub_distrib,Complex.ofReal_sum,Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc := residual_coeff h I E b y i hi
    change ⟪J (u i),J x⟫ = _ at hc
    rw [← inner_conj_symm (J x) (J (u i)),hc]
    exact min_identity (a:=a) b E (s i) _
  simpa only [Complex.sub_re,Complex.ofReal_re,Complex.re_ofReal_mul] using congrArg Complex.re he

omit [CompleteSpace X] in
theorem residual_energy (h : Decomposition J A (fun i => s i + a) u)
    (I : Finset ℕ) (E : ℝ) (y : H) (b : ℝ) :
    let x := residual J s u I E b y
    (E-b)*(⟪x,A y⟫.re - (b+a)*⟪J x,J y⟫.re) - ⟪x,A x⟫.re + (b+a)*‖J x‖^2 =
      ∑ i ∈ I, (E-s i)*‖⟪J (u i),J x⟫‖^2 := by
  intro x
  rw [← match_energy h I E b y]
  have hx : matched J s u I E b y = ((E-b:ℝ):ℂ) • y - x := by
    unfold x residual
    rw [sub_sub_cancel]
  change _ = ⟪x,A (matched J s u I E b y)⟫.re - (b+a)*⟪J x,J (matched J s u I E b y)⟫.re
  have hj : ⟪J x,J x⟫ = ((‖J x‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    rfl
  rw [hx,map_sub,map_sub,map_smul,map_smul,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_right,hj]
  simp only [Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]
  ring

end Weyl.Riesz
