module
public import TwoTermWeylLawLean.R10Window
public import TwoTermWeylLawLean.R10Crossing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz

theorem tail (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Set (V d)} {S : Spectrum d} (h : BasisFor Ω D 0 S)
      (t : ℝ), 1 ≤ t → ∀ ξ : V d, ∀ I : Finset ℕ,
      (∀ j ∈ I, (S.μ j ≤ t^2 ∧ t ≤ rho ξ) ∨ (t^2 ≤ S.μ j ∧ rho ξ ≤ t)) →
      power h 1 ξ I ≤ C / (1 + |‖ξ‖-radius t|) := by
  obtain ⟨A,hA,ha⟩ := profile hΩ
  obtain ⟨L,hL,hs⟩ := positive_screens Ω
  have hm : 0 ≤ mass Ω 1 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨mass Ω 1 + (72*d*L^2+8)*A,by positivity,?_⟩
  intro D S h t ht ξ I he
  let r := |rho ξ-t|
  have hp : 0 ≤ power h 1 ξ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl (distance_le ξ t)) hp).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add (power_le hΩ h (φ:=1) contDiff_const ξ I) ?_
  rcases (abs_nonneg (rho ξ-t)).eq_or_lt with hh | hh
  · rw [← hh,zero_mul]; positivity
  have hr : 0 < r := hh
  obtain ⟨k,hk,hkn,hkz,hks,hki⟩ := ha r hr
  obtain ⟨w,hn,hw⟩ := hs r k hr hk hkn hkz hks
  have hf : ContDiff ℝ ∞ (realCut w) := Complex.ofRealCLM.contDiff.comp hw.smooth
  have hf' : ContDiff ℝ ∞ (1-realCut w) := contDiff_const.sub hf
  have h₁ := (crossing_mass hΩ h hf (fun y hy => by simp [realCut,hw.zero y hy])
    ξ I ht he).trans (mul_le_mul_of_nonneg_left ((window_cost hΩ hk.continuous hw).trans
      (mul_le_mul_of_nonneg_left hki (by positivity))) (by norm_num))
  have h₂ : r * power h (realCut w) ξ I ≤ 36*d*L^2*A := by
    apply le_of_mul_le_mul_left _ hr
    rw [← mul_assoc,← sq]
    refine h₁.trans_eq ?_
    field_simp
  have := finite_dx hΩ.2.2.2.1
  have hl := multiply_loss hΩ hk.continuous hn hw (f:=1) (memLp_const (1:ℂ))
  rw [mul_one,mul_one,show mass Ω (realCut k) = ∫ x, k x^2 ∂dx Ω by
    simp [mass,realCut,sq_abs]] at hl
  have h₃ : r * power h (1-realCut w) ξ I ≤ 4*A := by
    refine (mul_le_mul_of_nonneg_left ((power_le hΩ h hf' ξ I).trans
      (hl.trans (mul_le_mul_of_nonneg_left hki (by norm_num)))) hr.le).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left (power_split hΩ h hf ξ I) hr.le).trans ?_
  linarith only [h₂,h₃]


end Weyl.Fringe
