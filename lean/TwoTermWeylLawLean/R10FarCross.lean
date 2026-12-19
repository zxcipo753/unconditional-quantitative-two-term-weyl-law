module
public import TwoTermWeylLawLean.R10ZeroTail
public import TwoTermWeylLawLean.R10Far
public import TwoTermWeylLawLean.R10Cross

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz

def polarized (h : BasisFor Ω D 0 S) (φ : Func d) (t : ℝ) (ξ : V d) :=
  defect h (φ+1) .closed t ξ - defect h (φ-1) .closed t ξ

theorem polar_int (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hp : ContDiff ℝ ∞ φ) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (polarized h φ t) :=
  (defect_energy hΩ h (φ:=φ+1) (hp.add contDiff_const) .closed ht).1.sub
    (defect_energy hΩ h (φ:=φ-1) (hp.sub contDiff_const) .closed ht).1

theorem cross_outside (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hp : ContDiff ℝ ∞ φ) {t : ℝ} (ht : 1 ≤ t) {ε : ℝ} (he : 0 < ε) :
    (∫ ξ in outside d t, |polarized h φ t ξ|) ≤
      (4/ε)*(∫ ξ in outside d t, Packets.density h φ .closed t ξ) +
      ε*(∫ ξ in outside d t, |defect h 1 .closed t ξ|) := by
  have hi := (density_energy hΩ h hp .closed t).1
  have hj := (defect_energy hΩ h (φ:=1) contDiff_const .closed ht).1.abs
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (hi.restrict.const_mul _) (hj.restrict.const_mul _)]
  refine integral_mono_ae (polar_int hΩ h hp ht).abs.restrict
    ((hi.restrict.const_mul _).add (hj.restrict.const_mul _)) ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (outside d t) from
    measurableSet_ball.compl)] with ξ hξ
  have hx : ξ ∉ ball (0 : V d) (radius t) := by
    rw [mem_ball_zero_iff,not_lt]
    rw [outside,mem_compl_iff,mem_ball_zero_iff,not_lt] at hξ
    have ht' : 0 ≤ t := by linarith
    linarith [show 0 ≤ radius t by unfold radius; positivity]
  simp only [polarized,defect,flat,indicator_of_notMem hx,sub_zero]
  let X := Packets.density h φ .closed t ξ
  let Y := Packets.density h 1 .closed t ξ
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (cross_both hΩ h hp (ψ:=1) contDiff_const ξ (finite_below h .closed t).toFinset).trans ?_
  change 4*(√X*√Y) ≤ 4/ε*X+ε*|Y|
  rw [abs_of_nonneg hY]
  have hh := sq_nonneg (2*√X-ε*√Y)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hX,Real.sq_sqrt hY] at hh
  field_simp
  linarith



theorem far_small (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S)
    {w : V d → ℝ} (hw : ContDiff ℝ ∞ w) (hz : ∀ y ∈ frontier Ω, w y = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, (∫ ξ in outside d t, |polarized h (realCut w) t ξ|) ≤ δ*t^(d-1) := by
  obtain ⟨A,hA,ha⟩ := zero_tail hΩ hD h hw hz
  obtain ⟨B,hB,hb⟩ := far hΩ
  let ε := δ/(2*(B+1))
  have he : 0 < ε := by unfold ε; positivity
  have hh : ε*B ≤ δ/2 := by
    unfold ε
    field_simp
    linarith
  filter_upwards [ha,hb,eventually_ge_atTop 1,eventually_ge_atTop (2*(4/ε)*A/δ)]
    with t hi hj ht hq
  have hp : 0 < t := by linarith
  refine (cross_outside hΩ h (φ:=realCut w) (Complex.ofRealCLM.contDiff.comp hw) ht he).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
      (mul_le_mul_of_nonneg_left (hj hD h .closed) he.le)).trans ?_)
  have hl : (4/ε)*A ≤ δ/2*t := by linarith [(div_le_iff₀ hδ).mp hq]
  rw [show t^(d-1) = t^(d-2)*t by rw [← pow_succ]; congr 1; have := hΩ.1; omega]
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ t^(d-2) by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ t^(d-2)*t by positivity)]

end Weyl.Fringe
