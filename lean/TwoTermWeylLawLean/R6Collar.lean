module
public import TwoTermWeylLawLean.R6Global
public import TwoTermWeylLawLean.R6Plate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


theorem small_packet (hΩ : Domain Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ φ ψ : Func d, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ω ∧ ContDiff ℝ ∞ ψ ∧
      φ+ψ = 1 ∧ mass Ω (φ-ψ) < ε := by
  obtain ⟨k,hk,hb,_,hi⟩ := small_collar hΩ (show 0 < ε/4 by positivity)
  obtain ⟨w,hw,hs,hn⟩ := deep_cut hΩ hk.continuous (fun x hx => (hb x hx).ge)
  let φ : Func d := fun x => ((w x)^2 / 2 : ℝ)
  have hp : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp ((hw.pow 2).div_const 2)
  refine ⟨φ,1-φ,hp,?_,contDiff_const.sub hp,add_sub_cancel _ _,?_⟩
  · refine (closure_mono ?_).trans hs
    intro x hx
    simp only [Function.mem_support,φ] at hx ⊢
    exact fun hz => hx (by simp [hz])
  have ha : Integrable (fun x => ‖(φ-(1-φ)) x‖^2) (dx Ω) :=
    square_int hΩ (hp.sub (contDiff_const.sub hp)).continuous.norm
  refine (integral_mono_ae ha ((square_int hΩ hk.continuous).const_mul 4) ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    have hr : (φ-(1-φ)) x = ((w x^2 - 1 : ℝ) : ℂ) := by
      simp only [Pi.sub_apply,Pi.one_apply,φ]; push_cast; ring
    rw [hr,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact (show (w x^2 - 1)^2 ≤ 1-w x^2 by
      nlinarith [mul_nonneg (sq_nonneg (w x)) (hn x hx).1]).trans (hn x hx).2
  rw [integral_const_mul]
  linarith

end Weyl.Packets
