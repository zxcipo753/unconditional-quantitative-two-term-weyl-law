module
public import TwoTermWeylLawLean.Upgrade58.ShellBracket
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem SmallShell.count_difference (hΩ : Domain Ω) (ht : U.IsSymmetric)
    {hS : Realization Ω D (constantOp Ω 0) S} (hw : SmallShell hS)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hR : Realization Ω D U R) (c : Cut) :
    (fun r => count R.μ c 1 r - count S.μ .closed 1 r) =o[atTop] (fun r : ℝ => r^(d-1)) := by
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  obtain ⟨z,hz,hf⟩ := shell_bracket hΩ ht hS hR
  apply isLittleO_iff.mpr
  intro ε hε
  let A := a d * vol Ω * d
  let t := min 1 (ε / (4*(|A|+1)))
  have hp : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have ha : a d * vol Ω * (d*t) < ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*(|A|+1))).mp
      (show t ≤ ε / (4*(|A|+1)) from min_le_right _ _)
    unfold A at h
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (a d * vol Ω * d)) hp.le]
  have hb : -(ε/2) < a d * vol Ω * (d*(-t)) := by linarith
  have hh := twoTerms.counting hc
  let δ := t*(ε/2)/(2*‖U‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hf,hw z hz δ hδ,eventually_gt_atTop 0,
    (hh.translate hd t).eventually (gt_mem_nhds ha),
    (hh.translate hd (-t)).eventually (lt_mem_nhds hb)] with r hr hm hr' hu hl
  obtain ⟨F,hF,h⟩ := hr
  obtain ⟨h₁,h₂⟩ := h t hp ht' c
  have aux (x : ℝ) (hx : r*t*x ≤ 2*‖U‖*bandMass hS F) : x ≤ (ε/2)*r^(d-1) := by
    apply (mul_le_mul_iff_right₀ (show 0 < r*t by positivity)).mp
    refine hx.trans ((mul_le_mul_of_nonneg_left (hm F hF) (by positivity : 0 ≤ 2*‖U‖)).trans ?_)
    have hd' : 2*‖U‖*δ ≤ t*(ε/2) := by
      refine (mul_le_mul_of_nonneg_right (show 2*‖U‖ ≤ 2*‖U‖+1 by linarith) hδ.le).trans_eq ?_
      exact mul_div_cancel₀ _ (by positivity)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ r^d)).trans_eq ?_
    rw [show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel hd]]
    ring
  have hu' := (div_lt_iff₀ (by positivity : 0 < r^(d-1))).mp hu
  have hl' := (lt_div_iff₀ (by positivity : 0 < r^(d-1))).mp hl
  rw [← sub_eq_add_neg] at hl'
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ r^(d-1)),abs_le]
  constructor <;> linarith [aux _ h₁,aux _ h₂]

theorem SmallShell.count_law (hΩ : Domain Ω) (ht : U.IsSymmetric)
    {hS : Realization Ω D (constantOp Ω 0) S} (hw : SmallShell hS)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hR : Realization Ω D U R) (c : Cut) :
    mixedRemainder Ω D R c =o[atTop] (fun t : ℝ => t^(d-1)) := by
  refine ((hw.count_difference hΩ ht hc hR c).add hc).congr (fun r => ?_) (fun _ => rfl)
  simp only [mixedRemainder]
  ring

theorem count_of_weighted (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hs : BasisFor Ω D 0 S) (h : ∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S .closed ψ)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut) :
    mixedRemainder Ω D R c =o[atTop] (fun t : ℝ => t^(d-1)) := by
  have hc := natural_count hs (h _ contDiff_const)
  have hw := small_of_tests hΩ ((constantOp_iff hD 0).mpr hs) hc
    (tests_of_weighted (le_trans (by decide) hΩ.1) h)
  exact hw.count_law hΩ ht hc hR c

end Weyl.Upgrade58.NonlocalRobinTraceNorm

