module
public import TwoTermWeylLawLean.R10UnitBand

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz
variable {T : Operator Ω} {R : Spectrum d}

theorem sandwich (h : Realization Ω D T S) {U : Operator Ω} (g : Realization Ω D U R)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 2 ≤ r)
    (he : ∀ s, |s-r| ≤ 1 → |total h s - total g s| ≤ C*s^d) (c : Cut) :
    count R.μ .closed 1 (r-1) - 2*C*2^d*r^(d-1) ≤ count S.μ c 1 r ∧
    count S.μ c 1 r ≤ count R.μ .closed 1 (r+1) + 2*C*2^d*r^(d-1) := by
  have hp : 0 < r := by linarith
  have hh (s : ℝ) (hs : |s-r| ≤ 1) : |total h s - total g s| ≤ C*2^d*r^d := by
    have hn : 0 ≤ s := by linarith [(abs_le.mp hs).1]
    have ht : s ≤ 2*r := by linarith [(abs_le.mp hs).2]
    rw [mul_assoc,← mul_pow]
    exact (he _ hs).trans (by gcongr)
  have bounds (s t : ℝ) (hs : 0 ≤ s) (hl : s ≤ r) (hu : r ≤ t) (hw : t-s = 1) :
      count R.μ .closed 1 s - 2*C*2^d*r^(d-1) ≤ count S.μ c 1 t ∧
      count S.μ c 1 s ≤ count R.μ .closed 1 t + 2*C*2^d*r^(d-1) := by
    have ht : s < t := by linarith
    have hd : r ≤ t^2-s^2 := by nlinarith
    have he' : C*2^d*r^d ≤ C*2^d*r^(d-1)*(t^2-s^2) := by
      cases d with
      | zero => simp; nlinarith
      | succ d =>
        rw [Nat.succ_sub_one,pow_succ r,← mul_assoc]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
    have h₁ := abs_le.mp (hh s (abs_le.mpr ⟨by linarith,by linarith⟩))
    have h₂ := abs_le.mp (hh t (abs_le.mpr ⟨by linarith,by linarith⟩))
    obtain ⟨a₁,a₂⟩ := bracket h c hs ht
    obtain ⟨b₁,b₂⟩ := bracket g .closed hs ht
    constructor <;> apply le_of_mul_le_mul_right _ (hp.trans_le hd) <;>
      linarith only [he',h₁.1,h₁.2,h₂.1,h₂.2,a₁,a₂,b₁,b₂]
  exact ⟨(bounds (r-1) r (by linarith) (by linarith) le_rfl (by ring)).1,
    (bounds r (r+1) hp.le le_rfl (by linarith) (by ring)).2⟩

theorem operator_log (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (h : Realization Ω D T S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℝ in atTop, ∀ c : Cut,
      |count S.μ c 1 r - a d*vol Ω*r^d| ≤ K*r^(d-1)*factor r := by
  obtain ⟨R,hR⟩ := realization hΩ D (constantOp_symm Ω 0)
  obtain ⟨A,hA,ha⟩ := unit_band hΩ
  obtain ⟨B,hB,hb⟩ := total_stability hΩ hD (constantOp_symm _ _) ht hR h
  obtain ⟨t,he⟩ := eventually_atTop.mp hb
  let C := B*‖constantOp Ω 0-T‖
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨A+2*C*2^d,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop 2,eventually_ge_atTop (t+1)] with r hh hr hr' c
  obtain ⟨hl,hu⟩ := sandwich h hR hC hr
    (fun s hs => he s (by linarith [(abs_le.mp hs).1])) c
  have hh' := hh hD ((constantOp_iff hD 0).mp hR) .closed
  have ha' := (abs_le.mp (hh' (r-1) (abs_le.mpr ⟨by linarith,by linarith⟩))).1
  have hb' := (abs_le.mp (hh' (r+1) (abs_le.mpr ⟨by linarith,by linarith⟩))).2
  have hp : 0 ≤ r := by linarith
  have h₁ := le_mul_of_one_le_right (show 0 ≤ 2*C*2^d*r^(d-1) by positivity) (factor_one hp)
  rw [abs_le]
  constructor <;> linarith only [hl,hu,ha',hb',h₁]


end Weyl.Fringe
