module
public import TwoTermWeylLawLean.WindowInterior
public import TwoTermWeylLawLean.SparseObservation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}

/-- Only one frequency mesh per dyadic observation length. -/
def MeshObservation : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (γ : ℚ),
    0 < (γ:ℝ) → (γ:ℝ) < 1/2 → ∃ S, BasisFor Ω (w.D Ω) 0 S ∧
      ∃ (A a : ℝ) (m : ℕ), 0 < A ∧ 0 < a ∧ ∀ᶠ s : ℝ in atTop,
        ∀ n : ℕ, m ≤ 2^n → ((2^n : ℕ):ℝ) ≤ a * Real.log s →
        (∃ j : ℕ, s = (j:ℝ)/((2^n:ℕ):ℝ)) →
        normalized d (err Ω w S .closed) s ≤ A * dynamicCost Ω γ s (2^n)

theorem mesh_of_sparse (h : SparseObservation) : MeshObservation := by
  intro d Ω hΩ w γ hγ hγ'
  obtain ⟨S,hS,A,a,m,hA,ha,h⟩ := h d Ω hΩ w γ hγ hγ'
  refine ⟨S,hS,A,a,m,hA,ha,?_⟩
  filter_upwards [h] with s hs
  rintro n hm hn ⟨j,rfl⟩
  exact hs ⟨(j:ℚ)/((2^n:ℕ):ℚ),by simp⟩ n hm hn

theorem neighbors {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    ∃ p q : ℕ, (p:ℝ)/k ≤ t ∧ t ≤ (q:ℝ)/k ∧
      |(p:ℝ)/k-t| ≤ 1/k ∧ |(q:ℝ)/k-t| ≤ 1/k := by
  let p := ⌊t*k⌋₊
  have h₁ : (p:ℝ) ≤ t*k := Nat.floor_le (by positivity)
  have h₂ : t*k < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : 0 < (k:ℝ) := by positivity
  refine ⟨p,p+1,(div_le_iff₀ h₃).mpr h₁,(le_div_iff₀ h₃).mpr (by push_cast; linarith),?_⟩
  rw [abs_le,abs_le]
  push_cast
  constructor <;> constructor <;> field_simp <;> linarith

theorem cost_near (hΩ : Domain Ω) {β γ : ℝ} (hb : 0 < β) (hg : β < γ) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s-t| ≤ 1 → Real.log t / 2 ≤ Real.log s ∧
      ∀ k : ℕ, dynamicCost Ω γ s k ≤ dynamicCost Ω β t k := by
  filter_upwards [eventually_ge_atTop 4, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (γ * Real.log 2 / (γ-β)))] with t ht h
  intro s hs
  have ht' : 0 < t := by linarith
  have hs' : 0 < s := by linarith [(abs_le.mp hs).1]
  have hl := Real.log_le_log (by positivity : 0 < t/2) (show t/2 ≤ s by
    linarith [(abs_le.mp hs).1])
  rw [Real.log_div ht'.ne' (by norm_num)] at hl
  constructor
  · have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ t by linarith)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith
  intro k
  have he : s^(-γ) ≤ t^(-β) := by
    rw [Real.rpow_def_of_pos hs',Real.rpow_def_of_pos ht',Real.exp_le_exp]
    have hh := (div_le_iff₀ (sub_pos.mpr hg)).mp h
    linarith only [hh,mul_le_mul_of_nonneg_left hl (hb.trans hg).le]
  exact add_le_add le_rfl (integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
    (W_integrable hΩ (measurable_W hΩ.2.2.1 _ _)) (Eventually.of_forall fun _ => W_mono le_rfl he))

end Weyl.Windows
