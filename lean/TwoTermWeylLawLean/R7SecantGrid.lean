module
public import TwoTermWeylLawLean.R7HalfOctave
public import TwoTermWeylLawLean.R7Secants

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

open Windows

/-- Two one-sided estimates at positive width. No differentiation of a
Riesz mean at a jump of the counting function is required. -/
def SecantGrid : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (γ : ℚ),
    0 < (γ:ℝ) → (γ:ℝ) < 1/2 → ∃ S, ∃ h : BasisFor Ω (w.D Ω) 0 S,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        let s := (2:ℝ)^n
        let k := horizon Ω γ s
        let δ := 1/(k:ℝ)
        ∀ j : ℕ, (j:ℝ)/k ∈ Icc s (2*s+1) →
          let t := (j:ℝ)/k
          let X := a d * vol Ω * t^d
          let Y := w.sign * b d * surf Ω * t^(d-1);
          -(C*δ*t^(d-1)) ≤ secant h (t-δ) t - X - Y ∧
          secant h t (t+δ) - X - Y ≤ C*δ*t^(d-1)

theorem secant_iff : SecantGrid ↔ Octaves := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  constructor
  · intro hg d Ω hΩ w γ ha hb
    obtain ⟨S,h,C,hC,hc⟩ := hg d Ω hΩ w γ ha hb
    refine ⟨S,h,C,hC,?_⟩
    filter_upwards [hc,hp.eventually (eventually_ge_atTop 2)] with n hn h2
    intro s k j hj
    let t := (j:ℝ)/k
    let δ := 1/(k:ℝ)
    have hk : 0 < k := horizon_pos _ _ _
    have hd : 0 < δ := by unfold δ; positivity
    have hu : δ ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hk)
    have ht : 2 ≤ t := h2.trans hj.1
    have ht' : 0 < t := by linarith
    obtain ⟨hl,hr⟩ := hn j hj
    have h₁ := (secant_bracket h (show 0 ≤ t-δ by linarith) (show t-δ < t by linarith)).2
    have h₂ := (secant_bracket h ht'.le (show t < t+δ by linarith)).1
    change |count S.μ .closed 1 t - _ - _| / t^(d-1) ≤ C*δ
    rw [div_le_iff₀ (by positivity),abs_le]
    exact ⟨hl.trans (sub_le_sub (sub_le_sub h₁ le_rfl) le_rfl),
      (sub_le_sub (sub_le_sub h₂ le_rfl) le_rfl).trans hr⟩
  intro ho d Ω hΩ w γ ha hb
  obtain ⟨S,h,C,hC,hc⟩ := half_octave ho hΩ w ha hb
  let X := a d * vol Ω
  let Y := w.sign * b d * surf Ω
  refine ⟨S,h,loss d X Y C,by unfold loss; positivity,?_⟩
  filter_upwards [hp.eventually hc,hp.eventually (eventually_ge_atTop 2)] with n hn h2
  intro s k δ j hj t
  have hk : 0 < k := horizon_pos _ _ _
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hk)
  have ht : 2 ≤ t := h2.trans hj.1
  have hl : s ≤ t := hj.1
  have aux (u : ℝ) (he : |u-t| ≤ δ) :=
    drift (N:=count S.μ .closed 1) (A:=X) (B:=Y) ht (he.trans hu) he hC.le
      (hn u (show s ≤ 2*u by linarith [(abs_le.mp he).1]))
  have h₁ := (secant_bracket h (show 0 ≤ t-δ by linarith) (show t-δ < t by linarith)).1
  have h₂ := (secant_bracket h (show 0 ≤ t by linarith) (show t < t+δ by linarith)).2
  exact ⟨(abs_le.mp (aux (t-δ) (abs_le.mpr ⟨by linarith,by linarith⟩))).1.trans
    (sub_le_sub (sub_le_sub h₁ le_rfl) le_rfl),
    (sub_le_sub (sub_le_sub h₂ le_rfl) le_rfl).trans
      (abs_le.mp (aux (t+δ) (abs_le.mpr ⟨by linarith,by linarith⟩))).2⟩

end Weyl.Packets
