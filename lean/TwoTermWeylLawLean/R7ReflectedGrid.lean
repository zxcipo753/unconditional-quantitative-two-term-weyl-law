module
public import TwoTermWeylLawLean.R7FaceRate
public import TwoTermWeylLawLean.R7SecantGrid

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

open Windows

open HalfSpace

def boundaryGrid (B : Wall → ℕ → ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (γ : ℚ),
    0 < (γ:ℝ) → (γ:ℝ) < 1/2 → ∃ S, ∃ h : BasisFor Ω (w.D Ω) 0 S,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        let s := (2:ℝ)^n
        let k := horizon Ω γ s
        let δ := 1/(k:ℝ)
        ∀ j : ℕ, (j:ℝ)/k ∈ Icc s (2*s+1) →
          let t := (j:ℝ)/k
          let X := a d * vol Ω * t^d
          let Y := B w d k * surf Ω * t^(d-1);
          -(C*δ*t^(d-1)) ≤ secant h (t-δ) t - X - Y ∧
          secant h t (t+δ) - X - Y ≤ C*δ*t^(d-1)

theorem boundary_transfer {B G : Wall → ℕ → ℝ → ℝ}
    (hb : boundaryGrid B)
    (hg : ∀ w d, 2 ≤ d → ∀ k : ℝ, 0 < k → |B w d k - G w d k| ≤ rimConstant d * (1/k)) :
    boundaryGrid G := by
  intro d Ω hΩ w γ ha hc
  obtain ⟨S,h,C,hC,he⟩ := hb d Ω hΩ w γ ha hc
  have hn := rimConstant_nonneg d
  refine ⟨S,h,C+rimConstant d * |surf Ω|,by positivity,?_⟩
  filter_upwards [he] with n hgrid
  intro s k δ j hj t X Y
  have hk : 0 < k := horizon_pos _ _ _
  have hk' : 0 < (k:ℝ) := by positivity
  have ht : 0 ≤ t := by unfold t; positivity
  let W := B w d k * surf Ω * t^(d-1)
  have hy : |W-Y| ≤ rimConstant d * |surf Ω| * δ * t^(d-1) := by
    unfold W Y
    rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ht _),
      mul_right_comm (rimConstant d) |surf Ω| δ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hg w d hΩ.1 k hk') (abs_nonneg _)) (pow_nonneg ht _)
  obtain ⟨h₁,h₂⟩ := hgrid j hj
  change -(C*δ*t^(d-1)) ≤ secant h (t-δ) t - X - W at h₁
  change secant h t (t+δ) - X - W ≤ C*δ*t^(d-1) at h₂
  constructor <;> linarith only [h₁,h₂,(abs_le.mp hy).1,(abs_le.mp hy).2]

/-- The finite Abel image at the observation time itself may replace the
limiting surface coefficient. The replacement costs O(1/k) uniformly. -/
def ReflectedGrid : Prop := boundaryGrid HalfSpace.scalar

theorem reflected_iff : ReflectedGrid ↔ Octaves := by
  rw [← secant_iff]
  change boundaryGrid HalfSpace.scalar ↔ boundaryGrid (fun w d _ => w.sign * b d)
  exact ⟨fun h => boundary_transfer h fun w _ hd _ hk => scalar_rate hd w hk,
    fun h => boundary_transfer h fun w _ hd _ hk => by
      rw [abs_sub_comm]; exact scalar_rate hd w hk⟩

end Weyl.Packets
