module
public import TwoTermWeylLawLean.R6Split
public import TwoTermWeylLawLean.R6Phase
public import TwoTermWeylLawLean.R5Gate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows

theorem measurable_wall (w : Wall) (Ω : Set (V d)) : MeasurableSet (w.D Ω) := by
  cases w
  · exact isClosed_frontier.measurableSet
  exact MeasurableSet.empty

/-- Absolute Fourier leakage, uniformly on each grid. -/
theorem grid (hΩ : Domain Ω) (w : Wall) (γ : ℚ) :
    ∃ S, ∃ h : BasisFor Ω (w.D Ω) 0 S, ∀ c : Cut, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        let s := (2:ℝ)^n
        let k := horizon Ω γ s
        ∀ j : ℕ, (j:ℝ)/k ∈ Icc s (2*s+1) →
          spill h c (j/k) + hole h c (j/k) < ε * ((j:ℝ)/k)^d := by
  obtain ⟨S,h⟩ := wall_basis hΩ w
  refine ⟨S,h,fun c ε he => ?_⟩
  obtain ⟨M,hm⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    ((leakage_limit hΩ (measurable_wall w Ω) MemLp.zero h c).eventually (gt_mem_nhds he)))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop M)] with n hn
  intro s k j hj
  obtain ⟨ht,hl⟩ := hm _ (hn.trans hj.1)
  rw [(split hΩ h c ht).2]
  exact (div_lt_iff₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hl

def balance {w : Wall} (h : BasisFor Ω (w.D Ω) 0 S) (t : ℝ) :=
  spill h .closed t - hole h .closed t - w.sign * b d * surf Ω * t^(d-1)

theorem balance_eq (hΩ : Domain Ω) {w : Wall} (h : BasisFor Ω (w.D Ω) 0 S)
    {t : ℝ} (ht : 1 ≤ t) : balance (w:=w) h t = err Ω w S .closed t := by
  rw [balance,(split hΩ h .closed ht).1]
  rfl

def FourierGrid : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (γ : ℚ),
    0 < (γ:ℝ) → (γ:ℝ) < 1/2 → ∃ S, ∃ h : BasisFor Ω (w.D Ω) 0 S,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        let s := (2:ℝ)^n
        let k := horizon Ω γ s
        ∀ j : ℕ, (j:ℝ)/k ∈ Icc s (2*s+1) →
          (k:ℝ) * |balance (w:=w) h (j/k)| ≤ C * ((j:ℝ)/k)^(d-1)

theorem grid_iff : FourierGrid ↔ Octaves := by
  have he (d : ℕ) (Ω : Set (V d)) (hΩ : Domain Ω) (w : Wall) (γ : ℚ)
      (S : Spectrum d) (h : BasisFor Ω (w.D Ω) 0 S) (C : ℝ) (n : ℕ) :
      let s := (2:ℝ)^n
      let k := horizon Ω γ s
      ∀ j : ℕ, (j:ℝ)/k ∈ Icc s (2*s+1) →
        ((k:ℝ) * |balance (w:=w) h (j/k)| ≤ C * ((j:ℝ)/k)^(d-1) ↔
          normalized d (err Ω w S .closed) (j/k) ≤ C * (1/(k:ℝ))) := by
    intro s k j hj
    have ht := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)).trans hj.1
    have hk : 0 < (k:ℝ) := by exact_mod_cast horizon_pos Ω γ s
    rw [balance_eq hΩ h ht,normalized,mul_one_div,div_le_div_iff₀
      (pow_pos (zero_lt_one.trans_le ht) _) hk,mul_comm (k:ℝ)]
  constructor
  · intro hg d Ω hΩ w γ ha hb
    obtain ⟨S,h,C,hC,hc⟩ := hg d Ω hΩ w γ ha hb
    exact ⟨S,h,C,hC,hc.mono fun n hn j hj => (he d Ω hΩ w γ S h C n j hj).mp (hn j hj)⟩
  intro hg d Ω hΩ w γ ha hb
  obtain ⟨S,h,C,hC,hc⟩ := hg d Ω hΩ w γ ha hb
  exact ⟨S,h,C,hC,hc.mono fun n hn j hj => (he d Ω hΩ w γ S h C n j hj).mpr (hn j hj)⟩

end Weyl.Packets
