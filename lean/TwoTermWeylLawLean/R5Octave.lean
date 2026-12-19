module
public import TwoTermWeylLawLean.R5Horizon

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

/-- A single grid spacing throughout each octave. -/
def Octaves : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (γ : ℚ),
    0 < (γ:ℝ) → (γ:ℝ) < 1/2 → ∃ S, BasisFor Ω (w.D Ω) 0 S ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        let s := (2:ℝ)^n
        let k := horizon Ω γ s
        ∀ j : ℕ, (j:ℝ)/k ∈ Icc s (2*s+1) →
          normalized d (err Ω w S .closed) (j/k) ≤ C * (1/(k:ℝ))

theorem octaves_of_mesh (h : MeshObservation) : Octaves := by
  intro d Ω hΩ w γ hg hg'
  obtain ⟨S,hS,hr⟩ := (sparse_iff_closed.mp (mesh_iff.mp h)) d Ω hΩ w γ hg hg'
  obtain ⟨A,hA,ha⟩ := extend_observation hΩ (fun _ _ _ => measurable_W hΩ.2.2.1 _ _) hr
  obtain ⟨B,_,_,hB,_,hb⟩ := hr
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ha.and hb)
  refine ⟨S,hS,2*A+B,by positivity,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop M)] with n hn
  let s := (2:ℝ)^n
  let k := horizon Ω γ s
  have hs : 0 < s := by unfold s; positivity
  have hk : 0 < k := horizon_pos _ _ _
  dsimp only
  intro j hj
  let t := (j:ℝ)/k
  have hl : s ≤ t := hj.1
  obtain ⟨h₁,h₂⟩ := hM t (hn.trans hl)
  change normalized _ _ t ≤ (2*A+B) * (1/(k:ℝ))
  have hmem : k ∈ times Ω γ s := Nat.sSup_mem ⟨1,Or.inl rfl⟩ (times_bdd _ _ _)
  rcases hmem with he|⟨hm,hc⟩
  · change k = 1 at he
    rw [he,Nat.cast_one,div_one,mul_one]
    linarith [h₂.1]
  have ht : k ∈ admissibleTimes t := ⟨hm.1,hm.2.trans (Real.log_le_log hs hl)⟩
  have hlb : BddBelow (dynamicCost Ω γ t '' admissibleTimes t) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,_,rfl⟩
    exact add_nonneg (by positivity) (integral_nonneg fun _ => W_nonneg)
  have hu : dynamicCost Ω γ t k ≤ dynamicCost Ω γ s k :=
    add_le_add le_rfl (integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
      (W_integrable hΩ (measurable_W hΩ.2.2.1 _ _)) (Eventually.of_forall fun _ =>
        W_mono le_rfl (Real.rpow_le_rpow_of_nonpos hs hl (neg_nonpos.mpr hg.le))))
  refine h₁.trans ((mul_le_mul_of_nonneg_left
    ((csInf_le hlb (mem_image_of_mem _ ht)).trans (hu.trans hc)) hA.le).trans ?_)
  rw [show A*(2/(k:ℝ)) = 2*A*(1/(k:ℝ)) by ring,add_mul]
  linarith [show 0 < B * (1/(k:ℝ)) by positivity]


end Weyl.Windows
