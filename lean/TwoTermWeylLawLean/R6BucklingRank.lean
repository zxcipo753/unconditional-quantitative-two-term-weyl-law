module
public import TwoTermWeylLawLean.R6Buckling
public import TwoTermWeylLawLean.R6LowBall

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Module Windows
variable {w : V d → ℝ} {I : Finset ℕ} {p : ℝ}

theorem buckling_dimension (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (W : Submodule ℂ (Coefs I)) (E : ℝ)
    (he : ∀ z ∈ W, ‖z‖ = 1 →
      0 < energy Ω 1 (trial S I w z) ∧ energy Ω 2 (trial S I w z) < E * energy Ω 1 (trial S I w z))
    (c : Cut) : finrank ℂ W ∈ dimensions (clamped Ω 2) (energy Ω 1) (energy Ω 2) c E := by
  let b := Module.finBasis ℂ W
  let L := (trial S I w).comp W.subtype
  refine ⟨fun i => L (b i),fun a ha => ?_⟩
  let x := ∑ i, a i • b i
  have hx : x ≠ 0 := fun h => ha (funext (Fintype.linearIndependent_iff.mp b.linearIndependent a h))
  have hx' : 0 < ‖(x : Coefs I)‖ := norm_pos_iff.mpr (fun h => hx (Subtype.ext h))
  let r := ((‖(x : Coefs I)‖ : ℂ)⁻¹)
  have hr : ‖r • (x : Coefs I)‖ = 1 := by
    simp [r,norm_smul,hx'.ne']
  obtain ⟨h₁,h₂⟩ := he _ (W.smul_mem r x.property) hr
  have hf := clamped_trial hΩ h (x : Coefs I) hw hs 2
  have hp : 0 < ‖r‖^2 := by simp [r]; positivity
  rw [map_smul,energy_scale Ω hf.1] at h₁
  rw [map_smul,energy_scale Ω hf.1,energy_scale Ω hf.1,mul_left_comm E] at h₂
  have ht := lt_of_mul_lt_mul_left h₂ hp.le
  have hi : ∑ i, a i • L (b i) = trial S I w (x : Coefs I) := by
    change _ = L x
    simp only [x,map_sum,map_smul]
  dsimp only
  rw [hi]
  exact ⟨hf,pos_of_mul_pos_right h₁ hp.le,by cases c; exact ht.le; exact ht⟩


theorem buckling_rank (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : 0 < p) (hp' : p < 1)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (hn : ∀ x ∈ Ω, 0 ≤ 1-w x^2) :
    ∀ᶠ t : ℝ in atTop, ∃ n ∈ dimensions (clamped Ω 2) (energy Ω 1) (energy Ω 2) .closed (t^2),
      count S.μ .closed 1 (p*t) - 2 * bulkTest Ω S (fun x => 1-w x^2) (p*t) ≤ n := by
  obtain ⟨q,hpq,hq⟩ := exists_between hp'
  obtain ⟨B,hb⟩ := buckling_tail hΩ h hp hpq hq.le hw hs
  obtain ⟨b,hb',he⟩ := gradient_floor hΩ h hw hs
  have hk : 0 < 1-q^2 := by nlinarith [hp.trans hpq]
  have ht : Tendsto (fun t : ℝ => (1-q^2)*t^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hk
  filter_upwards [hb,ht.eventually (eventually_gt_atTop (B/b))] with t hbt ht'
  obtain ⟨W,hr,hW⟩ := mass_space hΩ h hw hn (p*t)
  refine ⟨_,buckling_dimension hΩ h hw hs W _ ?_ .closed,hr⟩
  intro z hz hz'
  have hf := he _ z hz' (hW z hz hz')
  refine ⟨hb'.trans_le hf,(hbt z hz').trans_lt ?_⟩
  have hl := mul_le_mul_of_nonneg_left hf (mul_nonneg hk.le (sq_nonneg t))
  rw [mul_pow]
  linarith only [(div_lt_iff₀ hb').mp ht',hl]

end Weyl.Packets
