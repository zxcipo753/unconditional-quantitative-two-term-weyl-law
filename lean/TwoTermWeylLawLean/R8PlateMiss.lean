module
public import TwoTermWeylLawLean.R8PlateCut
public import TwoTermWeylLawLean.R8SplitMass

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

def misses (Ω : Set (V d)) (S : Spectrum d) (r : ℝ) (f : Func d) :=
  ∀ i ∈ below S .closed r, pair Ω f (S.φ i).f = 0

variable {A α p : ℝ}

theorem interior_miss (hΩ : Domain Ω) (hS : BasisFor Ω (frontier Ω) 0 S)
    (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1) (hp : 1 < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k w : Func d, ContDiff ℝ ∞ w → tsupport w ⊆ Ω →
      (∀ x ∈ Ω, ‖w x‖^2 ≤ 1) →
      (∀ f : Func d, ContDiff ℝ ∞ f → mass Ω f ≤ mass Ω (w*f) + 4*mass Ω (k*f)) →
      ∀ᶠ t : ℝ in atTop, ∀ f : Func d, ContDiff ℝ ∞ f → 0 < mass Ω f →
        energy Ω 1 f ≤ A*t^2 * mass Ω f → plateEnergy Ω α f ≤ t^4 * mass Ω f →
        misses Ω S (p*t) (w*f) → ε * mass Ω f ≤ mass Ω (k*f) := by
  have hp' : 1 < p^4 := one_lt_pow₀ hp (by decide)
  have hp0 : 0 < p := by linarith
  let s := (p^4-1)/3
  have hs : 0 < s := by unfold s; linarith
  let ε := s/(4*p^4)
  have he : 4*ε*p^4 = s := by unfold ε; field_simp
  refine ⟨ε,by unfold ε; positivity,fun k w hw hs' hn hm => ?_⟩
  obtain ⟨B,hB,h⟩ := plate_cut hΩ ha hb hs hw hn
  have ht : Tendsto (fun t : ℝ => s*t^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hs
  filter_upwards [ht.eventually (eventually_ge_atTop (B*(1+2*A))),eventually_ge_atTop 1]
    with t ht' ht1
  have ht0 := zero_lt_one.trans_le ht1
  intro f hf hmf h₁ h₂ h₃
  by_contra! hl
  have h₄ := hm _ hf
  have hw' : (1+2*s) * mass Ω f ≤ p^4 * mass Ω (w*f) := by
    have hh : 1+2*s = p^4-4*ε*p^4 := by rw [he]; unfold s; ring
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ p^4),
      mul_le_mul_of_nonneg_left hl.le (by positivity : 0 ≤ p^4)]
  have hmw := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hw') (by positivity)
  have hg : B*(mass Ω f+2*energy Ω 1 f) ≤ s*t^4*mass Ω f := by
    have hh := mul_le_mul_of_nonneg_right ht' (show 0 ≤ t^2 * mass Ω f by positivity)
    have hu := mul_le_mul_of_nonneg_right (one_le_pow₀ ht1 (n:=2)) hmf.le
    linarith only [hh,mul_le_mul_of_nonneg_left hu hB,mul_le_mul_of_nonneg_left h₁ hB]
  have hcl := interior_clamp hΩ hw hs' hf 2
  have hu := h f hf
  rw [plate_agreement hΩ hcl] at hu
  have hE : energy Ω 2 (w*f) ≤ (p*t)^4 * mass Ω (w*f) := by
    rw [mul_pow]
    linarith only [hu,hg,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+s),
      mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ t^4)]
  obtain ⟨i,hi,hi'⟩ := Clamped.hits_low hΩ hS (by decide : 1 ≤ 2) hcl hmw (mul_pos hp0 ht0)
    (c:=.closed) hE
  exact hi' (h₃ i hi)

end Weyl.Packets
