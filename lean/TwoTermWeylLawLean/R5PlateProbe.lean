module
public import TwoTermWeylLawLean.R5WeakInterior
public import TwoTermWeylLawLean.R5Product

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Plate
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm
open scoped ComplexConjugate
variable {d : ℕ} {Ω : Set (V d)} {f : Func d} {S : Spectrum d}

theorem retained (hΩ : Domain Ω) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ r : ℝ in atTop,
      ∀ k : Func d, ContDiff ℝ ∞ k → (∀ x ∈ Ω, a/r ≤ sd Ω x → k x = 1) →
      ∀ f : Func d, ContDiff ℝ ∞ f → energy Ω 1 f ≤ r^2 * mass Ω f →
      mass Ω f ≤ C * mass Ω (k*f) := by
  obtain ⟨C,hC,h⟩ := weak_interior hΩ
  let a := Real.sqrt (1/(4*C))
  have ha : 0 < a := by unfold a; positivity
  have he : 4*C*a^2 = 1 := by
    rw [show a^2 = 1/(4*C) from Real.sq_sqrt (by positivity)]
    field_simp
  have ht : Tendsto (fun r : ℝ => a/r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun r hr => div_pos ha hr⟩
  refine ⟨2*C,a,by positivity,ha,?_⟩
  filter_upwards [ht.eventually h,eventually_ge_atTop 1] with r hr hp
  intro k hk h₁ f hf h₂
  obtain ⟨w,hw,hw'⟩ := smooth_data hΩ hf
  obtain ⟨v,hv,_⟩ := smooth_data (f:=k*f) hΩ (hk.mul hf)
  have hb := hr w (value Ω v) (by
    filter_upwards [hw,hv,ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hy hz
    intro ht'
    rw [hx,hy,Pi.mul_apply,h₁ x hz ht',one_mul])
  rw [Clamped.mass_eq hw,Clamped.mass_eq hv,hw'] at hb
  have hm : 0 ≤ mass Ω f := integral_nonneg fun _ => sq_nonneg _
  have hh : mass Ω f + energy Ω 1 f ≤ 2*r^2 * mass Ω f := by
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hp (n:=2)) hm]
  have hp' : 0 < r := by linarith
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ C*(a/r)^2 by positivity)
  rw [← mul_assoc _ (2*r^2),show C*(a/r)^2*(2*r^2) = 1/2 by
    rw [div_pow]; field_simp; linarith] at hu
  linarith

theorem spectral_probe (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ r : ℝ in atTop, ∃ k : Func d, ContDiff ℝ ∞ k ∧
      ∀ f : Func d, ContDiff ℝ ∞ f →
        (∀ i ∈ below S .closed (F*r), pair Ω (k*f) (S.φ i).f = 0) →
        r^2 * mass Ω f ≤ energy Ω 1 f := by
  obtain ⟨C,a,hC,ha,h⟩ := retained hΩ
  obtain ⟨L,hL,hk⟩ := smooth_cut hΩ
  let H := 2 + (d:ℝ) * (2*(L/a)^2)
  have hH : 0 < H := by unfold H; positivity
  let F := Real.sqrt (H*C)
  have hF : 0 < F := Real.sqrt_pos.mpr (by positivity)
  refine ⟨F,hF,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with r hr hp
  obtain ⟨k,hk',hn,hz,he,hl⟩ := hk (a/r) (by positivity)
  refine ⟨k,hk',fun f hf hq => ?_⟩
  by_contra! hy
  have hm := hr k hk' he f hf hy.le
  have hf' : clamped Ω 1 (k*f) := by
    refine ⟨hk'.mul hf,fun y h' j hj I => ?_⟩
    obtain rfl : j = 0 := by omega
    simp [coordJet,iteratedFDeriv_zero_apply,hz y h']
  have hp' : 0 < mass Ω (k*f) := by
    have ha' : 0 < mass Ω f := pos_of_mul_pos_right
      ((show 0 ≤ energy Ω 1 f from integral_nonneg fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).trans_lt hy) (by positivity)
    exact pos_of_mul_pos_right (ha'.trans_le hm) hC.le
  have hu : energy Ω 1 (k*f) ≤ (F*r)^2 * mass Ω (k*f) := by
    refine (cut_gradient hΩ hf hk' hn hl).trans ?_
    rw [mul_pow,show F^2 = H*C from Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 2*(r^2*mass Ω f) + d*(2*(L/(a/r))^2*mass Ω f) := by gcongr
      _ = H*r^2*mass Ω f := by unfold H; field_simp
      _ ≤ H*r^2*(C*mass Ω (k*f)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  obtain ⟨i,hi,hi'⟩ := Clamped.hits_low hΩ hs le_rfl hf' hp' (mul_pos hF hp)
    (c:=.closed) hu
  exact hi' (hq _ hi)


end Weyl.Plate
