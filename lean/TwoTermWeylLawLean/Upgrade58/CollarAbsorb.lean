module
public import TwoTermWeylLawLean.Upgrade58.EnergyBudget
public import TwoTermWeylLawLean.Upgrade58.InteriorBound
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem collar_absorb (hΩ : Domain Ω) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ r : ℝ in atTop,
      ∀ {D : Set (V d)} {μ : ℝ} {u : Field d}, ScalarMode Ω D 0 μ u → μ ≤ r^2 →
      ∀ {k : V d → ℝ}, ContDiff ℝ ∞ k → (∀ x, 0 ≤ k x) →
        (∀ i x, |slope k i x| ≤ r*k x) → ∀ v : Space Ω,
        (∀ᵐ x ∂dx Ω, a/r ≤ sd Ω x → v x = (scaleField k u).f x) →
        mass Ω (scaleField k u).f ≤ C*‖v‖^2 := by
  obtain ⟨C,hC,h⟩ := interior_bound hΩ
  let H := 2+d*(1:ℝ)^2
  have hs : ∀ᶠ a : ℝ in 𝓝[>] 0, C*a^2*H < 1/2 := by
    have hc : Continuous (fun a : ℝ => C*a^2*H) := by fun_prop
    exact (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a,ha,hsmall⟩ := (eventually_mem_nhdsWithin.and hs).exists
  change 0 < a at ha
  have ht : Tendsto (fun r : ℝ => a/r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
    exact (eventually_gt_atTop 0).mono fun _ hr => div_pos ha hr
  refine ⟨2*C,a,by positivity,ha,?_⟩
  filter_upwards [ht.eventually h,eventually_ge_atTop 1] with r h' hr
  intro D μ u hu hμ k hk hn hk' v hv
  let p := embedField hΩ (scaled hΩ hk hu.1).1
  have hp : ⇑(inc Ω p) =ᵐ[dx Ω] (scaleField k u).f := (scaled hΩ hk hu.1).1.1.coeFn_toLp
  have he : ‖p‖^2 ≤ H*r^2*mass Ω (scaleField k u).f :=
    energy_budget hΩ hu hr hμ hk.continuous hk (fun x => (abs_of_nonneg (hn x)).le)
      (L:=1) (by simpa using hk')
  have hh := h' p v (by
    filter_upwards [hp,hv] with x hx hy using fun hsd => (hy hsd).trans hx.symm)
  rw [Clamped.mass_eq hp] at hh
  let m := mass Ω (scaleField k u).f
  have hm : 0 ≤ m := integral_nonneg fun x => sq_nonneg _
  have h₁ : C*((a/r)^2*‖p‖^2) ≤ 1/2*m := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg (a/r)))
      hC.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall.le hm)
    have hr' : 0 < r := by linarith
    exact le_of_eq (by unfold m; field_simp)
  change m ≤ C * (‖v‖^2 + (a/r)^2*‖p‖^2) at hh
  change m ≤ _
  linarith only [hh,h₁]

end Weyl.Upgrade58.NonlocalRobinTraceNorm

