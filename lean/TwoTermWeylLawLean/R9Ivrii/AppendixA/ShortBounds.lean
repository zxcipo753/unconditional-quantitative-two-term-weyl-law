module

public import TwoTermWeylLawLean.R9Ivrii.AppendixA.TaylorJets
public import TwoTermWeylLawLean.R9Ivrii.OptimalThree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for Short Returns (`q = 2` and `q = 3`)

Proves:
1. `bounds_two`: for every `d ≥ 2`, `Bounds d 2 1 ∞` and `Optimal d 2 1`.
2. `bounds_three`: for every `d ≥ 2`, `Bounds d 3 2 ∞`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Ivrii.AppendixA

/-! ## 1. Common helpers for differentiating billiard bounces along curves -/

lemma inner_normal_deriv_eq_zero {d : ℕ} {Ω : Set (E d)} (hΩ : Domain (∞ : ℕ∞ω) Ω)
    {Q : ℝ → E d} {x : E d} (hQ_diff : DifferentiableAt ℝ Q 0) (hQ0 : Q 0 = x)
    (hx : x ∈ frontier Ω) (hQ_fr : ∀ᶠ t in 𝓝 (0 : ℝ), Q t ∈ frontier Ω) :
    ⟪normal Ω x, deriv Q 0⟫ = 0 := by
  rcases hΩ.2.2.2 x hx with ⟨f, hf_def, U, hU, hcd⟩
  have h1 := defines_normal_eq_div_norm_eventually hΩ.1 hf_def hU hcd (by simp)
  have htend : Tendsto Q (𝓝 (0 : ℝ)) (𝓝 x) := by
    have := hQ_diff.continuousAt.tendsto; rwa [hQ0] at this
  have hcomp0 : (f ∘ Q) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hQ_fr, htend.eventually h1] with t ht_fr ht1
    exact (ht1.2 ht_fr).1
  have hderiv0 : deriv (f ∘ Q) 0 = 0 := by
    rw [hcomp0.deriv_eq, deriv_const]
  have hf_diff : DifferentiableAt ℝ f x := (hcd.contDiffAt hU).differentiableAt (by simp)
  have hf_grad : HasFDerivAt f (innerSL ℝ (normal Ω x)) x := by
    have hg := hasGradientAt_iff_hasFDerivAt.mp hf_diff.hasGradientAt
    rwa [← defines_normal_eq hf_def ((hcd.contDiffAt hU).of_le (by simp))] at hg
  have hf_grad' : HasFDerivAt f (innerSL ℝ (normal Ω x)) (Q 0) := by rwa [hQ0]
  have hchain := hf_grad'.comp_hasDerivAt (0 : ℝ) hQ_diff.hasDerivAt
  rw [hchain.deriv] at hderiv0
  simpa using hderiv0

lemma normal_unit_contDiffAt_extension {d : ℕ} {Ω : Set (E d)}
    (hΩ : Domain (∞ : ℕ∞ω) Ω) {x : E d} (hx : x ∈ frontier Ω) :
    ∃ ν : E d → E d,
      ContDiffAt ℝ (∞ : ℕ∞ω) ν x ∧
      ν x = normal Ω x ∧
      (∀ᶠ y in 𝓝 x, ‖ν y‖ = 1) ∧
      (∀ᶠ y in 𝓝 x, y ∈ frontier Ω → normal Ω y = ν y) := by
  rcases hΩ.2.2.2 x hx with ⟨f, hf_def, U, hU, hcd⟩
  have h1 := defines_normal_eq_div_norm_eventually hΩ.1 hf_def hU hcd (by simp)
  let g : E d → E d := fun y => gradient f y
  have hg_cd : ContDiffAt ℝ (∞ : ℕ∞ω) g x :=
    contDiffAt_gradient_of_contDiffOn hU hcd (by simp)
  have hgx_norm : ‖g x‖ = 1 := hf_def.2.1
  have hgx_ne : g x ≠ 0 := by
    intro h; rw [h, norm_zero] at hgx_norm; norm_num at hgx_norm
  let ν : E d → E d := fun y => (‖g y‖)⁻¹ • g y
  have hν_cd : ContDiffAt ℝ (∞ : ℕ∞ω) ν x :=
    ((hg_cd.norm ℝ hgx_ne).inv (by rw [hgx_norm]; norm_num)).smul hg_cd
  have hνx : ν x = normal Ω x := by
    rw [defines_normal_eq hf_def ((hcd.contDiffAt hU).of_le (by simp))]
    simp [ν, g, hgx_norm]
  have hnorm_ev : ∀ᶠ y in 𝓝 x, ‖ν y‖ = 1 := by
    filter_upwards [h1] with y hy
    have hgnz : g y ≠ 0 := hy.1
    simp only [ν, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hgnz))]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hgnz).ne'
  refine ⟨ν, hν_cd, hνx, hnorm_ev, h1.mono fun y hy hfr => (hy.2 hfr).2⟩

/-- Conjugacy of non-detection under `B Ω`: if `z ∈ fixed Ω q` (`q > 0`, `k ≥ 1`) is
undetected through order `k`, then so is `B Ω z`. -/
lemma vanishesThrough_B_conj {d q k : ℕ} {Ω : Set (E d)} (hd : 2 ≤ d)
    (hΩ : Domain (∞ : ℕ∞ω) Ω) {z : State d} (hz : z ∈ fixed Ω q) (hq : 0 < q) (hk : 1 ≤ k)
    (hnot : ∀ j ≤ k, ¬ Detected Ω q z j) :
    ∀ j ≤ k, ¬ Detected Ω q (B Ω z) j := by
  have htr0 : Transverse Ω z := by simpa using hz.1.2 0 hq
  have hz1_fix : B Ω z ∈ fixed Ω q := by
    have hsec1 : B Ω z ∈ sectionSpace Ω := B_mem_sectionSpace hΩ (by simp) hz.1.1 htr0
    refine ⟨⟨hsec1, fun i hi => ?_⟩, ?_⟩
    · rw [← Function.iterate_succ_apply]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
      · exact hz.1.2 (i + 1) hlt
      · rw [heq, hz.2]; exact htr0
    · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hz.2]
  rcases exists_local_chart hd hΩ (by simp) hz.1.1 with ⟨U₀, p₀, x₀, hC₀, hx₀, hp₀x⟩
  rcases exists_local_chart hd hΩ (by simp) hz1_fix.1.1 with ⟨U₁, p₁, x₁, hC₁, hx₁, hp₁x⟩
  rcases B_contDiffAt_extension hΩ (m := (∞ : ℕ∞ω)) (by simp) hz.1.1 htr0 with
    ⟨_, Φ₁, _, hΦ₁_cd, _, hΦ₁0, hΦ₁_ev⟩
  have hreg_qm1 : Regular Ω (q - 1) (B Ω z) :=
    ⟨hz1_fix.1.1, fun i hi => hz1_fix.1.2 i (by omega)⟩
  rcases B_iterate_contDiffAt_extension hΩ (m := (∞ : ℕ∞ω)) (by simp) hreg_qm1 with
    ⟨Ψ, hΨ_cd, hΨ0, hΨ_ev⟩
  have hΨz1 : Ψ (B Ω z) = z := by
    rw [hΨ0, ← Function.iterate_succ_apply, show (q - 1).succ = q by omega, hz.2]
  rcases hC₀.1.2.2 with ⟨a₀, hL₀, ha₀_cd⟩
  rcases hC₁.1.2.2 with ⟨a₁, hL₁, ha₁_cd⟩
  rcases ha₀_cd x₀ hx₀ with ⟨W₀, hW₀, ha₀_on⟩
  rcases ha₁_cd x₁ hx₁ with ⟨W₁, hW₁, ha₁_on⟩
  rcases hC₀.2 with ⟨V₀, hV₀, hImg₀⟩
  rcases hC₁.2 with ⟨V₁, hV₁, hImg₁⟩
  have hk_inf : (k : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  have h0_info := vanishesThrough_disp_iff_coord hΩ hk_inf hz (chart_mono hC₀ (by simp)) hL₀
    ⟨W₀, hp₀x ▸ hW₀, ha₀_on.of_le (by simp)⟩ hx₀ hp₀x
  have h1_info := vanishesThrough_disp_iff_coord hΩ hk_inf hz1_fix (chart_mono hC₁ (by simp)) hL₁
    ⟨W₁, hp₁x ▸ hW₁, ha₁_on.of_le (by simp)⟩ hx₁ hp₁x
  have hvan0_disp : VanishesThrough k (displacement Ω q ∘ p₀) x₀ := by
    have hreg0 : ∀ᶠ y in 𝓝 x₀, Regular Ω q (p₀ y) := h0_info.2.2.2.1.mono fun _ h => h.1
    exact (not_detected_le_iff_vanishesThrough (chart_mono hC₀ (by simp)) hx₀ hp₀x hreg0 h0_info.1).mp hnot
  let F₀ : E (2 * d - 2) → E (2 * d - 2) := fun u => a₀ ((B Ω)^[q] (p₀ u)) - u
  have hF₀_cd : ContDiffAt ℝ k F₀ x₀ := h0_info.2.1
  have hF₀0 : F₀ x₀ = 0 := h0_info.2.2.1
  have hvan0_F₀ : VanishesThrough k F₀ x₀ := (h0_info.2.2.2.2.1 k le_rfl).mp hvan0_disp
  let φ : E (2 * d - 2) → E (2 * d - 2) := fun u => a₁ (Φ₁ (p₀ u))
  let ψ : E (2 * d - 2) → E (2 * d - 2) := fun y => a₀ (Ψ (p₁ y))
  have hp₀_at : ContDiffAt ℝ (∞ : ℕ∞ω) p₀ x₀ := hC₀.1.2.1.contDiffAt (hC₀.1.1.mem_nhds hx₀)
  have hp₁_at : ContDiffAt ℝ (∞ : ℕ∞ω) p₁ x₁ := hC₁.1.2.1.contDiffAt (hC₁.1.1.mem_nhds hx₁)
  have hΦ₁p₀_cd : ContDiffAt ℝ (∞ : ℕ∞ω) (Φ₁ ∘ p₀) x₀ :=
    (by rwa [hp₀x] : ContDiffAt ℝ (∞ : ℕ∞ω) Φ₁ (p₀ x₀)).comp x₀ hp₀_at
  have hΨp₁_cd : ContDiffAt ℝ (∞ : ℕ∞ω) (Ψ ∘ p₁) x₁ :=
    (by rwa [hp₁x] : ContDiffAt ℝ (∞ : ℕ∞ω) Ψ (p₁ x₁)).comp x₁ hp₁_at
  have hφ0 : φ x₀ = x₁ := by
    simp only [φ, hp₀x, hΦ₁0, ← hp₁x, hL₁ hx₁]
  have hψ0 : ψ x₁ = x₀ := by
    change a₀ (Ψ (p₁ x₁)) = x₀; rw [hp₁x, hΨz1, ← hp₀x, hL₀ hx₀]
  have hφ_cd : ContDiffAt ℝ (∞ : ℕ∞ω) φ x₀ := by
    have ha₁_at : ContDiffAt ℝ (∞ : ℕ∞ω) a₁ (Φ₁ (p₀ x₀)) := by
      rw [hp₀x, hΦ₁0, ← hp₁x]; exact ha₁_on.contDiffAt hW₁
    exact ha₁_at.comp x₀ hΦ₁p₀_cd
  have hψ_cd : ContDiffAt ℝ (∞ : ℕ∞ω) ψ x₁ := by
    have ha₀_at : ContDiffAt ℝ (∞ : ℕ∞ω) a₀ (Ψ (p₁ x₁)) := by
      rw [hp₁x, hΨz1, ← hp₀x]; exact ha₀_on.contDiffAt hW₀
    exact ha₀_at.comp x₁ hΨp₁_cd
  have hp₀_sec : ∀ᶠ u in 𝓝 x₀, p₀ u ∈ sectionSpace Ω := by
    filter_upwards [hC₀.1.1.mem_nhds hx₀] with u hu
    have : p₀ u ∈ p₀ '' U₀ := ⟨u, hu, rfl⟩
    rw [hImg₀] at this; exact this.1
  have hz1V₁ : B Ω z ∈ V₁ := by
    have : B Ω z ∈ p₁ '' U₁ := ⟨x₁, hx₁, hp₁x⟩
    rw [hImg₁] at this; exact this.2
  have hΦ₁p₀_tend : Tendsto (Φ₁ ∘ p₀) (𝓝 x₀) (𝓝 (B Ω z)) := by
    have := hΦ₁p₀_cd.continuousAt.tendsto; simpa [hp₀x, hΦ₁0] using this
  have hp₀_tend : Tendsto p₀ (𝓝 x₀) (𝓝 z) := by
    have := hp₀_at.continuousAt.tendsto; rwa [hp₀x] at this
  have hev_p₁φ : ∀ᶠ u in 𝓝 x₀, p₁ (φ u) = B Ω (p₀ u) ∧ B Ω (p₀ u) = Φ₁ (p₀ u) ∧ B Ω (p₀ u) ∈ sectionSpace Ω := by
    filter_upwards [hp₀_sec, hp₀_tend.eventually hΦ₁_ev, hΦ₁p₀_tend.eventually (hV₁.mem_nhds hz1V₁)]
      with u husec huΦ huV₁
    rcases huΦ husec with ⟨_, _, hBeq, hBsec⟩
    have hmem_img : Φ₁ (p₀ u) ∈ p₁ '' U₁ := by
      rw [hImg₁]; exact ⟨hBeq ▸ hBsec, huV₁⟩
    rcases hmem_img with ⟨y, hyU₁, hpy⟩
    have hφu : φ u = y := by simp [φ, ← hpy, hL₁ hyU₁]
    rw [hφu, hpy]
    exact ⟨hBeq.symm, hBeq, hBsec⟩
  have hcomp_eq : (ψ ∘ φ) =ᶠ[𝓝 x₀] (fun u => u + F₀ u) := by
    filter_upwards [hev_p₁φ, hΦ₁p₀_tend.eventually hΨ_ev] with u ⟨hp₁φ, hBeq, hBsec⟩ huΨ
    have hsecΦ : (Φ₁ ∘ p₀) u ∈ sectionSpace Ω := by change Φ₁ (p₀ u) ∈ sectionSpace Ω; rwa [← hBeq]
    have h1 := huΨ hsecΦ
    have hΨ_eq : Ψ (p₁ (φ u)) = (B Ω)^[q] (p₀ u) := by
      rw [hp₁φ, hBeq]
      change Ψ ((Φ₁ ∘ p₀) u) = _
      rw [← h1.2.1]
      change (B Ω)^[q - 1] (Φ₁ (p₀ u)) = _
      rw [← hBeq, ← Function.iterate_succ_apply, show (q - 1).succ = q by omega]
    simp only [Function.comp_apply, ψ, hΨ_eq, F₀, add_sub_cancel]
  -- The derivative of `ψ ∘ φ` is the identity, so the chart change is locally invertible.
  have hfd_F₀ : fderiv ℝ F₀ x₀ = 0 := by
    have h1 := hvan0_F₀ 1 le_rfl hk
    apply ContinuousLinearMap.ext; intro v
    have := congrFun (congrArg DFunLike.coe h1) (fun _ => v)
    simpa [iteratedFDeriv_one_apply] using this
  have hfd_comp : (fderiv ℝ ψ x₁).comp (fderiv ℝ φ x₀) = ContinuousLinearMap.id ℝ (E (2 * d - 2)) := by
    have hφ_diff : DifferentiableAt ℝ φ x₀ := hφ_cd.differentiableAt (by simp)
    have hψ_diff : DifferentiableAt ℝ ψ (φ x₀) := by rw [hφ0]; exact hψ_cd.differentiableAt (by simp)
    have h1 : fderiv ℝ (ψ ∘ φ) x₀ = (fderiv ℝ ψ x₁).comp (fderiv ℝ φ x₀) := by
      have := (hψ_diff.hasFDerivAt.comp x₀ hφ_diff.hasFDerivAt).fderiv
      rwa [hφ0] at this
    have hF₀_diff : DifferentiableAt ℝ F₀ x₀ :=
      (hF₀_cd.of_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ (k : ℕ∞ω))).differentiableAt (by simp)
    have h2 : fderiv ℝ (fun u => u + F₀ u) x₀ = ContinuousLinearMap.id ℝ (E (2 * d - 2)) := by
      have := ((hasFDerivAt_id x₀).fun_add hF₀_diff.hasFDerivAt).fderiv
      simpa [hfd_F₀] using this
    rw [← h1, hcomp_eq.fderiv_eq, h2]
  have hφ_inj : Function.Injective (fderiv ℝ φ x₀) := by
    intro u₁ u₂ h
    have := congrArg (fderiv ℝ ψ x₁) h
    have h1 := congrArg (fun L : E (2 * d - 2) →L[ℝ] E (2 * d - 2) => L u₁) hfd_comp
    have h2 := congrArg (fun L : E (2 * d - 2) →L[ℝ] E (2 * d - 2) => L u₂) hfd_comp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rwa [h1, h2] at this
  have hφ_bij : Function.Bijective (fderiv ℝ φ x₀).toLinearMap :=
    ⟨hφ_inj, LinearMap.injective_iff_surjective.mp hφ_inj⟩
  let Lφ : E (2 * d - 2) ≃L[ℝ] E (2 * d - 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ φ x₀).toLinearMap hφ_bij).toContinuousLinearEquiv
  have hLφ_eq : (Lφ : E (2 * d - 2) →L[ℝ] E (2 * d - 2)) = fderiv ℝ φ x₀ := by
    apply ContinuousLinearMap.ext; intro w; rfl
  have hstrict : HasStrictFDerivAt φ (Lφ : E (2 * d - 2) →L[ℝ] E (2 * d - 2)) x₀ := by
    rw [hLφ_eq]; exact hφ_cd.hasStrictFDerivAt_fderiv (by simp)
  let hφ_homeo := hstrict.toOpenPartialHomeomorph φ
  let q_inv : E (2 * d - 2) → E (2 * d - 2) := hφ_homeo.symm
  have hx1_target : x₁ ∈ hφ_homeo.target := by
    have h0 := hφ_homeo.map_source hstrict.mem_toOpenPartialHomeomorph_source
    simpa [hφ_homeo, hφ0] using h0
  have hqinv_x1 : q_inv x₁ = x₀ := by
    have h1 := hφ_homeo.left_inv hstrict.mem_toOpenPartialHomeomorph_source
    simpa [q_inv, hφ_homeo, hφ0] using h1
  have hqinv_cd : ContDiffAt ℝ k q_inv x₁ := by
    have hφ_at_x0 : ContDiffAt ℝ k φ x₀ := hφ_cd.of_le (by simp)
    have hs_eq : hφ_homeo.symm x₁ = x₀ := hqinv_x1
    exact hφ_homeo.contDiffAt_symm (f₀' := Lφ) hx1_target (by rw [hs_eq]; exact hstrict.hasFDerivAt)
      (by rw [hs_eq]; exact hφ_at_x0)
  have hφ_qinv : ∀ᶠ y in 𝓝 x₁, φ (q_inv y) = y := by
    filter_upwards [hφ_homeo.open_target.mem_nhds hx1_target] with y hy
    exact hφ_homeo.right_inv hy
  -- Express `displacement Ω q ∘ p₁` near `x₁` via `G₀(u) = (Φ₁ ∘ p₀)(u + F₀ u) - (Φ₁ ∘ p₀) u`
  let G₀ : E (2 * d - 2) → State d := fun u => (Φ₁ ∘ p₀) (u + F₀ u) - (Φ₁ ∘ p₀) u
  have hdisp1_eq : (displacement Ω q ∘ p₁) =ᶠ[𝓝 x₁] (G₀ ∘ q_inv) := by
    have hqinv_tend : Tendsto q_inv (𝓝 x₁) (𝓝 x₀) := by
      have := hqinv_cd.continuousAt.tendsto; rwa [hqinv_x1] at this
    have hsum_tend : Tendsto (fun u => p₀ (u + F₀ u)) (𝓝 x₀) (𝓝 z) := by
      have hsum_cd : ContDiffAt ℝ k (fun u => p₀ (u + F₀ u)) x₀ := by
        have h1 : ContDiffAt ℝ k (fun u => u + F₀ u) x₀ := contDiffAt_id.add hF₀_cd
        have h2 : ContDiffAt ℝ k p₀ (x₀ + F₀ x₀) := by
          rw [hF₀0, add_zero]; exact hp₀_at.of_le (by simp)
        exact h2.comp x₀ h1
      have := hsum_cd.continuousAt.tendsto
      simpa [hF₀0, hp₀x] using this
    filter_upwards [hφ_qinv, hqinv_tend.eventually hev_p₁φ, hqinv_tend.eventually h0_info.2.2.2.1,
      hqinv_tend.eventually (hsum_tend.eventually hΦ₁_ev), hqinv_tend.eventually hp₀_sec]
      with y hφy ⟨hp₁φ, hBeq, hBsec⟩ ⟨hreg0, hBq0⟩ hΦsum hp₀s
    let u := q_inv y
    have hp1y : p₁ y = B Ω (p₀ u) := by rw [← hφy]; exact hp₁φ
    have hBq0_sec : (B Ω)^[q] (p₀ u) ∈ sectionSpace Ω := by
      have hsec_iter : ∀ n ≤ q, (B Ω)^[n] (p₀ u) ∈ sectionSpace Ω := by
        intro n hn
        induction n with
        | zero => exact hp₀s
        | succ n ihn =>
          rw [Function.iterate_succ_apply']
          exact B_mem_sectionSpace hΩ (by simp) (ihn (by omega)) (hreg0.2 n (by omega))
      exact hsec_iter q le_rfl
    have hBq1 : (B Ω)^[q] (p₁ y) = Φ₁ (p₀ (u + F₀ u)) := by
      rw [hp1y, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hBq0]
      exact (hΦsum (hBq0 ▸ hBq0_sec)).2.2.1
    simp only [displacement, Function.comp_apply, G₀]; rw [hBq1, hp1y, hBeq]
  -- `G₀` vanishes through order `k` at `x₀`
  have hG₀_van : VanishesThrough k G₀ x₀ := by
    intro l hl1 hlk
    ext v
    have hle : (l : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hlk
    have hlead := iteratedFDeriv_comp_add_sub hl1 ((hΦ₁p₀_cd.of_le (by simp)))
      (hF₀_cd.of_le hle) hF₀0 (vanishesThrough_mono hvan0_F₀ (by omega)) v
    change iteratedFDeriv ℝ l (fun u => (Φ₁ ∘ p₀) (u + F₀ u) - (Φ₁ ∘ p₀) u) x₀ v = 0
    rw [hlead, hvan0_F₀ l hl1 hlk]
    simp
  have hG₀_cd : ContDiffAt ℝ k G₀ x₀ := by
    have h1 : ContDiffAt ℝ k (fun u => u + F₀ u) x₀ := contDiffAt_id.add hF₀_cd
    have h2 : ContDiffAt ℝ k (Φ₁ ∘ p₀) (x₀ + F₀ x₀) := by
      rw [hF₀0, add_zero]; exact hΦ₁p₀_cd.of_le (by simp)
    exact (h2.comp x₀ h1).sub (hΦ₁p₀_cd.of_le (by simp))
  have hdisp1_van : VanishesThrough k (displacement Ω q ∘ p₁) x₁ := by
    rw [vanishesThrough_congr hdisp1_eq]
    exact vanishesThrough_comp_left (hqinv_x1.symm ▸ hG₀_cd) hqinv_cd (hqinv_x1.symm ▸ hG₀_van)
  have hreg1 : ∀ᶠ y in 𝓝 x₁, Regular Ω q (p₁ y) := h1_info.2.2.2.1.mono fun _ h => h.1
  exact (not_detected_le_iff_vanishesThrough (chart_mono hC₁ (by simp)) hx₁ hp₁x hreg1 h1_info.1).mpr hdisp1_van

/-! ## 2. The short bounds from the normal chord and triangle jet arguments -/

theorem bounds_two {d : ℕ} (hd : 2 ≤ d) : Bounds d 2 1 (∞ : ℕ∞ω) :=
  (Ivrii.optimal_two hd).1.2

theorem optimal_two {d : ℕ} (hd : 2 ≤ d) : Optimal d 2 1 :=
  Ivrii.optimal_two hd

theorem bounds_three {d : ℕ} (hd : 2 ≤ d) : Bounds d 3 2 (∞ : ℕ∞ω) :=
  Ivrii.bounds_three hd

theorem optimal_three {d : ℕ} (hd : 2 ≤ d) : Optimal d 3 2 :=
  Ivrii.optimal_three hd

end Ivrii.AppendixA
