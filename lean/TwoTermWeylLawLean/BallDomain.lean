module

public import TwoTermWeylLawLean.Helmholtz

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal ComplexConjugate

namespace Weyl
namespace Ball

theorem unit_signed_distance {dim : ℕ} {x : V dim} (hx : x ≠ 0) :
    sd (ball (0 : V dim) 1) x = 1 - ‖x‖ := by
  let U := ball (0 : V dim) 1
  change sd U x = _
  have hp := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hyc : y ∈ Uᶜ := by simp [U,mem_ball,hy]
  have hyb : y ∈ closure U := by simp [U,closure_ball,mem_closedBall,hy]
  have hd : dist x y = |‖x‖ - 1| := by
    have he : x - y = (‖x‖ - 1) • y := by
      rw [sub_smul,one_smul,show ‖x‖ • y = x by
        unfold y
        rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]]
    rw [dist_eq_norm,he,norm_smul,hy,mul_one,Real.norm_eq_abs]
  unfold sd
  by_cases h : x ∈ U
  · have hl : ‖x‖ < 1 := by simpa [U,mem_ball] using h
    rw [infDist_zero_of_mem h,sub_zero]
    refine le_antisymm ((infDist_le_dist_of_mem hyc).trans ?_) ?_
    · rw [hd,abs_of_neg (sub_neg.mpr hl),neg_sub]
    · apply (le_infDist ⟨y,hyc⟩).mpr
      intro z hz
      have hz' : 1 ≤ ‖z‖ := by simpa [U,mem_ball] using hz
      rw [dist_comm,dist_eq_norm]
      exact (sub_le_sub hz' (le_refl ‖x‖)).trans (norm_sub_norm_le z x)
  · have hl : 1 ≤ ‖x‖ := by simpa [U,mem_ball] using h
    rw [infDist_zero_of_mem (show x ∈ Uᶜ from h), zero_sub, ← neg_sub ‖x‖ 1]
    congr 1
    refine le_antisymm ?_ ?_
    · rw [← infDist_closure]
      exact (infDist_le_dist_of_mem hyb).trans (by rw [hd,abs_of_nonneg (sub_nonneg.mpr hl)])
    · apply (le_infDist (show U.Nonempty from ⟨0,mem_ball_self one_pos⟩)).mpr
      intro z hz
      have hz' : ‖z‖ < 1 := by simpa [U,mem_ball] using hz
      rw [dist_eq_norm]
      exact (sub_le_sub (le_refl ‖x‖) hz'.le).trans (norm_sub_norm_le x z)

theorem unit_ball_domain {dim : ℕ} (hd : 2 ≤ dim) : Domain (ball (0 : V dim) 1) := by
  refine ⟨hd,⟨0,mem_ball_self one_pos⟩,isOpen_ball,isBounded_ball,?_⟩
  intro y hy
  have hn : ‖y‖ = 1 := by simpa [frontier_ball,mem_sphere] using hy
  have h0 : y ≠ 0 := by intro he; simp [he] at hn
  have hc : ContDiffAt ℝ ∞ (fun x : V dim => 1 - ‖x‖) y :=
    contDiffAt_const.sub (contDiffAt_id.norm ℝ h0)
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h0] with x hx
  exact unit_signed_distance hx

theorem signed_distance {x : V 3} (hx : x ≠ 0) : sd U x = 1 - ‖x‖ := unit_signed_distance hx

theorem unit_domain : Domain U := unit_ball_domain (dim := 3) (by decide)

theorem actual_jump {S : Spectrum 3} (hs : BasisFor U (frontier U) 0 S)
    {k : ℕ} (hk : 1 ≤ k) :
    freq k ^ 2 / (2 * Real.pi) ≤ diagonal S .closed (freq k) 0 - diagonal S .strict (freq k) 0 := by
  rw [← wave_zero]
  exact mode_jump isOpen_ball hs (radial_mode hk) (wave_mass hk) (mem_ball_self one_pos)

/-- This result is for every basis, with no assumptions on degeneracies,
angular decompositions, Weyl laws or the existence of other bases. -/
theorem failure {S : Spectrum 3} (hs : BasisFor U (frontier U) 0 S) (c : Cut) :
    ¬ LocalLaw S c 0 := failure_of_jump hs _ (fun _ hk => actual_jump hs hk) c

theorem center_of_B (h : TheoremB) : CenterE :=
  center_iff_basis.mpr (((h.1 3 U unit_domain).1.1 .dirichlet).1)

theorem center_of_C (h : TheoremC) : CenterE :=
  center_iff_basis.mpr (((h 3 U unit_domain).2 .dirichlet (1/4) (by norm_num) (by norm_num)).1)

theorem center_of_local (h : LocalE U) : CenterE :=
  center_iff_basis.mpr ((h _ (pure_partition U .dirichlet) 0 contDiff_const).1)

end Ball

theorem theoremE_iff : TheoremE ↔
    ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → Loops Ω ∧ LocalE Ω := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  exact Ball.center_of_local (h 3 Ball.U Ball.unit_domain).2

end Weyl

