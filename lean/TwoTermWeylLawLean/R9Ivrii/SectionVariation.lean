module
public import TwoTermWeylLawLean.R9Ivrii.Suspended
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! ## Variations of initial states on the genuine collision section -/

public section
noncomputable section
open Filter Set InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d q : ℕ} {Ω : Set (E d)} {z : State d}

theorem tangent_exists (hd : 2 ≤ d) (v : E d) :
    ∃ w : E d, w ≠ 0 ∧ ⟪w,v⟫ = 0 := by
  let l := (toDual ℝ (E d) v).toLinearMap
  have hn : l.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by rw [Module.finrank_self,finrank_euclideanSpace_fin]; exact hd)
  obtain ⟨w,hw,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨w,h0,by rw [real_inner_comm]; exact hw⟩

theorem vary_direction (hd : 2 ≤ d) (hz : z ∈ sectionSpace Ω) :
    ∃ w : E d, w ≠ 0 ∧ ⟪w,vel z⟫ = 0 ∧ ∃ c : ℝ → State d, c 0 = z ∧
      DifferentiableAt ℝ c 0 ∧ (∀ t, pos (c t) = pos z) ∧
      (∀ᶠ t in 𝓝 0, c t ∈ sectionSpace Ω) ∧
      HasDerivAt (fun t => ⟪w, vel (c t)⟫) (‖w‖ ^ 2) 0 := by
  obtain ⟨w,h0,hw⟩ := tangent_exists hd (vel z)
  let v := fun t : ℝ => vel z + t • w
  let μ := fun t => ‖v t‖⁻¹
  let c := fun t => state (pos z) (μ t • v t)
  have hv : DifferentiableAt ℝ v 0 :=
    (differentiableAt_const (vel z)).add (differentiableAt_id.smul_const w)
  have hv0 : v 0 = vel z := by simp [v]
  have hn : ‖v 0‖ = 1 := by rw [hv0,hz.2.1]
  have hne : v 0 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hμ : DifferentiableAt ℝ μ 0 := (hv.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)
  have hμ0 : μ 0 = 1 := by rw [show μ 0 = ‖v 0‖⁻¹ from rfl,hn,inv_one]
  have hc : DifferentiableAt ℝ c 0 :=
    (WithLp.contDiff_toLp.differentiable (n := 1) one_ne_zero).differentiableAt.comp 0
      ((differentiableAt_const (pos z)).prodMk (hμ.smul hv))
  refine ⟨w,h0,hw,c,by simp only [c,hμ0,one_smul,hv0,eta_state],hc,fun _ => rfl,?_,?_⟩
  · have hi : ContinuousAt (fun t => ⟪normal Ω (pos z),μ t • v t⟫) 0 :=
      continuousAt_const.inner (hμ.continuousAt.smul hv.continuousAt)
    have hp : 0 < ⟪normal Ω (pos z),μ 0 • v 0⟫ := by rw [hμ0,one_smul,hv0]; exact hz.2.2
    filter_upwards [hv.continuousAt.eventually_ne hne,hi.eventually (lt_mem_nhds hp)] with t ht ht'
    exact ⟨hz.1,norm_smul_inv_norm ht,ht'⟩
  · have he : (fun t => ⟪w,vel (c t)⟫) = fun t => μ t * (t * ‖w‖ ^ 2) := by
      funext t
      simp only [c,vel_state,v,real_inner_smul_right,inner_add_right,hw,
        real_inner_self_eq_norm_sq,zero_add]
    rw [he]
    simpa only [hμ0,zero_mul,mul_zero,one_mul,zero_add] using!
      hμ.hasDerivAt.mul ((hasDerivAt_id' (0 : ℝ)).mul_const (‖w‖ ^ 2))

theorem undetected_variation (h : Domain ∞ Ω) (hz : z ∈ fixed Ω q)
    (hn : ¬Detected Ω q z 1) {c : ℝ → State d} (he : c 0 = z)
    (hc : DifferentiableAt ℝ c 0) (hs : ∀ᶠ t in 𝓝 0, c t ∈ sectionSpace Ω) :
    HasDerivAt (fun t => displacement Ω q (c t)) 0 0 := by
  subst z
  obtain ⟨U,p,x,hp,hx,hz'⟩ := h.section_chart hz.1.1
  have hp' := hp.lower (show (↑(1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨hr,hf⟩ := hz.1.chart_smooth h (by simp) hp' hx hz'
  let F := displacement Ω q ∘ p
  have hd : fderiv ℝ F x = 0 := by
    have hh : iteratedFDeriv ℝ 1 F x = 0 := by
      by_contra hh
      exact hn ⟨Nat.one_pos,U,p,x,hp',hx,hz',hr,hf,hh⟩
    ext v
    have ht := DFunLike.congr_fun hh (fun _ => v)
    rw [iteratedFDeriv_one_apply] at ht
    exact ht
  obtain ⟨a,ha,ha'⟩ := hp.1.2.2
  obtain ⟨W,hw,hw'⟩ := ha' x hx
  have hax : a (c 0) = x := hz' ▸ ha hx
  have had : DifferentiableAt ℝ a (c 0) := by
    rw [← hz']
    exact (hw'.contDiffAt hw).differentiableAt (by simp)
  have hF : HasFDerivAt F (0 : E (2*d-2) →L[ℝ] State d) (a (c 0)) := by
    rw [hax,← hd]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have ht := hF.comp_hasDerivAt 0 (had.comp 0 hc).hasDerivAt
  apply (show HasDerivAt (F ∘ (a ∘ c)) 0 0 from ht).congr_of_eventuallyEq
  obtain ⟨V,hv,hm⟩ := hp.2
  have hv0 : c 0 ∈ V := (show p x ∈ sectionSpace Ω ∩ V from hm ▸ mem_image_of_mem p hx).2
    |> fun h' => hz' ▸ h'
  filter_upwards [hs,hc.continuousAt.preimage_mem_nhds (hv.mem_nhds hv0)] with t ht' htv
  have hm' : c t ∈ p '' U := by rw [hm]; exact ⟨ht',htv⟩
  obtain ⟨y,hy,hey⟩ := hm'
  simp only [F,Function.comp_apply,← hey,ha hy]

end Ivrii
