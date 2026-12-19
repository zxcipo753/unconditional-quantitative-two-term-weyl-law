module
public import TwoTermWeylLawLean.R9Ivrii.SmoothLevel
public import TwoTermWeylLawLean.R9Ivrii.Frames
import Mathlib.Tactic.Ring

/-! ## Smooth charts of regular levels and the outgoing section -/

public section
noncomputable section
open Filter Set InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : X → Y} {x : X} {D : X →L[ℝ] Y} {k : ℕ}

omit [FiniteDimensional ℝ Y] in
theorem split_kernel (hs : Function.Surjective D)
    (hk : Module.finrank ℝ X - Module.finrank ℝ Y = k) :
    ∃ J : E k →L[ℝ] X, ∃ A : X →L[ℝ] E k, Function.LeftInverse A J ∧
      (∀ y, D y = 0 → J (A y) = y) ∧ ∀ u, D (J u) = 0 := by
  let e : E k ≃L[ℝ] D.ker := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_euclideanSpace_fin, kernel_rank hs, hk])
  let J := D.ker.subtypeL.comp e.toContinuousLinearMap
  have hj : Function.Injective J := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨A,ha⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hj
  refine ⟨J,A,ha,fun y hy => ?_, fun u => (e u).2⟩
  obtain ⟨u,hu⟩ := e.surjective (⟨y,hy⟩ : D.ker)
  have he : J u = y := congrArg Subtype.val hu
  rw [← he, ha]

theorem level_chart {M : Set X} (hf : HasStrictFDerivAt f D x)
    (hs : Function.Surjective D) (hc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (he : ∀ᶠ y in 𝓝 x, y ∈ M ↔ f y = f x)
    (hk : Module.finrank ℝ X - Module.finrank ℝ Y = k) :
    ∃ U : Set (E k), ∃ p : E k → X, ∃ V : Set X,
      SmoothPatch U p ∧ IsOpen V ∧ x ∈ V ∧ p '' U = M ∩ V := by
  obtain ⟨G,H,hD,hG,hH⟩ := smooth_straighten hf hs hc
  obtain ⟨J,A,ha,hj,hz⟩ := split_kernel hs hk
  let p := H ∘ J
  let a := A ∘ G
  have hJx : J (a x) = G x := hj _ (by rw [hD,sub_self])
  have hpx : p (a x) = x := (congrArg H hJx).trans hG.self_of_nhds.1
  have hp : ContDiffAt ℝ ∞ p (a x) :=
    (show ContDiffAt ℝ ∞ H (J (a x)) from hJx.symm ▸ hH.self_of_nhds.2).comp _ J.contDiff.contDiffAt
  have hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y ∧ (y ∈ M → p (a y) = y) := by
    filter_upwards [he,hG] with y hey hgy
    refine ⟨A.contDiff.contDiffAt.comp y hgy.2,fun hmy => ?_⟩
    have hjy := hj (G y) (by rw [hD,hey.mp hmy,sub_self])
    exact (congrArg H hjy).trans hgy.1
  have hv : ∀ᶠ u in 𝓝 (a x), ContDiffAt ℝ ∞ p u ∧ p u ∈ M ∧ a (p u) = u := by
    have ht : Tendsto J (𝓝 (a x)) (𝓝 (G x)) := hJx ▸ J.continuous.tendsto (a x)
    have ht' : Tendsto p (𝓝 (a x)) (𝓝 x) := by
      simpa only [hpx] using hp.continuousAt.tendsto
    filter_upwards [ht.eventually hH, ht'.eventually he] with u hu' he'
    refine ⟨hu'.2.comp _ J.contDiff.contDiffAt,he'.mpr ?_,(congrArg A hu'.1).trans (ha _)⟩
    apply sub_eq_zero.mp
    rw [← hD]
    exact (congrArg D hu'.1).trans (hz u)
  obtain ⟨U,V,hp'⟩ := patch_of_germs hu hv
  exact ⟨U,p,V,hp'⟩

variable {d : ℕ} {Ω : Set (E d)} {z : State d}

theorem section_equations (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) :
    ∃ g : State d → ℝ × ℝ, ∃ D : State d →L[ℝ] ℝ × ℝ,
      HasStrictFDerivAt g D z ∧ Function.Surjective D ∧
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 z, y ∈ sectionSpace Ω ↔ g y = g z := by
  obtain ⟨f,hf,he,hf'⟩ := h.local_frontier hz.1
  let g := fun y : State d => (f (pos y), ‖vel y‖ ^ 2)
  have hp := (Ball.location d).hasStrictFDerivAt (x := z)
  have hv := (Ball.direction d).hasStrictFDerivAt (x := z)
  have hd := hf'.self_of_nhds.1.hasStrictFDerivAt_fderiv (by simp)
  have hg := (hd.comp z hp).prodMk ((hasStrictFDerivAt_norm_sq (vel z)).comp z hv)
  refine ⟨g,_,hg,?_,?_,?_⟩
  · rintro ⟨r,s⟩
    refine ⟨state (r • normal Ω (pos z)) ((s / 2) • vel z),?_⟩
    have ht := (hf'.self_of_nhds.1.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.fderiv
    change (fderiv ℝ f (pos z) (r • normal Ω (pos z)),
      2 • ⟪vel z, (s / 2) • vel z⟫) = (r,s)
    rw [ht,toDual_apply_apply,← he,real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h.normal_unit hz.1,hz.2.1,
      two_smul]
    congr 1 <;> ring
  · filter_upwards [pos_smooth.continuous.continuousAt.eventually hf'] with y hy
    exact (hy.1.comp _ pos_smooth.contDiffAt).prodMk (vel_smooth.contDiffAt.norm_sq (𝕜 := ℝ))
  · obtain ⟨N,hN,hne⟩ := h.normal_extension hz.1
    have hh : 0 < ⟪N (pos z),vel z⟫ := by rw [hne.self_of_nhds hz.1]; exact hz.2.2
    have hv' : ContinuousAt (fun y => ⟪N (pos y),vel y⟫) z :=
      (hN.continuousAt.comp pos_smooth.continuous.continuousAt).inner
        vel_smooth.continuous.continuousAt
    filter_upwards [pos_smooth.continuous.continuousAt.eventually hf',
      pos_smooth.continuous.continuousAt.eventually hne,hv'.eventually (lt_mem_nhds hh)]
      with y hy hy' hpos
    change (pos y ∈ frontier Ω ∧ ‖vel y‖ = 1 ∧ 0 < ⟪normal Ω (pos y), vel y⟫) ↔
      (f (pos y), ‖vel y‖ ^ 2) = (f (pos z), ‖vel z‖ ^ 2)
    rw [Prod.mk.injEq,hf,hz.2.1,← hy.2.2.1]
    constructor
    · exact fun h' => ⟨h'.1, congrArg (fun t : ℝ => t ^ 2) h'.2.1⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hb,by rw [← hy' ha];exact hpos⟩

theorem Domain.section_chart (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) :
    ∃ U p a, Chart ∞ Ω U p ∧ a ∈ U ∧ p a = z := by
  obtain ⟨g,D,hd,hs,hc,he⟩ := section_equations h hz
  obtain ⟨U,p,V,hp,ho,hv,hm⟩ := level_chart (k := 2*d-2) hd hs hc he
    (by rw [Ball.state_rank,Module.finrank_prod,Module.finrank_self])
  obtain ⟨a,ha,heq⟩ := (show z ∈ p '' U by rw [hm]; exact ⟨hz,hv⟩)
  exact ⟨U,p,a,⟨hp,V,ho,hm⟩,ha,heq⟩

end Ivrii
