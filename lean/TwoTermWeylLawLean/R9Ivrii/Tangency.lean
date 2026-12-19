module
public import TwoTermWeylLawLean.R9Ivrii.OrderTwo

/-! ## Unit tangent states have dimension at most 2d−3 (§1.1)

The defining equations are boundary incidence, unit speed and vanishing
normal component. Varying the two velocity components along the velocity
and the normal compensates for any position variation, regardless of
the second fundamental form. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d} {f : E d → ℝ} {N : E d → E d}

def tangentStates (Ω : Set (E d)) : Set (State d) :=
  {z | pos z ∈ frontier Ω ∧ ‖vel z‖ = 1 ∧ ⟪normal Ω (pos z),vel z⟫ = 0}

def tangentEq (f : E d → ℝ) (N : E d → E d) (z : State d) : ℝ × ℝ × ℝ :=
  (f (pos z), ‖vel z‖^2, ⟪N (pos z),vel z⟫)

theorem tangent_submersion (hf : ContDiffAt ℝ ∞ f (pos z)) (hfn : gradient f (pos z) ≠ 0)
    (hn : ContDiffAt ℝ ∞ N (pos z)) (hn1 : ‖N (pos z)‖ = 1)
    (hv1 : ‖vel z‖ = 1) (ht : ⟪N (pos z),vel z⟫ = 0) :
    ∃ D : State d →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt (tangentEq f N) D z ∧
      Function.Surjective D := by
  have hp := (Ball.location d).hasStrictFDerivAt (x := z)
  have hv := (Ball.direction d).hasStrictFDerivAt (x := z)
  have h1 := (hf.hasStrictFDerivAt_fderiv (by simp)).comp z hp
  have h2 := (hasStrictFDerivAt_norm_sq (vel z)).comp z hv
  have h3 := ((hn.hasStrictFDerivAt_fderiv (by simp)).comp z hp).inner ℝ hv
  refine ⟨_,h1.prodMk (h2.prodMk h3),?_⟩
  rintro ⟨r,s,t⟩
  have hl : (fderiv ℝ f (pos z)).toLinearMap ≠ 0 := by
    intro hz
    have he : fderiv ℝ f (pos z) = 0 := ContinuousLinearMap.ext fun y => LinearMap.congr_fun hz y
    exact hfn (by rw [gradient,he,map_zero])
  obtain ⟨a,ha⟩ := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self ℝ) hl r
  let c := t - ⟪fderiv ℝ N (pos z) a,vel z⟫
  let b := (s/2) • vel z + c • N (pos z)
  refine ⟨state a b,?_⟩
  change (fderiv ℝ f (pos z) a, 2 • ⟪vel z,b⟫,
    ⟪N (pos z),b⟫ + ⟪fderiv ℝ N (pos z) a,vel z⟫) = (r,s,t)
  change fderiv ℝ f (pos z) a = r at ha
  have ht' : ⟪vel z,N (pos z)⟫ = 0 := by rw [real_inner_comm,ht]
  simp only [ha,b,c,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    ht',ht,hv1,hn1,two_smul]
  congr 1
  ext <;> simp

theorem Domain.tangent_bounds (h : Domain ∞ Ω) :
    DimensionBounds (2*d-3) (tangentStates Ω) := by
  apply DimensionBounds.of_local
  intro z hz
  obtain ⟨f,_,_,hf⟩ := h.local_frontier hz.1
  let N := fun x => ‖gradient f x‖⁻¹ • gradient f x
  have he : ∀ᶠ w in 𝓝 z, w ∈ tangentStates Ω →
      tangentEq f N w = (0,1,0) ∧
      ∃ D : State d →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt (tangentEq f N) D w ∧
        Function.Surjective D := by
    filter_upwards [pos_smooth.continuous.continuousAt.eventually hf] with w hw
    intro ht
    have hN : N (pos w) = normal Ω (pos w) := (hw.2.2.2 ht.1).symm
    have hg := gradient_smooth hw.1
    have hn : ContDiffAt ℝ ∞ N (pos w) :=
      ((hg.norm ℝ hw.2.1).inv (norm_ne_zero_iff.mpr hw.2.1)).smul hg
    refine ⟨?_, tangent_submersion hw.1 hw.2.1 hn ((congrArg norm hN).trans (h.normal_unit ht.1))
      ht.2.1 (by rw [hN]; exact ht.2.2)⟩
    rw [tangentEq,hw.2.2.1.mp ht.1,hN,ht.2.1,one_pow,ht.2.2]
  obtain ⟨V,hv,hV⟩ := eventually_iff_exists_mem.mp he
  refine ⟨tangentStates Ω ∩ V,inter_mem_nhdsWithin _ hv,?_⟩
  have hb := regular_level_bounds (S := tangentStates Ω ∩ V) (f := tangentEq f N)
    (c := (0,1,0)) (fun w hw => (hV w hw.2 hw.1).1) (fun w hw => (hV w hw.2 hw.1).2)
  rw [Ball.state_rank,Module.finrank_prod,Module.finrank_prod,Module.finrank_self] at hb
  exact hb

end Ivrii
