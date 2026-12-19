module
public import TwoTermWeylLawLean.R9Ivrii.RayCoordinates

/-! ## The initial formal ray has the full number of parameters

The slope/intercept differential is onto. Choose tangent vectors
mapping to the coordinate axes, so the central formal Jacobian is the
identity. No assumption on the later contacts enters this step. -/

public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

theorem Chart.section_near {d : ℕ} {Ω : Set (E d)} {U : Set (E (2*d-2))}
    {p : E (2*d-2) → State d} {x : E (2*d-2)} (hp : Chart ∞ Ω U p) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω := by
  obtain ⟨V,_,hv⟩ := hp.2
  filter_upwards [hp.1.1.mem_nhds hx] with y hy
  exact (show p y ∈ sectionSpace Ω ∩ V from hv ▸ mem_image_of_mem p hy).1

variable {n : ℕ} {Ω : Set (E (n+1))} {U : Set (E (2*(n+1)-2))}
    {p : E (2*(n+1)-2) → State (n+1)} {x : E (2*(n+1)-2)} {e : Axes n}

theorem Chart.line_surjective (h : Domain ∞ Ω) (hp : Chart ∞ Ω U p) (hx : x ∈ U)
    (he : vel (p x) (e none) ≠ 0) :
    Function.Surjective (fderiv ℝ (lineCoords e (pos ∘ p) (vel ∘ p)) x) := by
  let D := fderiv ℝ (lineCoords e (pos ∘ p) (vel ∘ p)) x
  have hr : Module.finrank ℝ (E (2*(n+1)-2)) = Module.finrank ℝ (Vars n → ℝ) := by
    simp [Vars]
    omega
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := D.toLinearMap)).mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hP := pos_smooth.contDiffAt.comp x hd
  have hu := vel_smooth.contDiffAt.comp x hd
  have hs := hp.section_near hx
  obtain ⟨⟨r,hr'⟩,⟨s,hs'⟩⟩ := lineCoords_kernel hP hu (e := e) he a ha
  have h1 := boundary_derivative h (hP.differentiableAt (by simp)) (hs.mono fun _ hy => hy.1) a
  have h2 := unit_derivative (hu.differentiableAt (by simp)) (hs.mono fun _ hy => hy.2.1) a
  rw [hr',real_inner_smul_left,real_inner_comm] at h1
  rw [hs',real_inner_smul_right,real_inner_self_eq_norm_sq,show ‖(vel ∘ p) x‖ = 1 from
    hs.self_of_nhds.2.1,one_pow,mul_one] at h2
  have hr0 := (mul_eq_zero.mp h1).resolve_right hs.self_of_nhds.2.2.ne'
  apply hp.1.pair_injective hx
  rw [map_zero]
  exact Prod.ext (hr'.trans (by simp [hr0])) (hs'.trans (by simp [h2]))

theorem formal_full_of_surjective {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P u : Z → E (n+1)} {a : Z} (hp : ContDiffAt ℝ ∞ P a) (hu : ContDiffAt ℝ ∞ u a)
    (he : u a (e none) ≠ 0) (hs : Function.Surjective (fderiv ℝ (lineCoords e P u) a)) :
    ∃ v : Vars n → Z, Full (vectorTaylor v a P) (vectorTaylor v a u) := by
  let c := lineCoords e P u
  have hc : ContDiffAt ℝ ∞ c a := lineCoords_smooth hp hu he
  have hd := contDiffAt_pi.mp hc
  choose v hv using fun j : Vars n => hs (coordDir j)
  let C' : Vars n → R n := fun i => taylorAt v a (fun y => c y i)
  refine ⟨v,e,C',?_,?_,?_⟩
  · rw [vectorTaylor,taylorAt_center]
    exact he
  · intro i
    have h1 : (fun y => u y (e (some i))) =ᶠ[𝓝 a]
        (fun y => c y (.inl i) * u y (e none)) := by
      filter_upwards [(coord_smooth hu _).continuousAt.eventually_ne he] with y hy
      exact lineCoords_dir P hy i
    have h2 : (fun y => P y (e (some i))) =ᶠ[𝓝 a]
        fun y => c y (.inr i) + c y (.inl i) * P y (e none) :=
      Eventually.of_forall fun y => lineCoords_point e P u y i
    refine ⟨(taylorAt_congr v h1).trans (taylorAt_mul v (hd _) (coord_smooth hu _)),?_⟩
    exact (taylorAt_congr v h2).trans
      ((taylorAt_add v (hd _) ((hd _).mul (coord_smooth hp _))).trans
        (congrArg (C' (.inr i) + ·) (taylorAt_mul v (hd _) (coord_smooth hp _))))
  · have hm : (Matrix.of fun i j => constantCoeff (pderiv j (C' i))) = 1 := by
      ext i j
      rw [Matrix.of_apply,show C' i = taylorAt v a (fun y => c y i) from rfl,taylorAt_partial v (hd i) j,
        taylorAt_center,dirDiff,fderiv_apply (hc.differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply,show fderiv ℝ c a (v j) = coordDir j from hv j]
      change coordDir j i = _
      simp [coordDir,Pi.single_apply,Matrix.one_apply]
    rw [hm,Matrix.det_one]
    exact one_ne_zero

theorem Chart.formal_full (h : Domain ∞ Ω) (hp : Chart ∞ Ω U p) (hx : x ∈ U) :
    ∃ v : Vars n → E (2*(n+1)-2),
      Full (vectorTaylor v x (pos ∘ p)) (vectorTaylor v x (vel ∘ p)) := by
  have hs := (hp.section_near hx).self_of_nhds
  obtain ⟨e,he⟩ := axes_of_ne_zero (norm_ne_zero_iff.mp (hs.2.1.trans_ne one_ne_zero))
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  exact formal_full_of_surjective (pos_smooth.contDiffAt.comp x hd)
    (vel_smooth.contDiffAt.comp x hd) he (hp.line_surjective h hx he)

end Ivrii
