module
public import TwoTermWeylLawLean.R9Ivrii.TaylorVector
public import TwoTermWeylLawLean.R9Ivrii.ImpactForm

/-! ## Axis-aligned coordinates for an actual impact

We choose the omitted coordinate independently at every contact.
The parameter of the vertical line is absolute height. -/

@[expose] public section
noncomputable section
open Filter Set Ivrii.Formal
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {n : ℕ} {Ω : Set (E (n+1))} {p : E (n+1)}

theorem axes_of_ne_zero (hp : p ≠ 0) : ∃ e : Axes n, p (e none) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! he
    exact hp (by ext j; exact he j)
  let e : Axes n := Fintype.equivOfCardEq (by simp [Axis])
  exact ⟨e.trans (Equiv.swap (e none) i),by simpa only [Equiv.trans_apply,Equiv.swap_apply_left] using hi⟩

def horizontal (e : Axes n) (p : E (n+1)) : Fin n → ℝ := fun i => p (e (some i))

theorem horizontal_smooth (e : Axes n) (p : E (n+1)) :
    ContDiffAt ℝ ∞ (horizontal e) p :=
  contDiffAt_pi.mpr fun i => coord_smooth contDiffAt_id (e (some i))

def axisVec (i : Axis n) : E (n+1) := EuclideanSpace.single i 1

theorem axis_inner (i : Axis n) (p : E (n+1)) : ⟪axisVec i,p⟫ = p i := by
  simp [axisVec,EuclideanSpace.inner_single_left]

def basePlane (e : Axes n) : (Fin n → ℝ) →L[ℝ] E (n+1) :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (axisVec (e (some i)))

theorem basePlane_apply (e : Axes n) (b : Fin n → ℝ) :
    basePlane e b = ∑ i, b i • axisVec (e (some i)) := by
  simp [basePlane]

theorem basePlane_none (e : Axes n) (b : Fin n → ℝ) : basePlane e b (e none) = 0 := by
  rw [← axis_inner,basePlane_apply,inner_sum]
  simp only [real_inner_smul_right,axis_inner]
  simp [axisVec]

theorem basePlane_some (e : Axes n) (b : Fin n → ℝ) (i : Fin n) :
    basePlane e b (e (some i)) = b i := by
  rw [← axis_inner,basePlane_apply,inner_sum]
  simp only [real_inner_smul_right,axis_inner]
  simp [axisVec,PiLp.single_apply]

theorem basePlane_dir (e : Axes n) (i : Fin n) :
    basePlane e (coordDir i) = axisVec (e (some i)) := by
  rw [basePlane_apply]
  simp [coordDir,Pi.single_apply]

def verticalLine (e : Axes n) (b : Fin n → ℝ) := state (basePlane e b) (axisVec (e none))

theorem vertical_smooth (e : Axes n) : ContDiff ℝ ∞ (verticalLine e) :=
  WithLp.contDiff_toLp.comp ((basePlane e).contDiff.prodMk contDiff_const)

theorem vertical_identity (e : Axes n) (p : E (n+1)) :
    ray (verticalLine e (horizontal e p)) (p (e none)) = p := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i <;> simp [ray,verticalLine,pos_state,vel_state,basePlane_none,basePlane_some,
    horizontal,axisVec]

def graphPoint (e : Axes n) (H : (Fin n → ℝ) → ℝ) (b : Fin n → ℝ) :=
  basePlane e b + H b • axisVec (e none)

structure LocalGraph (Ω : Set (E (n+1))) (p : E (n+1)) (e : Axes n)
    (H : (Fin n → ℝ) → ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ H (horizontal e p)
  onGraph : ∀ᶠ b in 𝓝 (horizontal e p), graphPoint e H b ∈ frontier Ω
  height : ∀ᶠ y in 𝓝 p, y ∈ frontier Ω → H (horizontal e y) = y (e none)

theorem Domain.graph_at (h : Domain ∞ Ω) (hp : p ∈ frontier Ω) :
    ∃ e : Axes n, ∃ H, LocalGraph Ω p e H := by
  obtain ⟨e,he⟩ := axes_of_ne_zero (norm_ne_zero_iff.mp ((h.normal_unit hp).trans_ne one_ne_zero))
  let b := horizontal e p
  let t := p (e none)
  have hv := vertical_identity e p
  have ht : ray (verticalLine e b) t ∈ frontier Ω := hv.symm ▸ hp
  have hn : ⟪normal Ω (ray (verticalLine e b) t),vel (verticalLine e b)⟫ ≠ 0 := by
    rw [show ray (verticalLine e b) t = p from hv,real_inner_comm]
    exact (axis_inner _ _).trans_ne he
  obtain ⟨τ,hτ,hs,hh⟩ := implicit_hit h ht hn
  let H := τ ∘ verticalLine e
  have hc : ContDiffAt ℝ ∞ H b := hs.comp b (vertical_smooth _).contDiffAt
  refine ⟨e,H,hc,?_,?_⟩
  · have he' : Tendsto (fun y => (verticalLine e y,H y)) (𝓝 b) (𝓝 (verticalLine e b,t)) := by
      rw [← hτ]
      exact ((vertical_smooth e).continuous.continuousAt.prodMk_nhds hc.continuousAt)
    filter_upwards [he'.eventually hh] with y hy
    exact hy.mpr rfl
  · have hc' : ContinuousAt (fun y => (verticalLine e (horizontal e y),y (e none))) p :=
      ((vertical_smooth e).continuous.continuousAt.comp
        (horizontal_smooth e p).continuousAt).prodMk_nhds
          (coord_smooth contDiffAt_id (e none)).continuousAt
    filter_upwards [hc'.eventually hh] with y hy
    exact fun h' => hy.mp ((vertical_identity e y).symm ▸ h')

end Ivrii
