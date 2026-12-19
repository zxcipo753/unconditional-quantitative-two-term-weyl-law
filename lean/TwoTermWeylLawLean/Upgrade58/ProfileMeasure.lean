module
public import TwoTermWeylLawLean.Upgrade58.CompactProfile
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def deviations (Ω : Set (V d)) (R : Spectrum d) (K : Set ℝ) (ε r : ℝ) :=
  {x ∈ Ω | ∃ s ∈ K, ∃ c : Cut, ε < |fluctuation R x r c s - a d*(d*s)|}

theorem deviations_open (ho : IsOpen Ω) (hR : Realization Ω D U R)
    (K : Set ℝ) (ε r : ℝ) : IsOpen (deviations Ω R K ε r) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx,s,hs,c,hc⟩
  have hd : ContinuousOn (diagonal R c (r+s)) Ω := by
    simp_rw [show diagonal R c (r+s) = fun y =>
        ∑ j ∈ (hR.finite c (r+s)).toFinset, ‖(R.φ j).f y‖^2 from
      funext fun y => diagonal_finite c (r+s) y (hR.finite c _)]
    exact continuousOn_finsetSum _ fun j _ => (hR.1 j).2.continuousOn.norm.pow _
  have he : ContinuousAt (fun y => |fluctuation R y r c s - a d*(d*s)|) x :=
    ((((hd.continuousAt (ho.mem_nhds hx)).sub continuousAt_const).div_const _).sub
      continuousAt_const).abs
  filter_upwards [ho.mem_nhds hx,he.eventually (lt_mem_nhds hc)] with y hy hy'
  exact ⟨hy,s,hs,c,hy'⟩

/-- For every compact frequency window the volume of the exceptional set
tends to zero along the full real parameter. -/
theorem profile_in_measure (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R)
    {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r => (dx Ω).real (deviations Ω R K ε r)) atTop (𝓝 0) := by
  have := finite_dx hΩ.2.2.2.1
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨n,hn,he⟩ := local_profile hΩ hD hS hc hl ht hR hu
  refine ⟨n,?_⟩
  let E := fun j => deviations Ω R K ε (u (n j))
  have hm (j) : MeasurableSet (E j) := (deviations_open hΩ.2.2.1 hR K ε _).measurableSet
  have hi : ∀ᵐ x ∂dx Ω, Tendsto (fun j => (E j).indicator (1 : V d → ℝ) x)
      atTop (𝓝 0) := by
    filter_upwards [he] with x hx
    have hh := compact_profile hR (x:=x) (hu.comp hn.tendsto_atTop)
      (fun s => hx .closed s (fun _ => s) tendsto_const_nhds) hK hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hh] with j hj
    refine (indicator_of_notMem ?_ _).symm
    rintro ⟨_,s,hs,c,hc'⟩
    exact hc'.not_ge (hj s hs c).le
  have he' := tendsto_integral_of_dominated_convergence (μ:=dx Ω)
    (F:=fun j => (E j).indicator (1 : V d → ℝ)) (f:=fun _ => 0) (fun _ => 1)
    (fun j => aestronglyMeasurable_const.indicator (hm j)) (integrable_const 1)
    (fun j => Eventually.of_forall fun x => by simp [indicator]; split <;> simp) hi
  simp only [integral_indicator_one (hm _),integral_zero] at he'
  exact he'

end Weyl.Upgrade58.NonlocalRobinTraceNorm

