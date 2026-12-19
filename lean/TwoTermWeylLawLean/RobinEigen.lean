module

public import TwoTermWeylLawLean.RobinForm

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {G : bulk Ω →L[ℂ] SpaceY Ω}
variable {T : Operator Ω} {a μ : ℝ} {A : mixedSpace G D →L[ℂ] mixedSpace G D}

theorem weak_robin_pair (hΩ : Domain Ω) (hg : IsTrace Ω G)
    (ha : MixedForm G D T a A) {u : mixedSpace G D}
    (hu : ∀ v, ⟪v,A u⟫ = ((μ+a : ℝ) : ℂ) * ⟪entry G D v,entry G D u⟫)
    {v : Field d} (hv : Essential Ω D v) :
    (∑ i, pair Ω (u.val (some i)) (v.g i)) +
      ⟪traceY hv.1,T (wallMap G D u)⟫ = (μ : ℂ) * pair Ω (entry G D u) v.f := by
  let w := insertField hΩ hg hv
  have h := hu w
  have he : wallMap G D w = traceY hv.1 := hg.field hΩ hv.1
  have h1 : ⟪entry G D w,entry G D u⟫ = pair Ω (entry G D u) v.f := by
    rw [inner_pair]
    exact pair_congr EventuallyEq.rfl hv.1.1.coeFn_toLp
  have h2 : ⟪w,u⟫ = ⟪entry G D w,entry G D u⟫ + ∑ i, pair Ω (u.val (some i)) (v.g i) := by
    change ⟪w.val,u.val⟫ = _
    rw [PiLp.inner_apply,Fintype.sum_option]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [inner_pair]
    exact pair_congr EventuallyEq.rfl (hv.1.2.2 i).1.coeFn_toLp
  rw [ha,h2,he,h1,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one] at h
  linear_combination h

theorem robin_smooth (hΩ : Domain Ω) (hg : IsTrace Ω G)
    (ha : MixedForm G D T a A) {u : mixedSpace G D}
    (hu : ∀ v, ⟪v,A u⟫ = ((μ+a : ℝ) : ℂ) * ⟪entry G D v,entry G D u⟫) :
    ∃ v, Mode Ω D T μ v ∧ ContDiffOn ℝ ∞ v.f Ω ∧ v.f =ᵐ[dx Ω] entry G D u := by
  have hi : InteriorMode Ω μ (toBulk G D u) := by
    intro v hv
    have hz := hv.2
    rw [area,Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl] at hz
    have he : Essential Ω D v := ⟨hv.1,ae_restrict_of_ae hz⟩
    have he' : traceY hv.1 = 0 := by
      apply Lp.ext
      refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
      filter_upwards [hv.1.2.1.coeFn_toLp,hz] with x hx hx'
      exact hx.trans hx'
    have hh := weak_robin_pair hΩ hg ha hu he
    rw [he',inner_zero_left,add_zero] at hh
    exact hh
  obtain ⟨f,hf,hs⟩ := bulk_smooth hΩ hi
  have hh := h1_of_trace hΩ ⟨_,hg (toBulk G D u)⟩ (f := f) hf
  let v : Field d := ⟨f,fun i => u.val (some i),wallMap G D u⟩
  have hv : Essential Ω D v := ⟨hh,mixed_mem u⟩
  have ht : traceY hv.1 = wallMap G D u := Lp.ext hv.1.2.1.coeFn_toLp
  refine ⟨v,⟨hv,fun w hw => ?_⟩,hs,hf⟩
  rw [ht]
  exact (weak_robin_pair hΩ hg ha hu hw).trans
    (congrArg ((μ:ℂ) * ·) (pair_congr hf.symm EventuallyEq.rfl))

theorem scalar_of_mode {σ : V d → ℝ} (hD : MeasurableSet D)
    (he : ∀ x : SpaceY Ω, ⇑(T x) =ᵐ[area Ω] fun y => (σ y : ℂ) * x y)
    {u : Field d} (hu : Mode Ω D T μ u) (hs : ContDiffOn ℝ ∞ u.f Ω) :
    ScalarMode Ω D σ μ u := by
  obtain ⟨hu,h⟩ := hu
  refine ⟨hu,hs,fun v hv => ?_⟩
  rw [← h v hv,L2.inner_def]
  apply congrArg (fun z : ℂ => (∑ i, pair Ω (u.g i) (v.g i)) + z)
  have hz := (ae_restrict_iff' hD).mp hu.2
  rw [← integral_indicator (isClosed_frontier.measurableSet.diff hD)]
  apply integral_congr_ae
  filter_upwards [he (traceY hu.1),hu.1.2.1.coeFn_toLp,hv.1.2.1.coeFn_toLp,hz,wall_ae Ω]
    with y hy h₁ h₂ h₃ h₄
  change _ = T (traceY hu.1) y * conj (traceY hv.1 y)
  rw [hy]
  unfold traceY
  rw [h₁,h₂]
  by_cases hy' : y ∈ D
  · simp [hy',h₃ hy']
  · rw [indicator_of_mem (show y ∈ frontier Ω \ D from ⟨h₄,hy'⟩)]

theorem robin_basis (hΩ : Domain Ω) (hD : MeasurableSet D)
    {σ : V d → ℝ} (hσ : MemLp σ ⊤ (area Ω)) : ∃ S, BasisFor Ω D σ S := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨T,ht,_,he⟩ := multiplier hσ
  obtain ⟨a,A,ha,hA,hc⟩ := mixed_form hΩ hg D T ht
  have := mixed_complete hΩ G D
  refine form_basis (H := mixedSpace G D) hΩ (entry G D)
    ((compact_inc hΩ).comp_clm (toBulk G D)) (fun _ h => entry_total hΩ hg h)
    A hA hc a ?_
  intro μ u hu
  obtain ⟨v,hv,hs,hf⟩ := robin_smooth hΩ hg ha hu
  exact ⟨v,scalar_of_mode hD he hv hs,hf⟩

end Weyl.Boundary
