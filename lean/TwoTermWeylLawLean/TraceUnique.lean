module

public import TwoTermWeylLawLean.TraceGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexConjugate ComplexInnerProductSpace

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

theorem zero_gradient (hΩ : Domain Ω) {u : traceGraph Ω} (hu : u.val.1 none = 0)
    (i : Fin d) : u.val.1 (some i) = 0 := by
  have ho := hΩ.2.2.1
  have := finite_dx hΩ.2.2.2.1
  have hi : IntegrableOn (⇑(u.val.1 (some i))) Ω :=
    (Lp.memLp _).integrable (by norm_num)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
  intro g hg _ hs
  let φ : Func d := fun x => g x
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hg
  have h := u.property i φ hφ
  rw [hu,inner_zero_right,add_zero,wallTest_eq hΩ i hφ.continuous,
    test_eq (bounded_memLp ho hΩ.2.2.2.1 hφ.continuous)] at h
  have hz : (∫ y, u.val.2 y * φ y * weight Ω i y ∂area Ω) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [wall_ae Ω] with y hy
    have hn := outside_frontier ho hy
    simp [φ,image_eq_zero_of_notMem_tsupport (mt (@hs y) hn)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)])]
  simpa [dx,φ,← Complex.coe_smul,smul_eq_mul,mul_comm] using h.trans hz

theorem zero_trace (hΩ : Domain Ω) {u : traceGraph Ω} (hu : u.val.1 none = 0) :
    u.val.2 = 0 := by
  have := area_finite hΩ
  have h (i : Fin d) : ∀ᵐ y ∂area Ω, u.val.2 y * weight Ω i y = 0 := by
    have hi : Integrable (fun y => u.val.2 y * weight Ω i y) (area Ω) := by
      have hw := test_mem hΩ i (continuous_const (y := (1:ℂ)))
      simp only [one_mul] at hw
      exact (Lp.memLp u.val.2).integrable_mul hw
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
    intro g hg _
    let φ : Func d := fun x => g x
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hg
    have he := u.property i φ hφ
    rw [hu,zero_gradient hΩ hu i,inner_zero_right,inner_zero_right,add_zero,
      wallTest_eq hΩ i hφ.continuous] at he
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) he.symm
    simp only [φ,← Complex.coe_smul,smul_eq_mul]
    ring
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [wall_ae Ω,ae_all_iff.mpr h] with y hy hh
  change u.val.2 y = 0
  by_contra hn
  have hz : normal Ω y = 0 := by
    ext i
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (hh i)).resolve_left hn)
  simpa [hz] using normal_norm hΩ hy

/-- On the image of the weak graph the trace is determined by the L² class.
The algebraic extension away from that image is used only on finite spans.
This assertion makes no continuity claim in the ambient L² norm. -/
theorem trace_linear (hΩ : Domain Ω) :
    ∃ Γ : Space Ω →ₗ[ℂ] SpaceY Ω, ∀ v : Field d, ∀ hv : H1 Ω v,
      Γ (hv.1.toLp v.f) = hv.2.1.toLp v.tr := by
  let f : traceGraph Ω →ₗ[ℂ] Space Ω :=
    { toFun := fun u => u.val.1 none
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let g : traceGraph Ω →ₗ[ℂ] SpaceY Ω :=
    { toFun := fun u => u.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    rw [LinearMap.ker_rangeRestrict]
    exact fun u hu => LinearMap.mem_ker.mpr (zero_trace hΩ (u := u) (LinearMap.mem_ker.mp hu))
  let T := (f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict) ⟨g,h⟩
  obtain ⟨Γ,hΓ⟩ := T.exists_extend
  refine ⟨Γ,fun v hv => ?_⟩
  let u : traceGraph Ω := ⟨_,mem_traceGraph hΩ hv⟩
  change (Γ.comp (LinearMap.range f).subtype) (f.rangeRestrict u) = g u
  rw [hΓ]
  exact LinearMap.equivOfSurjective_apply _ _

end Weyl.Boundary
