module

public import TwoTermWeylLawLean.DirichletFourier
public import TwoTermWeylLawLean.PolarVolume

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric FourierTransform
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl.Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

open scoped ComplexInnerProductSpace

abbrev Data (Ω : Set (V d)) := PiLp 2 (fun _ : Option (Fin d) => Space Ω)

def test (Ω : Set (V d)) (φ : Func d) : Space Ω := by
  classical
  exact if h : MemLp φ 2 (dx Ω) then h.star.toLp _ else 0

theorem inner_pair (u v : Space Ω) : ⟪v,u⟫ = pair Ω u v := by
  rw [L2.inner_def]
  rfl

theorem test_eq {φ : Func d} (hφ : MemLp φ 2 (dx Ω)) (u : Space Ω) :
    ⟪test Ω φ,u⟫ = ∫ x, u x * φ x ∂dx Ω := by
  rw [inner_pair,test,dite_eq_left hφ,pair]
  apply integral_congr_ae
  filter_upwards [hφ.star.coeFn_toLp] with x hx
  rw [hx]
  simp

/-- The closed graph uses all smooth tests, including those crossing the boundary. -/
def graph (Ω : Set (V d)) : Submodule ℂ (Data Ω) where
  carrier := {u | ∀ i : Fin d, ∀ φ : Func d, ContDiff ℝ ∞ φ →
    ⟪test Ω φ,u (some i)⟫ + ⟪test Ω (partialAt i φ),u none⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i φ hφ
    simp only [PiLp.add_apply, inner_add_right, add_add_add_comm _ _ ⟪test Ω (partialAt i φ),u none⟫,
      hu i φ hφ, hv i φ hφ, add_zero]
  smul_mem' := by
    intro c u hu i φ hφ
    simp only [PiLp.smul_apply, inner_smul_right, ← mul_add, hu i φ hφ, mul_zero]

theorem graph_closed (Ω : Set (V d)) : IsClosed (graph Ω : Set (Data Ω)) := by
  change IsClosed {u : Data Ω | ∀ i : Fin d, ∀ φ : Func d, ContDiff ℝ ∞ φ →
    ⟪test Ω φ,u (some i)⟫ + ⟪test Ω (partialAt i φ),u none⟫ = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

instance completeGraph (Ω : Set (V d)) : CompleteSpace (graph Ω) :=
  (graph_closed Ω).completeSpace_coe

def incl (Ω : Set (V d)) : graph Ω →L[ℂ] Space Ω :=
  (PiLp.proj 2 _ none).comp (graph Ω).subtypeL

theorem graph_weak (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : graph Ω)
    (i : Fin d) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, u.val (some i) x * φ x ∂dx Ω) +
      (∫ x, incl Ω u x * partialAt i φ x ∂dx Ω) = 0 := by
  rw [← test_eq (bounded_memLp ho hb hφ.continuous),
    ← test_eq (bounded_memLp ho hb (smooth_partial hφ i).continuous)]
  exact u.property i φ hφ

theorem essential_of_graph (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : graph Ω)
    {f : Func d} (hf : f =ᵐ[dx Ω] incl Ω u) :
    Essential Ω (frontier Ω) ⟨f, fun i => u.val (some i), 0⟩ := by
  refine ⟨⟨(Lp.memLp _).ae_eq hf.symm, MemLp.zero, fun i => ⟨Lp.memLp _,?_⟩⟩,
    Eventually.of_forall fun _ => rfl⟩
  intro φ hφ
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  have h1 := (Lp.memLp (u.val (some i))).integrable_mul (bounded_memLp ho hb hφ.continuous)
  have h2 := ((Lp.memLp _).ae_eq hf.symm).integrable_mul
    (bounded_memLp ho hb (smooth_partial hφ i).continuous)
  change (∫ x, u.val (some i) x * φ x + f x * partialAt i φ x ∂dx Ω) = 0
  simp only [Pi.mul_def] at h1 h2
  rw [integral_add h1 h2, ← graph_weak ho hb u i hφ]
  exact congrArg (_ + ·) (integral_congr_ae (hf.mul (EventuallyEq.rfl)))

def liftData {v : Field d} (hv : H1 Ω v) : Data Ω :=
  WithLp.toLp 2 fun j => match j with
    | none => hv.1.toLp v.f
    | some i => (hv.2.2 i).1.toLp (v.g i)

theorem lift_mem (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {v : Field d}
    (hv : Essential Ω (frontier Ω) v) : liftData hv.1 ∈ graph Ω := by
  intro i φ hφ
  have h := (hv.1.2.2 i).2 φ hφ
  have hz := hv.2
  rw [area,Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl] at hz
  have hz' : (∫ y, v.tr y * φ y * ((normal Ω y i : ℝ) : ℂ) ∂area Ω) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with y hy
    simp [hy]
  have hi : Integrable (fun x => v.g i x * φ x) (dx Ω) :=
    (hv.1.2.2 i).1.integrable_mul (bounded_memLp ho hb hφ.continuous)
  have hj : Integrable (fun x => v.f x * fderiv ℝ φ x (axis i)) (dx Ω) :=
    hv.1.1.integrable_mul (bounded_memLp ho hb (smooth_partial hφ i).continuous)
  rw [hz',integral_add hi hj] at h
  rw [test_eq (bounded_memLp ho hb hφ.continuous),
    test_eq (bounded_memLp ho hb (smooth_partial hφ i).continuous)]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) h
  · exact integral_congr_ae ((hv.1.2.2 i).1.coeFn_toLp.mul EventuallyEq.rfl)
  · exact integral_congr_ae (hv.1.1.coeFn_toLp.mul EventuallyEq.rfl)

def liftField (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {v : Field d}
    (hv : Essential Ω (frontier Ω) v) : graph Ω :=
  ⟨liftData hv.1,lift_mem ho hb hv⟩

theorem incl_lift (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {v : Field d}
    (hv : Essential Ω (frontier Ω) v) :
    ⇑(incl Ω (liftField ho hb hv)) =ᵐ[dx Ω] v.f := hv.1.1.coeFn_toLp

theorem pair_congr {u v u' v' : Func d} (hu : u =ᵐ[dx Ω] u') (hv : v =ᵐ[dx Ω] v') :
    pair Ω u v = pair Ω u' v' := by
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx,hy]

theorem incl_total (hΩ : Domain Ω) {u : Space Ω}
    (h : ∀ v : graph Ω, ⟪incl Ω v,u⟫ = 0) : u = 0 := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  have := finite_dx hb
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  have hi : IntegrableOn (⇑u) Ω := (Lp.memLp u).integrable (by norm_num)
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
  intro g hg _ hs
  let φ : Func d := fun x => g x
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hg
  have hz : ∀ y ∈ frontier Ω, φ y = 0 := by
    intro y hy
    have hy' : y ∉ Ω := by simpa [ho.interior_eq] using hy.2
    simp [φ, image_eq_zero_of_notMem_tsupport (mt (@hs y) hy')]
  have he := smooth_essential ho hb (Impact.wall_null hΩ) hφ hz
  specialize h (liftField ho hb he)
  rw [inner_pair, pair_congr (EventuallyEq.rfl) (incl_lift ho hb he)] at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)])]
  simpa [pair, smoothField, φ, dx, ← Complex.coe_smul, smul_eq_mul, mul_comm] using h

end Weyl.Dirichlet
