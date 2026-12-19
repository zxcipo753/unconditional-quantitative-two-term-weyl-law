module

public import TwoTermWeylLawLean.TraceUnique

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ}

abbrev Operator (Ω : Set (V d)) := SpaceY Ω →L[ℂ] SpaceY Ω

theorem multiplier (hσ : MemLp σ ⊤ (area Ω)) :
    ∃ T : Operator Ω, T.IsSymmetric ∧ ‖T‖ ≤ lpNorm σ ⊤ (area Ω) ∧
      ∀ x : SpaceY Ω, ⇑(T x) =ᵐ[area Ω] fun y => (σ y : ℂ) * x y := by
  let M := lpNorm σ ⊤ (area Ω)
  let f := fun (x : SpaceY Ω) y => (σ y : ℂ) * x y
  have h (x : SpaceY Ω) : ∀ᵐ y ∂area Ω, ‖f x y‖ ≤ M * ‖x y‖ := by
    filter_upwards [ae_le_lpNorm_exponent_top hσ] with y hy
    rw [show f x y = (σ y : ℂ) * x y from rfl,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hi (x : SpaceY Ω) : MemLp (f x) 2 (area Ω) :=
    MemLp.of_le_mul (Lp.memLp x)
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hσ.aestronglyMeasurable).mul (Lp.memLp x).aestronglyMeasurable) (h x)
  let t := fun x => (hi x).toLp (f x)
  have ht (x) : ⇑(t x) =ᵐ[area Ω] f x := (hi x).coeFn_toLp
  let A : SpaceY Ω →ₗ[ℂ] SpaceY Ω :=
    { toFun := t
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [ht (x+y),Lp.coeFn_add x y,Lp.coeFn_add (t x) (t y),ht x,ht y]
          with z ha hb hc hd he
        rw [ha,hc,Pi.add_apply,hd,he]
        simp only [f,hb,Pi.add_apply,mul_add]
      map_smul' := by
        intro a x
        apply Lp.ext
        change ⇑(t (a • x)) =ᵐ[area Ω] ⇑(a • t x)
        filter_upwards [ht (a • x),Lp.coeFn_smul a x,Lp.coeFn_smul a (t x),ht x]
          with z ha hb hc hd
        rw [ha,hc,Pi.smul_apply,hd]
        simp [f,hb,mul_left_comm] }
  have hA (x) : ‖A x‖ ≤ M * ‖x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht x,h x] with y hy hy'
    exact (congrArg norm hy).le.trans hy'
  let T := A.mkContinuous M hA
  have he (x : SpaceY Ω) : ⇑(T x) =ᵐ[area Ω] f x := ht x
  refine ⟨T,?_,T.opNorm_le_bound lpNorm_nonneg hA,he⟩
  intro x y
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he x,he y] with z hx hy
  change y z * conj (T x z) = T y z * conj (x z)
  rw [hx,hy]
  simp [f,mul_left_comm,mul_assoc]

def traceY {v : Field d} (h : H1 Ω v) := h.2.1.toLp v.tr

/-- Weak mode equation for a bounded boundary operator, with the essential
condition imposed before taking traces. -/
def Mode (Ω D : Set (V d)) (T : Operator Ω) (ν : ℝ) (u : Field d) : Prop :=
  ∃ hu : Essential Ω D u, ∀ v, ∀ hv : Essential Ω D v,
    (∑ i, pair Ω (u.g i) (v.g i)) + ⟪traceY hv.1,T (traceY hu.1)⟫ =
      (ν : ℂ) * pair Ω u.f v.f

theorem mode_of_multiplier (hD : MeasurableSet D) {T : Operator Ω}
    (he : ∀ x : SpaceY Ω, ⇑(T x) =ᵐ[area Ω] fun y => (σ y : ℂ) * x y)
    {ν : ℝ} {u : Field d} (hu : ScalarMode Ω D σ ν u) :
    Mode Ω D T ν u := by
  refine ⟨hu.1,fun v hv => ?_⟩
  rw [← hu.2.2 v hv,L2.inner_def]
  apply congrArg (fun z : ℂ => (∑ i, pair Ω (u.g i) (v.g i)) + z)
  have hz : ∀ᵐ y ∂area Ω, y ∈ D → u.tr y = 0 := by
    exact (ae_restrict_iff' hD).mp hu.1.2
  have hf : ∀ᵐ y ∂area Ω, y ∈ frontier Ω := wall_ae Ω
  rw [← integral_indicator (isClosed_frontier.measurableSet.diff hD)]
  apply integral_congr_ae
  filter_upwards [he (traceY hu.1.1),hu.1.1.2.1.coeFn_toLp,hv.1.2.1.coeFn_toLp,hz,hf]
    with y hy h₁ h₂ h₃ h₄
  change T (traceY hu.1.1) y * conj (traceY hv.1 y) = _
  rw [hy]
  unfold traceY
  rw [h₁,h₂]
  by_cases h : y ∈ D
  · simp [h,h₃ h]
  · rw [indicator_of_mem (show y ∈ frontier Ω \ D from ⟨h₄,h⟩)]

theorem cross_identity {T : Operator Ω} {s ν : ℝ} {g f : Field d}
    (hg : ScalarMode Ω D 0 (s^2) g) (hf : Mode Ω D T ν f) :
    ∃ h : Essential Ω D f, ((s^2 - ν : ℝ) : ℂ) * pair Ω f.f g.f =
      -⟪traceY hg.1.1,T (traceY h.1)⟫ := by
  obtain ⟨h,hf⟩ := hf
  refine ⟨h,?_⟩
  have he := congrArg (fun z : ℂ => conj z) (hg.2.2 f h)
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero,
    map_sum,pair_swap,map_mul,Complex.conj_ofReal] at he
  specialize hf g hg.1
  rw [he] at hf
  rw [Complex.ofReal_sub,sub_mul,← hf]
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm
