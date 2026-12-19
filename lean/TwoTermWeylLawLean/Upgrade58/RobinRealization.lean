module

public import TwoTermWeylLawLean.RobinEigen
public import TwoTermWeylLawLean.FormMinMax
public import TwoTermWeylLawLean.Upgrade58.RobinBandRealization

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- Complete weak spectral data, including interior regularity, for a bounded
boundary operator. No ordering of the eigenvalues is imposed. -/
def Realization (Ω D : Set (V d)) (T : Operator Ω) (S : Spectrum d) : Prop :=
  ModeBasis Ω (fun μ u => Mode Ω D T μ u ∧ ContDiffOn ℝ ∞ u.f Ω) S

theorem realization (hΩ : Domain Ω) (D : Set (V d)) (ht : T.IsSymmetric) :
    ∃ S, Realization Ω D T S := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨a,A,ha,hA,hc⟩ := mixed_form hΩ hg D T ht
  have := mixed_complete hΩ G D
  unfold Realization
  refine mode_basis (H := mixedSpace G D) hΩ (entry G D)
    ((compact_inc hΩ).comp_clm (toBulk G D)) (fun _ h => entry_total hΩ hg h)
    A hA hc a ?_
  intro μ u hu
  obtain ⟨v,hv,hs,hf⟩ := robin_smooth hΩ hg ha hu
  exact ⟨v,⟨hv,hs⟩,hf⟩

theorem multiplier_iff {σ : V d → ℝ} (hD : MeasurableSet D)
    (he : ∀ x : SpaceY Ω, ⇑(T x) =ᵐ[area Ω] fun y => (σ y : ℂ) * x y) :
    Realization Ω D T S ↔ BasisFor Ω D σ S := by
  constructor
  · exact fun h => ⟨fun i => scalar_of_mode hD he (h.1 i).1 (h.1 i).2,h.2⟩
  · exact fun h => ⟨fun i => ⟨mode_of_multiplier hD he (h.1 i),(h.1 i).2.1⟩,h.2⟩

variable {G : bulk Ω →L[ℂ] SpaceY Ω} {a : ℝ} {A : mixedSpace G D →L[ℂ] mixedSpace G D}

theorem mode_form (hΩ : Domain Ω) (hg : IsTrace Ω G) (ha : MixedForm G D T a A)
    {μ : ℝ} {u : Field d} (hu : Mode Ω D T μ u) (w : mixedSpace G D) :
    ⟪w,A (insertField hΩ hg hu.choose)⟫ =
      ((μ+a : ℝ) : ℂ) * ⟪entry G D w,entry G D (insertField hΩ hg hu.choose)⟫ := by
  let v : Field d := ⟨entry G D w,fun i => w.val (some i),wallMap G D w⟩
  have hv : Essential Ω D v :=
    ⟨h1_of_trace hΩ ⟨_,hg (toBulk G D w)⟩ EventuallyEq.rfl,mixed_mem w⟩
  have ht : traceY hv.1 = wallMap G D w := Lp.ext hv.1.2.1.coeFn_toLp
  let y := insertField hΩ hg hu.choose
  have hy : wallMap G D y = traceY hu.choose.1 := hg.field hΩ hu.choose.1
  have h1 : ⟪entry G D w,entry G D y⟫ = pair Ω u.f v.f := by
    rw [inner_pair]
    exact pair_congr hu.choose.1.1.coeFn_toLp EventuallyEq.rfl
  have h2 : ⟪w,y⟫ = ⟪entry G D w,entry G D y⟫ + ∑ i, pair Ω (u.g i) (v.g i) := by
    change ⟪w.val,y.val⟫ = _
    rw [PiLp.inner_apply,Fintype.sum_option]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [inner_pair]
    exact pair_congr (hu.choose.1.2.2 i).1.coeFn_toLp EventuallyEq.rfl
  have h := hu.choose_spec v hv
  rw [ht] at h
  rw [ha,h2,hy,h1,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination h

theorem Realization.decomposition (hS : Realization Ω D T S)
    (hΩ : Domain Ω) (hg : IsTrace Ω G) (ha : MixedForm G D T a A) :
    Decomposition (entry G D) A (fun i => S.μ i + a)
      (fun i => insertField hΩ hg (hS.1 i).1.choose) := by
  refine ⟨orthonormal_iff_ite.mpr ?_,?_,fun i => mode_form hΩ hg ha (hS.1 i).1⟩
  · intro i j
    change ⟪fieldL2 (hS.1 i).1.choose.1,fieldL2 (hS.1 j).1.choose.1⟫ = _
    rw [field_inner,hS.2.1]
    simp only [eq_comm]
  · intro x hx
    apply Lp.ext
    refine EventuallyEq.trans (hS.2.2.1 x (Lp.memLp x) ?_) (Lp.coeFn_zero _ _ _).symm
    intro i
    specialize hx i
    rw [inner_pair] at hx
    exact (pair_congr EventuallyEq.rfl (hS.1 i).1.choose.1.1.coeFn_toLp.symm).trans hx

end Weyl.Upgrade58.NonlocalRobinTraceNorm
