module
public import TwoTermWeylLawLean.R5Shared

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

open Windows

theorem collar_split {δ : ℝ} (hδ : 0 < δ) (Ω : Set (V d))
    {w : V d → ℝ} (hw : ContDiff ℝ ∞ w) (hp : ∀ x ∈ closure Ω, 0 ≤ w x) :
    ∃ u v : V d → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      tsupport u ⊆ Ω ∧ (∀ x, δ ≤ infDist x Ωᶜ → v x = 0) ∧
      (∀ x ∈ closure Ω, 0 ≤ v x) ∧ u+v = w := by
  have hd := continuous_infDist_pt Ωᶜ
  obtain ⟨j,hj,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    (isOpen_lt (continuous_const (y:=δ/2)) hd)
    (isClosed_le (continuous_const (y:=δ)) hd)
    (fun _ hx => lt_of_lt_of_le (half_lt_self hδ) hx)
  refine ⟨w*j,w-w*j,hw.mul hj,hw.sub (hw.mul hj),?_,?_,?_,add_sub_cancel _ _⟩
  · refine (show tsupport (w*j) ⊆ tsupport j from tsupport_mul_subset_right).trans ?_
    rw [tsupport,hs]
    intro x hx
    have hh : δ/2 ≤ infDist x Ωᶜ :=
      closure_minimal (fun _ hy => le_of_lt hy) (isClosed_le continuous_const hd) hx
    by_contra h
    rw [infDist_zero_of_mem (show x ∈ Ωᶜ from h)] at hh
    linarith
  · intro x hx
    rw [Pi.sub_apply,Pi.mul_apply,(he x).mp hx,mul_one,sub_self]
  intro x hx
  exact sub_nonneg.mpr (mul_le_of_le_one_right (hp x hx) (hb (mem_range_self x)).2)

theorem tests_add (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    {u v : V d → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h₁ : RealTests Ω D S u) (h₂ : RealTests Ω D S v) : RealTests Ω D S (u+v) := by
  have hi : Integrable u (dx Ω) := (hu.continuous.continuousOn.integrableOn_compact
    hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  have hj : Integrable v (dx Ω) := (hv.continuous.continuousOn.integrableOn_compact
    hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  have ha := wall_int hΩ hu.continuous
  have hb := wall_int hΩ hv.continuous
  unfold RealTests twoTerms at *
  refine IsLittleO.congr' (h₁.add h₂) (Eventually.of_forall fun r => ?_) (EventuallyEq.refl ..)
  simp only [bulkTest,Pi.add_apply,add_mul,integral_add hi hj,
    integral_add ha.restrict hb.restrict,
    integral_add (real_int hΩ h hu.continuous r) (real_int hΩ h hv.continuous r)]
  ring

end Weyl.Packets
