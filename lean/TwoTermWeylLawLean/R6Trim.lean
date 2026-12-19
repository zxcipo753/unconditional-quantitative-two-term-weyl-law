module
public import TwoTermWeylLawLean.R6Interior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows

theorem deep_cut (hΩ : Domain Ω) {k : V d → ℝ} (hk : Continuous k)
    (hb : ∀ y ∈ frontier Ω, 1 ≤ k y) :
    ∃ j : V d → ℝ, ContDiff ℝ ∞ j ∧ tsupport j ⊆ Ω ∧
      ∀ x ∈ Ω, 0 ≤ 1-j x^2 ∧ 1-j x^2 ≤ 4*k x^2 := by
  let U := Ω ∩ {x | k x < 3/4}
  let F := closure Ω ∩ {x | k x ≤ 1/2}
  have ho : IsOpen U := hΩ.2.2.1.inter (isOpen_lt hk continuous_const)
  have hc : IsClosed F := isClosed_closure.inter (isClosed_le hk continuous_const)
  have hn (x) (hx : x ∈ closure Ω) (he : k x < 1) : x ∈ Ω := by
    by_contra h
    exact he.not_ge (hb x ⟨hx,fun a => h (interior_subset a)⟩)
  have hh : F ⊆ U := by
    rintro x ⟨hx,hx'⟩
    change k x ≤ 1/2 at hx'
    exact ⟨hn x hx (by linarith),show k x < 3/4 by linarith⟩
  obtain ⟨j,hj,hj',hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) ho hc hh
  refine ⟨j,hj,?_,fun x hx => ?_⟩
  · rw [tsupport,hs]
    intro x hx
    have hy := closure_mono (show U ⊆ Ω from inter_subset_left) hx
    have hy' : k x ≤ 3/4 := closure_minimal (show U ⊆ {x | k x ≤ 3/4} from
      fun y h => (show k y < 3/4 from h.2).le) (isClosed_le hk continuous_const) hx
    exact hn x hy (by linarith)
  have h := hj' (mem_range_self x)
  refine ⟨sub_nonneg.mpr (by nlinarith [h.1,h.2]),?_⟩
  by_cases ha : k x ≤ 1/2
  · rw [(he x).mp ⟨subset_closure hx,ha⟩]
    nlinarith [sq_nonneg (k x)]
  nlinarith [sq_nonneg (j x)]

theorem square_bound (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    {k : V d → ℝ} (hk : ContDiff ℝ ∞ k) (hs : tsupport k ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
      |bulkTest Ω S (fun x => k x^2) t - a d * (∫ x, k x^2 ∂dx Ω) * t^d| ≤ B*t^(d-1) := by
  have hh := interior_remainder hΩ h (Complex.ofRealCLM.contDiff.comp hk)
    ((tsupport_comp_subset (g:=Complex.ofReal) rfl k).trans hs)
  obtain ⟨B,hB,hb⟩ := hh
  refine ⟨B,hB,?_⟩
  simpa only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,mass,bulkTest] using hb .closed

end Weyl.Packets
