module
public import TwoTermWeylLawLean.R7WeightedKernels

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def DualBound (Ω : Set (V d)) (f : Func d → Cut → ℝ → V d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Func d, ContDiff ℝ ∞ ψ → ∀ (c : Cut) (t : ℝ), 1 ≤ t →
    Integrable (f ψ c t) ∧ |∫ ξ, f ψ c t ξ| ≤ C*t^d*√(mass Ω ψ)

variable {f g : Func d → Cut → ℝ → V d → ℝ}

theorem DualBound.sub (hf : DualBound Ω f) (hg : DualBound Ω g) :
    DualBound Ω (fun ψ c t ξ => f ψ c t ξ - g ψ c t ξ) := by
  obtain ⟨B,hB,hb⟩ := hf
  obtain ⟨C,hC,hc⟩ := hg
  refine ⟨B+C,by positivity,fun ψ hψ c t ht => ?_⟩
  obtain ⟨hi,ha⟩ := hb ψ hψ c t ht
  obtain ⟨hj,he⟩ := hc ψ hψ c t ht
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add ha he)

theorem DualBound.add (hf : DualBound Ω f) (hg : DualBound Ω g) :
    DualBound Ω (fun ψ c t ξ => f ψ c t ξ + g ψ c t ξ) := by
  obtain ⟨B,hB,hb⟩ := hf
  obtain ⟨C,hC,hc⟩ := hg
  refine ⟨B+C,by positivity,fun ψ hψ c t ht => ?_⟩
  obtain ⟨hi,ha⟩ := hb ψ hψ c t ht
  obtain ⟨hj,he⟩ := hc ψ hψ c t ht
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ha he)

theorem DualBound.sum {ι : Type} [Fintype ι] {F : ι → Func d → Cut → ℝ → V d → ℝ}
    (hf : ∀ i, DualBound Ω (F i)) :
    DualBound Ω (fun ψ c t ξ => ∑ i, F i ψ c t ξ) := by
  unfold DualBound at hf
  choose C hC hc using hf
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun ψ hψ c t ht => ?_⟩
  have hi (i) (_ : i ∈ Finset.univ) := (hc i ψ hψ c t ht).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,Finset.sum_mul,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hc i ψ hψ c t ht).2)

theorem DualBound.scale (hf : DualBound Ω f) (a : ℝ) :
    DualBound Ω (fun ψ c t ξ => a * f ψ c t ξ) := by
  obtain ⟨C,hC,hc⟩ := hf
  refine ⟨|a| * C,by positivity,fun ψ hψ c t ht => ?_⟩
  obtain ⟨hi,ha⟩ := hc ψ hψ c t ht
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,abs_mul,mul_assoc |a| C,mul_assoc |a|]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem DualBound.congr (hf : DualBound Ω f)
    (he : ∀ ψ, ContDiff ℝ ∞ ψ → ∀ c t ξ, f ψ c t ξ = g ψ c t ξ) :
    DualBound Ω g := by
  obtain ⟨C,hC,hc⟩ := hf
  refine ⟨C,hC,fun ψ hψ c t ht => ?_⟩
  rw [← funext (he ψ hψ c t)]
  exact hc ψ hψ c t ht

end Weyl.Packets
