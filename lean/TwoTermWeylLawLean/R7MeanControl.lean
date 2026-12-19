module
public import TwoTermWeylLawLean.R7WeightedKernels

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def Controlled (f : Cut → ℝ → V d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Cut) (t : ℝ), 1 ≤ t →
    Integrable (f c t) ∧ |∫ ξ, f c t ξ| ≤ C*t^d

variable {f g : Cut → ℝ → V d → ℝ}

theorem Controlled.sub (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun c t ξ => f c t ξ - g c t ξ) := by
  obtain ⟨B,hB,hb⟩ := hf
  obtain ⟨C,hC,hc⟩ := hg
  refine ⟨B+C,by positivity,fun c t ht => ?_⟩
  obtain ⟨hi,ha⟩ := hb c t ht
  obtain ⟨hj,he⟩ := hc c t ht
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,add_mul]
  exact (abs_sub _ _).trans (add_le_add ha he)

theorem Controlled.add (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun c t ξ => f c t ξ + g c t ξ) := by
  obtain ⟨B,hB,hb⟩ := hf
  obtain ⟨C,hC,hc⟩ := hg
  refine ⟨B+C,by positivity,fun c t ht => ?_⟩
  obtain ⟨hi,ha⟩ := hb c t ht
  obtain ⟨hj,he⟩ := hc c t ht
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ha he)

theorem Controlled.sum {ι : Type} [Fintype ι] {F : ι → Cut → ℝ → V d → ℝ}
    (hf : ∀ i, Controlled (F i)) :
    Controlled (fun c t ξ => ∑ i, F i c t ξ) := by
  unfold Controlled at hf
  choose C hC hc using hf
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun c t ht => ?_⟩
  have hi (i) (_ : i ∈ Finset.univ) := (hc i c t ht).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hc i c t ht).2)

theorem Controlled.scale (hf : Controlled f) (a : ℝ) :
    Controlled (fun c t ξ => a * f c t ξ) := by
  obtain ⟨C,hC,hc⟩ := hf
  refine ⟨|a| * C,by positivity,fun c t ht => ?_⟩
  obtain ⟨hi,ha⟩ := hc c t ht
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem Controlled.congr (hf : Controlled f) (he : ∀ c t ξ, f c t ξ = g c t ξ) :
    Controlled g := by
  have hh : f = g := funext fun c => funext fun t => funext (he c t)
  rwa [← hh]

end Weyl.Packets
