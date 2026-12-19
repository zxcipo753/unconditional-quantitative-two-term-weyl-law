module
public import TwoTermWeylLawLean.R6Copies

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


variable {n : ℕ} {v : Fin n → Func d} {E : ℝ}

def low (Ω : Set (V d)) (E : ℝ) (v : Fin n → Func d) :=
  ∀ z : Fin n → ℂ, z ≠ 0 →
    let f := ∑ i, z i • v i
    clamped Ω 1 f ∧ 0 < mass Ω f ∧ energy Ω 1 f ≤ E * mass Ω f

theorem row_smooth (hv : low Ω E v) (i) : ContDiff ℝ ∞ (v i) := by
  have hh := hv (Pi.single i 1) (by intro he; simpa using congrFun he i)
  have he : ∑ j, (Pi.single i (1:ℂ) : Fin n → ℂ) j • v j = v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    simp
  rw [he] at hh
  exact hh.1.1

theorem row_bounds (hΩ : Domain Ω) (hv : low Ω E v) {z : Fin (d*n) → ℂ} (hz : z ≠ 0) :
    (∀ i, clamped Ω 1 (rows v z i)) ∧ 0 < velocityMass Ω (fieldOf (rows v z)) ∧
    ∑ i, energy Ω 1 (rows v z i) ≤ E * velocityMass Ω (fieldOf (rows v z)) := by
  have hc (i : Fin d) : clamped Ω 1 (rows v z i) ∧
      energy Ω 1 (rows v z i) ≤ E * mass Ω (rows v z i) := by
    by_cases hi : weights z i = 0
    · have he : rows v z i = 0 := by simp [rows,hi]
      rw [he]
      have hs : ContDiff ℝ ∞ (0 : Func d) := contDiff_const
      constructor
      · refine ⟨hs,fun y _ j hj I => ?_⟩
        have : j = 0 := by omega
        subst j
        simp [coordJet]
      rw [Clamped.energy_one hΩ hs]
      simp [partialAt,mass]
    exact ⟨(hv _ hi).1,(hv _ hi).2.2⟩
  refine ⟨fun i => (hc i).1,?_,?_⟩
  · obtain ⟨i,hi⟩ := weights_ne hz
    exact (hv _ hi).2.1.trans_le (Finset.single_le_sum
      (f:=fun j => mass Ω (rows v z j)) (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_univ i))
  rw [velocityMass,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hc i).2

end Weyl.Packets
