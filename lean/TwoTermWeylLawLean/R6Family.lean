module
public import TwoTermWeylLawLean.R6Flow
public import TwoTermWeylLawLean.R6BucklingLaw

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows
variable {U : Set (V 2)} {f g : Func 2}


variable {n : ℕ} {t : ℝ}
theorem family (hn : n ∈ dimensions (clamped U 2) (energy U 1) (energy U 2) .closed (t^2)) :
    ∃ f : Fin n → Func 2, (∀ i, clamped U 2 (f i)) ∧ ∀ z : Fin n → ℂ,
      let v := ∑ i, z i • f i
      clamped U 2 v ∧ (z ≠ 0 → 0 < energy U 1 v) ∧ energy U 2 v ≤ t^2 * energy U 1 v := by
  obtain ⟨f,hf⟩ := hn
  refine ⟨f,?_,fun z => ?_⟩
  · intro i
    have he := hf (Pi.single i 1) (by intro h; simpa using congrFun h i)
    have ha : ∑ j, (Pi.single i (1:ℂ) : Fin n → ℂ) j • f j = f i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      simp
    rw [ha] at he
    exact he.1
  by_cases hz : z = 0
  · subst z
    simp [clamped,energy,coordJet]
    exact contDiff_const
  exact ⟨(hf z hz).1,fun _ => (hf z hz).2.1,(hf z hz).2.2⟩

end Weyl.Packets
