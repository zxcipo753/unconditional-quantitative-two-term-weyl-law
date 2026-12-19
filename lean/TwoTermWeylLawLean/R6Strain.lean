module
public import TwoTermWeylLawLean.R6Vector
public import TwoTermWeylLawLean.R6Korn

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


theorem strain_exact (hΩ : Domain Ω) {u : Fin d → Func d} (hu : ∀ i, clamped Ω 1 (u i)) :
    2 * strain Ω (fieldOf u) = (∑ i, energy Ω 1 (u i)) + mass Ω (div (fieldOf u)) ∧
    mass Ω (div (fieldOf u)) ≤ ∑ i, energy Ω 1 (u i) := by
  let M := fun i j => mass Ω (partialAt j (u i))
  let P := fun i j => (pair Ω (partialAt i (u i)) (partialAt j (u j))).re
  let H := fun i j => mass Ω (fun x => (partialAt j (u i) x + partialAt i (u j) x)/2)
  have ha (i j) : 4 * H i j = M i j + M j i + 2 * P i j ∧
      2 * P i j ≤ M i j + M j i := by
    have hi (a b) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial (hu a).1 b).continuous
    have h' := symm_formula (hi i j) (hi j i)
    rw [cross_identity hΩ hu i j] at h'
    exact h'
  have he : ∑ i, energy Ω 1 (u i) = ∑ i, ∑ j, M i j :=
    Finset.sum_congr rfl fun i _ => Clamped.energy_one hΩ (hu i).1
  rw [div_mass hΩ hu,he]
  change 2 * (∑ i, ∑ j, H i j) = _ + (∑ i, ∑ j, P i j) ∧ (∑ i, ∑ j, P i j) ≤ _
  have h₁ := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => (ha i j).1))
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (ha i j).2))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h₁ h₂
  have hm : ∑ i, ∑ j, M j i = ∑ i, ∑ j, M i j := Finset.sum_comm
  rw [hm] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem elastic_upper (hΩ : Domain Ω) {u : Fin d → Func d} (hu : ∀ i, clamped Ω 1 (u i))
    {l : ℝ} (hl : 0 < d*l+2) :
    2 * strain Ω (fieldOf u) + l * mass Ω (div (fieldOf u)) ≤
      (l+2) * ∑ i, energy Ω 1 (u i) := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast hΩ.1
  have hp : 0 ≤ l+1 := by nlinarith
  obtain ⟨he,hm⟩ := strain_exact hΩ hu
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hm hp]

end Weyl.Packets
