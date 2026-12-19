module
public import TwoTermWeylLawLean.R7InteriorMean

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def meanSum (h : BasisFor Ω D σ S) (t : ℝ) :=
  ∑ j ∈ (finite_below h .closed t).toFinset, (t^2-S.μ j)

def secant (h : BasisFor Ω D σ S) (s t : ℝ) := (meanSum h t - meanSum h s) / (t^2-s^2)

theorem mean_unit (h : BasisFor Ω D σ S) (t : ℝ) :
    localMean h 1 .closed t = meanSum h t := by
  unfold localMean meanSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_mul]
  have he : mass Ω (S.φ j).f = 1 := by
    have hv := (orth h).1 j
    rw [mass,← one_pow 2,← hv,← L2_sq]
    apply integral_congr_ae
    filter_upwards [vec_ae h j] with x hx
    rw [hx]
  rw [he,mul_one]

theorem secant_bracket (h : BasisFor Ω D σ S) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) :
    count S.μ .closed 1 s ≤ secant h s t ∧ secant h s t ≤ count S.μ .closed 1 t := by
  let L := fun u => (finite_below h .closed u).toFinset
  have card (u) : ((L u).card:ℝ) = count S.μ .closed 1 u := by
    simp only [count,pow_one,mul_one]
    exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (finite_below h .closed u)).symm
  have hh (j u) : j ∈ L u ↔ S.μ j ≤ u^2 := (finite_below h .closed u).mem_toFinset
  have he : 0 < t^2-s^2 := by nlinarith
  have hsub : L s ⊆ L t := fun j hj => (hh j t).mpr (by linarith [(hh j s).mp hj])
  have hx (u v : ℝ) : meanSum h v + (L v).card * (u^2-v^2) =
      ∑ j ∈ L v, (u^2-S.μ j) := by
    rw [← nsmul_eq_mul,← Finset.sum_const,meanSum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₁ : ∑ j ∈ L s, (t^2-S.μ j) ≤ meanSum h t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => sub_nonneg.mpr ((hh _ _).mp hj)
  have h₂ : ∑ j ∈ L t, (s^2-S.μ j) ≤ meanSum h s :=
    Finset.sum_le_sum_of_subset_of_nonpos hsub fun j _ hj => sub_nonpos.mpr
      (not_le.mp (mt (hh j s).mpr hj)).le
  rw [← hx] at h₁ h₂
  rw [← card,← card,secant,le_div_iff₀ he,div_le_iff₀ he]
  constructor <;> linarith

end Weyl.Packets
