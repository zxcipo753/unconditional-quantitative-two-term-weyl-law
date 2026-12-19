module

public import TwoTermWeylLawLean.Upgrade58.RealizedTransfer

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def bandIndex (I : Finset ℕ) (i : Fin I.card) := (I.equivFin.symm i).val

theorem band_mem (I : Finset ℕ) (i : Fin I.card) : bandIndex I i ∈ I :=
  (I.equivFin.symm i).property

def bandMass (hS : Realization Ω D T S) (I : Finset ℕ) :=
  ∑ i ∈ I, ‖wallVector hS i‖ ^ 2

theorem enum_mass (hS : Realization Ω D T S) (I : Finset ℕ) :
    (∑ i, ‖wallVector hS (bandIndex I i)‖ ^ 2) = bandMass hS I := by
  conv_rhs => rw [bandMass,← Finset.sum_coe_sort]
  exact I.equivFin.symm.sum_comp (fun i : ↥I => ‖wallVector hS i.val‖ ^ 2)

theorem enum_orth (hS : Realization Ω D T S) (I : Finset ℕ) (i j : Fin I.card) :
    pair Ω (S.φ (bandIndex I i)).f (S.φ (bandIndex I j)).f =
    if i = j then 1 else 0 := by
  have hi : Function.Injective (bandIndex I) :=
    Subtype.val_injective.comp I.equivFin.symm.injective
  simp only [hS.2.1, hi.eq_iff]

theorem in_low (hR : Realization Ω D U R) (c : Cut) (r : ℝ) {i : ℕ}
    (hi : i ∈ lowSet hR c r) : R.μ i ≤ r ^ 2 := by
  have h := (hR.finite c r).mem_toFinset.mp hi
  cases c
  · exact h
  · exact le_of_lt (show R.μ i < r ^ 2 from h)

theorem low_mass (hR : Realization Ω D U R) (c : Cut) (r : ℝ) :
    bandMass hR (lowSet hR c r) ≤
      ∑' i, (if R.μ i ≤ r ^ 2 then ‖wallVector hR i‖ ^ 2 else 0) := by
  rw [tsum_eq_sum (s := lowSet hR .closed r) (by
    intro i hi
    exact ite_eq_right fun h => hi ((hR.finite .closed r).mem_toFinset.mpr h))]
  have hl (i) (hi : i ∈ lowSet hR c r) : i ∈ lowSet hR .closed r :=
    (hR.finite .closed r).mem_toFinset.mpr (in_low hR c r hi)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (show lowSet hR c r ⊆ lowSet hR .closed r
    from fun {i} => hl i) (fun i _ _ => sq_nonneg ‖wallVector hR i‖)).trans_eq ?_
  exact Finset.sum_congr rfl fun i hi => (ite_eq_left (in_low hR .closed r hi)).symm

theorem enum_ref (hs : BasisFor Ω D 0 S) (I : Finset ℕ) (s : ℕ → ℝ)
    (he : ∀ i ∈ I, S.μ i = (s i)^2) (i : Fin I.card) :
    ScalarMode Ω D 0 ((s (bandIndex I i))^2) (S.φ (bandIndex I i)) := by
  rw [← he _ (band_mem I i)]
  exact hs.1 _

theorem near_mass (hΩ : Domain Ω)
    (hS : Realization Ω D T S) (hs : BasisFor Ω D 0 S) (hR : Realization Ω D U R)
    (c : Cut) (I : Finset ℕ) (s : ℕ → ℝ) (he : ∀ i ∈ I, S.μ i = (s i)^2)
    {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (hl : ∀ i ∈ I, r + v ≤ s i) :
    traceNorm (Compression.block (bandVectors hS I) (bandVectors hR (lowSet hR c r))) ≤
      ‖U‖ * (Real.sqrt (bandMass hS I) * Real.sqrt (bandMass hR (lowSet hR c r))) /
        (2 * r * v) := by
  rw [← enum_mass,← enum_mass]
  let J := lowSet hR c r
  exact (separated_modes hΩ (s := fun i => s (bandIndex I i))
    (ν := fun j => R.μ (bandIndex J j)) (g := fun i => S.φ (bandIndex I i))
    (f := fun j => R.φ (bandIndex J j)) (enum_ref hs I s he)
    (fun j => (hR.1 _).1) (enum_orth hS I) (enum_orth hR J) hr hv
    (fun i => hl _ (band_mem I i)) (fun j => in_low hR c r (band_mem J j))).1

theorem far_mass (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (hS : Realization Ω D T S), BasisFor Ω D 0 S →
      ∀ (hR : Realization Ω D U R) (c : Cut) (I : Finset ℕ) (s : ℕ → ℝ),
      (∀ i ∈ I, S.μ i = (s i)^2) → ∀ {r v : ℝ}, 1 ≤ r → r ≤ v →
      (∀ i ∈ I, r + v ≤ s i) → (∀ i ∈ I, s i ≤ r + 2*v) →
      traceNorm (Compression.block (bandVectors hS I) (bandVectors hR (lowSet hR c r))) ≤
        ‖U‖ * C * Real.sqrt ((lowSet hR c r).card:ℝ) *
          Real.sqrt (bandMass hR (lowSet hR c r)) * v ^ (-(3:ℝ) / 2) := by
  obtain ⟨C,hC,h⟩ := far_modes hΩ
  refine ⟨C,hC,?_⟩
  intro hS hs hR c I s he r v hr hv hl hu
  rw [← enum_mass]
  let J := lowSet hR c r
  exact h (s := fun i => s (bandIndex I i))
    (ν := fun j => R.μ (bandIndex J j)) (g := fun i => S.φ (bandIndex I i))
    (f := fun j => R.φ (bandIndex J j)) (enum_ref hs I s he)
    (fun j => (hR.1 _).1) (enum_orth hS I) (enum_orth hR J) hr hv
    (fun i => hl _ (band_mem I i)) (fun i => hu _ (band_mem I i))
    (fun j => in_low hR c r (band_mem J j))

end Weyl.Upgrade58.NonlocalRobinTraceNorm
