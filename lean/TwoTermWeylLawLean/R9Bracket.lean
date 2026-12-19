module
public import TwoTermWeylLawLean.R9Surface

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

theorem cut_total (h : Realization Ω D T S) (c : Cut) (r : ℝ) :
    total h r = ∑ i ∈ lowSet h c r, (r^2-S.μ i) := by
  symm
  apply Finset.sum_subset (fun i hi => (h.finite .closed r).mem_toFinset.mpr
    (in_low h c r hi))
  intro i hi hn
  have he : r^2 ≤ S.μ i := le_of_not_gt fun hx => hn ((h.finite c r).mem_toFinset.mpr
    (by cases c; exact hx.le; exact hx))
  exact sub_eq_zero.mpr (he.antisymm (in_low h .closed r hi))

theorem bracket (h : Realization Ω D T S) (c : Cut) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) :
    count S.μ c 1 s * (t^2-s^2) ≤ total h t - total h s ∧
      total h t - total h s ≤ count S.μ c 1 t * (t^2-s^2) := by
  let L := fun u => lowSet h c u
  have card (u) : ((L u).card:ℝ) = count S.μ c 1 u := by
    simp only [count,pow_one,mul_one]
    exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (h.finite c u)).symm
  have hh (j u) : j ∈ L u ↔ c.test (S.μ j) (u^2) := (h.finite c u).mem_toFinset
  have he : 0 < t^2-s^2 := by nlinarith
  have hsub : L s ⊆ L t := by
    intro j hj
    have hf : S.μ j < t^2 := by linarith [in_low h c s hj]
    exact (hh j t).mpr (by cases c; exact hf.le; exact hf)
  have hxx (u v : ℝ) : total h v + (L v).card * (u^2-v^2) =
      ∑ j ∈ L v, (u^2-S.μ j) := by
    rw [← nsmul_eq_mul,← Finset.sum_const,cut_total h c,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₁ : ∑ j ∈ L s, (t^2-S.μ j) ≤ total h t := by
    rw [cut_total h c]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ hj _ =>
      sub_nonneg.mpr (in_low h c t hj)
  have h₂ : ∑ j ∈ L t, (s^2-S.μ j) ≤ total h s := by
    rw [cut_total h c]
    exact Finset.sum_le_sum_of_subset_of_nonpos hsub fun j _ hj => sub_nonpos.mpr
      (le_of_not_gt fun hx => hj ((hh j s).mpr (by cases c; exact hx.le; exact hx)))
  rw [← hxx] at h₁ h₂
  rw [← card,← card]
  constructor <;> linarith

theorem bulk_slope (d : ℕ) (m : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) :
    ∃ u ∈ Ioo s t, bulk d m t - bulk d m s = a d*m*u^d*(t^2-s^2) := by
  have hf (x : ℝ) : HasDerivAt (bulk d m) (a d*m*x^d*(2*x)) x := by
    unfold bulk
    convert (hasDerivAt_pow (d+2) x).const_mul (2/((d:ℝ)+2)*a d*m) using 1
    push_cast
    rw [pow_succ x d]
    field_simp
  have hg (x : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  obtain ⟨u,hu,hh⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (bulk d m)
    (fun x => a d*m*x^d*(2*x)) ht (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => hf x) (fun x => x^2) (fun x => 2*x)
      (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  refine ⟨u,hu,mul_right_cancel₀ (show 2*u ≠ 0 by linarith [hu.1]) ?_⟩
  rw [← hh]
  ring

end Weyl.Riesz
