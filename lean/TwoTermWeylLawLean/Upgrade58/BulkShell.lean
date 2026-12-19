module
public import TwoTermWeylLawLean.Upgrade58.CollarMass
public import TwoTermWeylLawLean.Upgrade58.BandTests
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def shell (S : Spectrum d) (r s : ℝ) (F : Finset ℕ) : Prop :=
  ∀ i ∈ F, (r-s)^2 < S.μ i ∧ S.μ i ≤ (r+s)^2

theorem shell_sum (hs : Realization Ω D T S) {r s : ℝ} (hr : s ≤ r) (hp : 0 < s)
    {F : Finset ℕ} (hf : shell S r s F) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ F, g i ≤ (∑ i ∈ lowSet hs .closed (r+s), g i) -
      ∑ i ∈ lowSet hs .closed (r-s), g i := by
  have hsub : lowSet hs .closed (r-s) ⊆ lowSet hs .closed (r+s) :=
    fun i hi => (hs.finite .closed _).mem_toFinset.mpr ((in_low hs _ _ hi).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _))
  rw [← Finset.sum_sdiff_eq_sub hsub]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hg i)
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨(hs.finite .closed _).mem_toFinset.mpr (hf i hi).2,
    fun he => (hf i hi).1.not_ge (in_low hs _ _ he)⟩

theorem bulk_sum (hs : Realization Ω D T S) (k : V d → ℝ) (hk : Continuous k)
    (hb : ∀ y, |k y| ≤ 1) (r : ℝ) :
    bulkTest Ω S (fun x => k x ^ 2) r =
      ∑ i ∈ lowSet hs .closed r, cutMass Ω (fun x => k x) S i := by
  have hi (i) : Integrable (fun x => k x ^ 2 * ‖(S.φ i).f x‖^2) (dx Ω) := by
    have hu := (hs.1 i).1.choose.1.1
    refine hu.norm.integrable_sq.mono' ((hk.pow 2).aestronglyMeasurable.mul
      (hu.norm.aestronglyMeasurable.pow _)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ k x ^ 2 * ‖(S.φ i).f x‖^2)]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  unfold bulkTest
  simp_rw [diagonal_finite .closed r _ (hs.finite .closed r),Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [cutMass,Complex.norm_real,Real.norm_eq_abs,sq_abs,lowSet]

theorem shell_card (hs : Realization Ω D T S)
    (ht : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hd : 1 ≤ d) {s : ℝ} (hp : 0 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ F, shell S r s F →
      (F.card : ℝ) ≤ A*r^(d-1) := by
  let a₀ := a d * vol Ω * (2*d*s)
  have h := (twoTerms.counting ht).band hd s
  refine ⟨|a₀|+1,by positivity,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (show a₀ < |a₀|+1 by linarith [le_abs_self a₀])),
    eventually_ge_atTop s] with r hh hr
  intro F hf
  have he := shell_sum hs hr hp hf (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,low_count] at he
  have hr' := hp.trans_le hr
  exact he.trans ((div_lt_iff₀ (by positivity : 0 < r^(d-1))).mp hh).le

end Weyl.Upgrade58.NonlocalRobinTraceNorm

