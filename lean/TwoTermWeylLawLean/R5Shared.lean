module
public import TwoTermWeylLawLean.R5Passage

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

/-- One absolute integral per integer on the natural and relative sides.
No intersection over a family of rational offsets occurs in these tests. -/
def IntegratedTests (Ω : Set (V d)) :=
  ∀ D, Partition Ω D → ∃ S, BasisFor Ω D 0 S ∧ UnitWeights Ω D S ∧
    Blocks (dx Ω) Ω (bulkError S) 0 ∧
    (D ≠ frontier Ω → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      ∃ R, BasisFor Ω D σ R ∧ Stops (dx Ω) (spanGap R S))

theorem integrated_tests (hΩ : Domain Ω) : IntegratedTests Ω ↔ MixedTests Ω := by
  rw [← unit_tests hΩ]
  refine forall_congr' fun D => forall_congr' fun hd => exists_congr fun S =>
    and_congr_right fun hs => and_congr_right fun hw => ?_
  rw [single_block hΩ hs]
  refine and_congr_right fun hb => forall_congr' fun _ => forall_congr' fun σ =>
    forall_congr' fun hσ => exists_congr fun R => and_congr_right fun hr => ?_
  exact integrated_stops hΩ hd hs hw hb hσ hr

def RiseTests (Ω : Set (V d)) :=
  ∀ D, Partition Ω D → ∃ S, BasisFor Ω D 0 S ∧ UnitWeights Ω D S ∧
    (∀ e : ℝ, 0 < e → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ m in atTop, (dx Ω).real {x | e < |bulkError S m x|} < δ) ∧
    Rises (dx Ω) (bulkError S) 0 ∧
    (D ≠ frontier Ω → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      ∃ R, BasisFor Ω D σ R ∧ Rises (dx Ω) (spanGap R S) 0)

theorem RiseTests.integrated (h : RiseTests Ω) (hΩ : Domain Ω) : IntegratedTests Ω := by
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  intro D hd
  obtain ⟨S,hs,hw,ha,hb,hg⟩ := h D hd
  have hl := hb.blocks (span_bulk_integrable hΩ hs) Ω (by simpa only [sub_zero] using ha)
  refine ⟨S,hs,hw,hl,fun hne σ hσ => ?_⟩
  obtain ⟨R,hr,he⟩ := hg hne σ hσ
  have ht := gap_profile hΩ hd hs hw ((single_block hΩ hs).mp hl) hσ hr
  have hi (n) : Integrable (spanGap R S n) (dx Ω) :=
    (span_gap_integrable hΩ hs hr n).integral_prod_left
  refine ⟨R,hr,stops_of_limit ((he.blocks hi univ ?_).limit
    (Eventually.of_forall fun _ => mem_univ _))⟩
  intro e he' δ hd'
  apply Eventually.frequently
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos he' hd'))] with n hn
  apply lt_of_mul_lt_mul_left _ he'.le
  simp only [sub_zero]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (measureReal_mono ?_) he'.le)
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hi n).norm e).trans_lt hn)
  intro x hx
  exact (show e < |spanGap R S n x| from hx).le.trans_eq (Real.norm_eq_abs _).symm


end Weyl.Windows
