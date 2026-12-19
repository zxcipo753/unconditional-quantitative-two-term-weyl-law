module
public import TwoTermWeylLawLean.WindowSqueeze

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {S : Set X}
  {f : ℕ → X → ℝ} {b : ℝ}

def bad (S : Set X) (f : ℕ → X → ℝ) (b ε : ℝ) (m n : ℕ) :=
  {x ∈ S | ∃ i ∈ Icc m n, ε < |f i x - b|}

/-- Only finite blocks, with no subsequence shared between tolerances. -/
def Blocks (μ : Measure X) (S : Set X) (f : ℕ → X → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ m : ℕ, ∀ n : ℕ, μ (bad S f b ε m n) ≤ δ

theorem Blocks.limit (h : Blocks μ S f b) (hs : ∀ᵐ x ∂μ, x ∈ S) :
    ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 b) := by
  have hc (q : ℚ) : ∀ᵐ x ∂μ, 0 < q → ∀ᶠ i in atTop, |f i x - b| ≤ (q:ℝ) := by
    by_cases hq : 0 < q
    · apply ae_iff.mpr
      let T := {x | ¬ (0 < q → ∀ᶠ i in atTop, |f i x - b| ≤ (q:ℝ))}
      change μ T = 0
      suffices μ (T ∩ S) = 0 by
        rw [← this]
        exact measure_congr (by filter_upwards [hs] with x hx; simp [hx])
      apply le_bot_iff.mp
      refine le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_
      obtain ⟨m,hm⟩ := h q hq δ hδ
      have hmono : Monotone (bad S f b q m) := by
        rintro i j hij x ⟨hx,k,hk,he⟩
        exact ⟨hx,k,⟨hk.1,hk.2.trans hij⟩,he⟩
      refine le_trans (measure_mono ?_) ((hmono.measure_iUnion (μ:=μ)).trans_le (iSup_le hm))
      rintro x ⟨hx,hx'⟩
      by_contra hn
      apply hx
      intro _
      filter_upwards [eventually_ge_atTop m] with i hi
      exact le_of_not_gt fun he => hn (mem_iUnion.mpr ⟨i,hx',i,⟨hi,le_rfl⟩,he⟩)
    · exact Eventually.of_forall fun _ hp => (hq hp).elim
  filter_upwards [ae_all_iff.mpr hc] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
  filter_upwards [hx q (by exact_mod_cast hq)] with i hi
  rw [Real.dist_eq]
  exact hi.trans_lt hq'

theorem blocks_of_limit [IsFiniteMeasure μ]
    (hm : ∀ i (q : ℚ), MeasurableSet {x ∈ S | (q:ℝ) < |f i x - b|})
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 b)) :
    Blocks μ S f b := by
  intro q hq δ hδ
  let E := fun m : ℕ => ⋃ i ≥ m, {x ∈ S | (q:ℝ) < |f i x - b|}
  have he (m) : MeasurableSet (E m) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i q
  have ha : Antitone E := by
    intro l m hlm x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hlm.trans hi,hx'⟩
  have hz : μ (⋂ m, E m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with x hx hxx
    obtain ⟨m,hm'⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hx _ (show (0:ℝ) < q by exact_mod_cast hq))
    obtain ⟨i,hi,_,hit⟩ := mem_iUnion₂.mp (mem_iInter.mp hxx m)
    exact hit.not_ge (by simpa [Real.dist_eq] using (hm' i hi).le)
  have ht := tendsto_measure_iInter_atTop (fun i => (he i).nullMeasurableSet) ha
    ⟨0,measure_ne_top μ _⟩
  rw [hz] at ht
  obtain ⟨m,hml⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨m,fun n => (measure_mono ?_).trans hml.le⟩
  rintro x ⟨hx,i,hi,hit⟩
  exact mem_iUnion₂.mpr ⟨i,hi.1,hx,hit⟩

end Weyl.Windows
