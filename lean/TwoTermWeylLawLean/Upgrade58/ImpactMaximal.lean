module

public import TwoTermWeylLawLean.BillMean
public import Mathlib.Dynamics.BirkhoffSum.Maximal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace Weyl.Upgrade58
open Impact Charge

variable {d : ℕ} {Ω : Set (V d)} {g : State d → ℝ≥0∞}

theorem flow_blocks (hΩ : Domain Ω) (hg : Measurable g)
    (hi : (∫⁻ z, g z ∂liouville Ω) ≠ ⊤) :
    ∀ᵐ z ∂liouville Ω, ∀ n : ℕ,
      (∫⁻ t in Ico 0 (n : ℝ), g (flow Ω t z)) =
        ENNReal.ofReal (birkhoffSum (flow Ω 1) (fun y => (bill Ω g 0 y).toReal) n z) := by
  have hb : (∫⁻ z, bill Ω g 0 z ∂liouville Ω) ≠ ⊤ := by
    simpa [bill_mean hΩ hg] using hi
  rw [ae_all_iff]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [flow_add_ae hΩ 1,(flow_preserving hΩ 1).quasiMeasurePreserving.ae ih,
      ae_lt_top (bill_measurable hΩ.2.2.1 hg 0) hb] with z hz h hfin
    have ha : (∫⁻ t in Ico 1 ((n:ℝ)+1), g (flow Ω t z)) =
        ∫⁻ t in Ico 0 (n:ℝ), g (flow Ω t (flow Ω 1 z)) := by
      have hmp := measurePreserving_add_left (volume : Measure ℝ) 1
      rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft 1)]
      have he : (fun t : ℝ => 1 + t) ⁻¹' Ico 1 ((n:ℝ)+1) = Ico 0 (n:ℝ) := by
        ext t
        simp only [mem_preimage,mem_Ico]
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      rw [he]
      simp_rw [hz]
    rw [Nat.cast_succ,← Ico_union_Ico_eq_Ico zero_le_one
      (by simp : (1:ℝ) ≤ n + 1),lintegral_union measurableSet_Ico
      (show Disjoint (Ico 0 (1:ℝ)) (Ico 1 (n + 1 : ℝ)) from
        Set.disjoint_left.mpr fun t h₁ h₂ => h₁.2.not_ge h₂.1),ha,h,birkhoffSum_succ_apply',
      ENNReal.ofReal_add ENNReal.toReal_nonneg (by
        unfold birkhoffSum
        exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal hfin.ne]
    simp [bill]

/-- A weak maximal inequality for the continuous flow. The same exclusion
controls the occupation integral at every real duration. -/
theorem maximal_bill (hΩ : Domain Ω) (hg : Measurable g)
    (hi : (∫⁻ z, g z ∂liouville Ω) ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∃ E : Set (State d), MeasurableSet E ∧
      a * (liouville Ω).real E ≤ C ∧
      ∀ᵐ z ∂liouville Ω, z ∉ E → ∀ T : ℝ, 0 ≤ T →
        bill Ω g T z ≤ ENNReal.ofReal (2 * a * (T+1)) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  let f := fun y => (bill Ω g 0 y).toReal
  have hf : Integrable f (liouville Ω) := by
    apply integrable_toReal_of_lintegral_ne_top (bill_measurable hΩ.2.2.1 hg 0).aemeasurable
    simpa [bill_mean hΩ hg] using hi
  have hp (y) : 0 ≤ f y := ENNReal.toReal_nonneg
  refine ⟨∫ y, f y ∂liouville Ω,integral_nonneg hp,fun a ha => ?_⟩
  let B := {z | (a : EReal) < birkhoffAverageSup (flow Ω 1) f z}
  refine ⟨toMeasurable (liouville Ω) B,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    exact (mul_measureReal_lt_birkhoffAverageSup_le_integral (liouville Ω)
      (flow_preserving hΩ 1) hf a ha.le).trans (setIntegral_le_integral hf (ae_of_all _ hp))
  filter_upwards [flow_blocks hΩ hg hi] with z hz
  intro hB T ht
  let n := ⌈T+1⌉₊
  have hn : T+1 ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < T+1+1 := Nat.ceil_lt_add_one (by linarith)
  have hpos : 0 < (n:ℝ) := by linarith
  have hh : birkhoffAverageSup (flow Ω 1) f z ≤ (a : EReal) :=
    le_of_not_gt fun h => hB (subset_toMeasurable _ B h)
  have hx : birkhoffAverage ℝ (flow Ω 1) f n z ≤ a := by
    exact EReal.coe_le_coe_iff.mp ((le_iSup
      (fun j => ((birkhoffAverage ℝ (flow Ω 1) f j z : ℝ) : EReal)) n).trans hh)
  rw [birkhoffAverage,smul_eq_mul,inv_mul_le_iff₀ hpos] at hx
  refine (lintegral_mono_set (Ico_subset_Ico le_rfl hn)).trans ?_
  rw [hz]
  apply ENNReal.ofReal_le_ofReal
  exact hx.trans (by nlinarith)

end Weyl.Upgrade58
