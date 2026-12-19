module

public import TwoTermWeylLawLean.Saving

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d L : ℕ} {M : ℕ → ℕ} {t : ℝ}

theorem le_power (d L : ℕ) : L ≤ Jet.power d L := by
  unfold Jet.power
  dsimp only
  apply le_trans (b := 100 + d + L + Jet.index d L) (by omega)
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem threshold_implies_time (hM : ∀ k, 2 ≤ M k) (hL : 2 ≤ L)
    (hj : (Jet.failures d L).Nonempty)
    (h : complexity d M L ≤ (1 / 4 : ℝ) * Real.log t) :
    (L : ℝ) ≤ Real.log t := by
  have hL' : 1 ≤ L := by omega
  have hh := (complexity_le_iff hL').mp h L ⟨hL',le_rfl⟩
  have hn : (1 : ℝ) ≤ Jet.index d L := by exact_mod_cast Jet.index_positive hj
  have hp : (L : ℝ) ≤ Jet.power d L := by exact_mod_cast le_power d L
  have hb : (2 : ℝ) ≤ base M (Jet.index d L) L := by
    have hhh : 2 ≤ L ^ 4 := hL.trans (le_self_pow₀ hL' (by decide))
    exact_mod_cast hhh.trans (base_lower hM (Jet.index d L) L)
  have hlog : 1 / 2 ≤ Real.log (base M (Jet.index d L) L) :=
    le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ)⁻¹)
      ((Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)).trans
        (Real.log_le_log (by norm_num) hb))
  have hcost : 1 * ((L : ℝ) + 3) * (1 / 2) ≤ complexityTerm M (Jet.index d L)
      (Jet.power d L) L := by
    unfold complexityTerm
    gcongr
  linarith

/-- At β = 1/4 a single integer test also certifies admissibility in time. -/
theorem threshold_test (hM : ∀ k, 2 ≤ M k) (hL : 2 ≤ L)
    (hj : (Jet.failures d L).Nonempty) (ht : 0 < t) :
    (threshold d M L : ℝ) ≤ t ↔ L ∈ choices (complexity d M) (1/4) t := by
  rw [threshold_iff_complexity d hM (by omega) ht]
  constructor
  · intro h
    exact Or.inr ⟨⟨hL,threshold_implies_time hM hL hj h⟩,h⟩
  · rintro (h | h)
    · change L = 1 at h
      omega
    · exact h.2

theorem threshold_tendsto (hM : ∀ k, 2 ≤ M k)
    (hj : ∀ q, 1 ≤ q → (Jet.failures d q).Nonempty) :
    Tendsto (threshold d M) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (max k 2)] with L hL
  have hq : 1 ≤ L := by omega
  have hn := Jet.index_positive (hj L hq)
  have he : 4 * Jet.index d L * (Jet.power d L + 3) ≠ 0 := by positivity
  have hb : L ≤ base M (Jet.index d L) L :=
    (le_self_pow₀ hq (by decide : 4 ≠ 0)).trans (base_lower hM _ L)
  have hs := le_self_pow₀ (hq.trans hb) he
  refine (le_trans (by omega : k ≤ L) (hb.trans hs)).trans ?_
  exact le_csSup ((Set.finite_Icc 1 L).image _).bddAbove
    (mem_image_of_mem _ (show L ∈ Set.Icc 1 L from ⟨hq,le_rfl⟩))

end Weyl

