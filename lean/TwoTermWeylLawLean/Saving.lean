module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d L q n p : ℕ} {M : ℕ → ℕ} {D : ℕ → ℝ} {β t : ℝ}

theorem choices_bdd (D : ℕ → ℝ) (β t : ℝ) : BddAbove (choices D β t) := by
  refine ⟨max 1 ⌊Real.log t⌋₊, ?_⟩
  rintro L (rfl | h)
  · exact le_max_left _ _
  · exact (Nat.le_floor h.1.2).trans (le_max_right _ _)

theorem saving_mem (D : ℕ → ℝ) (β t : ℝ) : saving D β t ∈ choices D β t :=
  Nat.sSup_mem ⟨1, Or.inl rfl⟩ (choices_bdd D β t)

theorem saving_tendsto (D : ℕ → ℝ) (hβ : 0 < β) :
    Tendsto (saving D β) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  let L := max 2 k
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (L : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (D L / β))] with t hL hD
  apply le_trans (le_max_right 2 k)
  apply le_csSup (choices_bdd D β t)
  exact Or.inr ⟨⟨le_max_left _ _, hL⟩, (div_le_iff₀' hβ).mp hD⟩

/-- The divergence part of Theorem D needs no bound on jet growth. -/
theorem psi_tendsto (d : ℕ) (M : ℕ → ℕ) (hβ : 0 < β) :
    Tendsto (psi d M β) atTop atTop :=
  saving_tendsto _ hβ

theorem saving_qualifies (h : 2 ≤ saving D β t) :
    saving D β t ∈ admissibleTimes t ∧ D (saving D β t) ≤ β * Real.log t := by
  rcases saving_mem D β t with he | hm
  · change saving D β t = 1 at he
    omega
  · exact hm

theorem Jet.index_positive (h : (Jet.failures d q).Nonempty) : 1 ≤ Jet.index d q :=
  (Nat.sInf_mem h).1

theorem base_lower (hM : ∀ k, 2 ≤ M k) (n L : ℕ) : L ^ 4 ≤ base M n L := by
  exact Nat.le_mul_of_pos_right (L ^ 4) (lt_of_lt_of_le (by decide : 0 < 2) (hM _))

theorem base_pos (hM : ∀ k, 2 ≤ M k) (n : ℕ) (hL : 1 ≤ L) :
    0 < (base M n L : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (pow_pos (show 0 < L from hL) 4) (base_lower hM n L)

theorem complexity_le_iff (hL : 1 ≤ L) {r : ℝ} :
    complexity d M L ≤ r ↔ ∀ q ∈ Icc 1 L,
      complexityTerm M (Jet.index d q) (Jet.power d q) L ≤ r := by
  constructor
  · intro h q hq
    exact (le_csSup ((Set.finite_Icc 1 L).image _).bddAbove (mem_image_of_mem _ hq)).trans h
  · intro h
    apply csSup_le ((Set.nonempty_Icc.mpr hL).image _)
    rintro _ ⟨q,hq,rfl⟩
    exact h q hq

theorem threshold_le_iff (hL : 1 ≤ L) :
    (threshold d M L : ℝ) ≤ t ↔
      ∀ q ∈ Icc 1 L, (base M (Jet.index d q) L : ℝ) ^
        (4 * Jet.index d q * (Jet.power d q + 3)) ≤ t := by
  let f := fun q => base M (Jet.index d q) L ^ (4 * Jet.index d q * (Jet.power d q + 3))
  have hb : BddAbove (f '' Icc 1 L) := ((Set.finite_Icc 1 L).image f).bddAbove
  constructor
  · intro h q hq
    have hh : f q ≤ threshold d M L := le_csSup hb (mem_image_of_mem _ hq)
    have H := le_trans (by exact_mod_cast hh : (f q : ℝ) ≤ (threshold d M L : ℝ)) h
    simpa only [f, Nat.cast_pow] using H
  · intro h
    obtain ⟨q,hq,he⟩ := Nat.sSup_mem ((Set.nonempty_Icc.mpr hL).image f) hb
    change ((sSup (f '' Icc 1 L) : ℕ) : ℝ) ≤ t
    rw [← he]
    simpa only [f, Nat.cast_pow] using h q hq

theorem threshold_iff_complexity (d : ℕ) (hM : ∀ k, 2 ≤ M k) (hL : 1 ≤ L)
    (ht : 0 < t) :
    (threshold d M L : ℝ) ≤ t ↔ complexity d M L ≤ (1 / 4 : ℝ) * Real.log t := by
  rw [threshold_le_iff hL, complexity_le_iff hL]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  rw [← Real.log_le_log_iff (pow_pos (base_pos hM _ hL) _) ht, Real.log_pow]
  unfold complexityTerm
  push_cast
  constructor <;> intro h <;> linarith

theorem term_bound (hM : ∀ k, 2 ≤ M k) (hL : 1 ≤ L) (hn : 1 ≤ n) (ht : 0 < t)
    (h : complexityTerm M n p L ≤ β * Real.log t) :
    term M n p β t L ≤ 1 / (L : ℝ) ^ 12 := by
  have hB := base_pos hM n hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from hL)
  calc
    _ ≤ 1 / (base M n L : ℝ) ^ 3 := by
      have hpow := Real.rpow_pos_of_pos ht (-β / (n : ℝ))
      unfold term
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul
        (by positivity) hpow.ne', Real.log_pow, Real.log_rpow ht, Real.log_div
          one_ne_zero (by positivity), Real.log_one, Real.log_pow]
      unfold complexityTerm at h
      push_cast
      field_simp
      linarith
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      have hh : (L : ℝ) ^ 4 ≤ (base M n L : ℝ) := by exact_mod_cast base_lower hM n L
      rw [show 12 = 4 * 3 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hh _

theorem sum_bound (hM : ∀ k, 2 ≤ M k) (hL : 1 ≤ L) (ht : 0 < t)
    (hjet : ∀ q, 1 ≤ q → (Jet.failures d q).Nonempty)
    (h : complexity d M L ≤ β * Real.log t) :
    (∑ q ∈ Finset.Icc 1 L, term M (Jet.index d q) (Jet.power d q) β t L)
      ≤ 1 / (L : ℝ) ^ 11 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from hL)
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 L, 1 / (L : ℝ) ^ 12 := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := Finset.mem_Icc.mp hq
      exact term_bound hM hL (Jet.index_positive (hjet q hq'.1)) ht
        ((complexity_le_iff hL).mp h q hq')
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      field_simp

theorem sumCost_bound (hM : ∀ k, 2 ≤ M k) (hL : 1 ≤ L) (ht : 0 < t)
    (hjet : ∀ q, 1 ≤ q → (Jet.failures d q).Nonempty)
    (h : complexity d M L ≤ β * Real.log t) :
    sumCost d M β t L ≤ 2 / (L : ℝ) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow : (L : ℝ) ≤ (L : ℝ) ^ 11 := le_self_pow₀ hL' (by decide)
  have hh := (sum_bound hM hL ht hjet h).trans
    (one_div_le_one_div_of_le (by linarith) hpow)
  unfold sumCost
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
  gcongr

/-- Optimization of the sum bound at the actual maximizing integer. Only
nonemptiness of the failure sets is needed from the obstruction theorem. -/
theorem optimized {R : ℝ → ℝ} (hM : ∀ k, 2 ≤ M k) (hβ : 0 < β)
    (hjet : ∀ q, 1 ≤ q → (Jet.failures d q).Nonempty)
    (h : InfimumBound d R (sumCost d M β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      |R t| ≤ C * t ^ (d - 1) / (psi d M β t : ℝ) := by
  obtain ⟨C,hC,hR⟩ := h
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [hR, eventually_gt_atTop 0,
    (psi_tendsto d M hβ).eventually (eventually_ge_atTop 2)] with t hr ht hL
  have hq := saving_qualifies hL
  have hb : BddBelow (sumCost d M β t '' admissibleTimes t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨L,_,rfl⟩
    unfold sumCost term
    positivity
  have hi := csInf_le hb (mem_image_of_mem _ hq.1)
  have hc := sumCost_bound hM (le_trans (by decide : 1 ≤ 2) hL) ht hjet hq.2
  calc
    _ ≤ C * (2 / (psi d M β t : ℝ)) * t ^ (d-1) :=
      (div_le_iff₀ (pow_pos ht (d-1))).mp
        (hr.trans (mul_le_mul_of_nonneg_left (hi.trans hc) hC.le))
    _ = _ := by
      have hp : 0 < (psi d M β t : ℝ) := by exact_mod_cast (by omega : 0 < psi d M β t)
      field_simp

end Weyl
