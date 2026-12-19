module

public import TwoTermWeylLawLean.Qualitative
public import TwoTermWeylLawLean.Saving
public import TwoTermWeylLawLean.AnalyticRate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d L q : ℕ} {Ω : Set (V d)} {M : ℕ → ℕ} {ε β t C : ℝ}

/-- Specify the flight index, retaining the quantifier over all real times. -/
def nearSection (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (q : ℕ) : Set (State d) :=
  {z | ∃ o, Regular Ω z o ∧ ∃ s : ℝ, 0 < s ∧ s ≤ L ∧
    s ∈ Ico (o.t q) (o.t (q+1)) ∧ gap o z q s ≤ ε}

theorem W_support (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (E : Set (State d)) :
    {z | W Ω L ε z ≠ 0} ⊆ E ∪ ⋃ q ∈ Finset.Icc 1 L, nearSection Ω L ε q \ E := by
  intro z hz
  by_cases he : z ∈ E
  · exact Or.inl he
  have hr := not_not.mp (mt W_eq_zero_iff.mpr hz)
  obtain ⟨s,hs,hL,o,ho,j,hj,hjL,h₁,h₂,hg⟩ := hr
  exact Or.inr (mem_biUnion (Finset.mem_Icc.mpr ⟨hj,hjL⟩)
    ⟨⟨o,ho,s,hs,hL,⟨h₁,h₂⟩,hg⟩,he⟩)

theorem W_integral_le (hΩ : Domain Ω) (E : Set (State d)) :
    (∫ z, W Ω L ε z ∂liouville Ω) ≤ (liouville Ω).real E +
      ∑ q ∈ Finset.Icc 1 L, (liouville Ω).real (nearSection Ω L ε q \ E) := by
  classical
  let μ := liouville Ω
  have : IsFiniteMeasure μ := finite_liouville hΩ.2.2.2.1
  let S := {z | W Ω L ε z ≠ 0}
  let H := toMeasurable μ S
  have hm : MeasurableSet H := measurableSet_toMeasurable _ _
  have hi : Integrable (H.indicator (1 : State d → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hm
  have hs : ∀ z, W Ω L ε z ≤ H.indicator (1 : State d → ℝ) z := by
    intro z
    by_cases h : z ∈ H
    · rw [indicator_of_mem h]
      exact W_le_one
    · rw [indicator_of_notMem h]
      have hn : z ∉ S := fun hz => h (subset_toMeasurable μ S hz)
      exact le_of_eq (not_not.mp hn)
  calc
    _ ≤ ∫ z, H.indicator (1 : State d → ℝ) z ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg) hi (Eventually.of_forall hs)
    _ = μ.real S := by
      rw [integral_indicator_one hm,measureReal_def,measureReal_def,measure_toMeasurable]
    _ ≤ _ := (measureReal_mono (W_support Ω L ε E)).trans
      ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))

def TubeBound (Ω : Set (V d)) (L : ℕ) (ε α : ℝ) (r : ℕ → ℝ) : Prop :=
  ∃ E : Set (State d), (liouville Ω).real E ≤ α ∧
    ∀ q ∈ Icc 1 L, (liouville Ω).real (nearSection Ω L ε q \ E) ≤ r q

theorem TubeBound.integral (hΩ : Domain Ω) {α : ℝ} {r : ℕ → ℝ}
    (h : TubeBound Ω L ε α r) :
    (∫ z, W Ω L ε z ∂liouville Ω) ≤ α + ∑ q ∈ Finset.Icc 1 L, r q := by
  obtain ⟨E,he,hq⟩ := h
  exact (W_integral_le hΩ E).trans (add_le_add he
    (Finset.sum_le_sum fun q hm => hq q (Finset.mem_Icc.mp hm)))

theorem dynamic_nonneg (Ω : Set (V d)) (β t : ℝ) (L : ℕ) :
    0 ≤ dynamicCost Ω β t L :=
  add_nonneg (by positivity) (integral_nonneg fun _ => W_nonneg)

theorem dynamic_each {R : ℝ → ℝ} (h : InfimumBound d R (dynamicCost Ω β)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
      normalized d R t ≤ K * dynamicCost Ω β t L := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with t ht
  intro L hL
  have hb : BddBelow (dynamicCost Ω β t '' admissibleTimes t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k,_,rfl⟩
    exact dynamic_nonneg _ _ _ _
  exact ht.trans (mul_le_mul_of_nonneg_left (csInf_le hb (mem_image_of_mem _ hL)) hK.le)

theorem infimum_of_each {R : ℝ → ℝ} {cost : ℝ → ℕ → ℝ}
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
      normalized d R t ≤ K * cost t L) :
    InfimumBound d R cost := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with t ht hl
  have hn : 2 ∈ admissibleTimes t := ⟨le_rfl,by simpa using hl⟩
  apply (div_le_iff₀' hK).mp
  apply le_csInf ((show (admissibleTimes t).Nonempty from ⟨2,hn⟩).image _)
  rintro _ ⟨L,hL,rfl⟩
  exact (div_le_iff₀' hK).mpr (ht L hL)

def SmoothTubes (Ω : Set (V d)) (M : ℕ → ℕ) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
    TubeBound Ω L (t ^ (-β)) (C / L)
      (fun q => term M (Jet.index d q) (Jet.power d q) β t L)

theorem sum_from_tubes {R : ℝ → ℝ} (hΩ : Domain Ω) (h : InfimumBound d R (dynamicCost Ω β))
    (hg : SmoothTubes Ω M β) : InfimumBound d R (sumCost d M β) := by
  obtain ⟨K,hK,hh⟩ := dynamic_each h
  obtain ⟨C,hC,hg⟩ := hg
  apply infimum_of_each
  refine ⟨K * (1 + C),by positivity,?_⟩
  filter_upwards [hh,hg,eventually_gt_atTop 0] with t hr ht htp
  intro L hL
  rw [mul_assoc]
  apply (hr L hL).trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  have hh' := (ht L hL).integral hΩ
  have hs : 0 ≤ ∑ q ∈ Finset.Icc 1 L,
      term M (Jet.index d q) (Jet.power d q) β t L := by unfold term; positivity
  unfold dynamicCost sumCost
  rw [mul_add,add_mul,one_mul,mul_one_div]
  nlinarith

theorem generalD_from_geometry (hΩ : Domain Ω) (hC : TheoremC)
    (hj : Jet.Terminates d)
    (ht : ∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 → SmoothTubes Ω M β) :
    GeneralD Ω := by
  intro M hM β hβ hb
  refine ⟨psi_tendsto _ _ hβ,?_⟩
  intro w
  obtain ⟨hs,hr⟩ := (hC d Ω hΩ).2 w β hβ hb
  refine ⟨hs,fun S hS c => ?_⟩
  have hh := sum_from_tubes hΩ (hr S hS c) (ht M hM β hβ hb)
  exact ⟨hh,optimized hM.2.1 hβ (fun q hq => (hj q hq).1) hh⟩

/-- The convex argument needs only a single tolerance exponent. -/
def AnalyticTubes (Ω : Set (V d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
    TubeBound Ω L (t ^ (-(1/4 : ℝ))) (C / L)
      (fun _ => C * Real.exp (Real.exp (C * (L : ℝ) ^ kappa Ω)) / Real.log t)

theorem analyticD_from_geometry (hΩ : Domain Ω) (hC : TheoremC)
    (ht : Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) → AnalyticTubes Ω) :
    AnalyticD Ω := by
  intro hconv ha w
  obtain ⟨C,hc,hg⟩ := ht hconv ha
  obtain ⟨hs,hr⟩ := (hC d Ω hΩ).2 w (1/4) (by norm_num) (by norm_num)
  refine ⟨hs,fun S hS c => ?_⟩
  obtain ⟨K,hK,hh⟩ := dynamic_each (hr S hS c)
  let B := (1+K)*(1+C)
  have hB : 0 < B := by unfold B; positivity
  apply analytic_optimization (kappa_pos Ω) hB
  filter_upwards [hg,hh,Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with t hT hR hlog
  intro L hL
  have he := (hT L hL).integral hΩ
  rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at he
  have hb : K*(1+C) ≤ B := by unfold B; nlinarith
  have hb' : K*C ≤ B := by unfold B; nlinarith
  have hb'' : C ≤ B := by unfold B; nlinarith
  apply (hR L hL).trans
  unfold dynamicCost
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hK.le).trans
  calc
    _ = K*(1+C) / (L : ℝ) + (K*C) * (L : ℝ) *
        Real.exp (Real.exp (C * (L : ℝ) ^ kappa Ω)) / Real.log t := by ring
    _ ≤ _ := by gcongr

theorem rates_from_tubes (hC : TheoremC)
    (hj : ∀ d, 2 ≤ d → Jet.Terminates d)
    (hs : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 → SmoothTubes Ω M β)
    (ha : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → Convex ℝ Ω →
      (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) → AnalyticTubes Ω) :
    TheoremD := by
  intro d Ω hΩ
  exact ⟨generalD_from_geometry hΩ hC (hj d hΩ.1) (hs d Ω hΩ),
    analyticD_from_geometry hΩ hC (ha d Ω hΩ)⟩

end Weyl

