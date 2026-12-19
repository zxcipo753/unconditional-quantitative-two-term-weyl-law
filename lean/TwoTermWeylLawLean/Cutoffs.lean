module

public import TwoTermWeylLawLean.Trace
public import TwoTermWeylLawLean.BallCenter

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-- This comparison requires no a priori control on the jump sizes. -/
def CutOrdered (N : Cut → ℝ → ℝ) : Prop :=
  ∀ (c c' : Cut) (s t : ℝ), 0 < s → s < t → N c s ≤ N c' t

theorem CutOrdered.transfer {N : Cut → ℝ → ℝ} {P Q : ℝ → ℝ} {c : Cut}
    (hN : CutOrdered N) (hP : Continuous P) (hQ : Continuous Q)
    (h : (fun t => N c t - P t) =o[atTop] Q) (c' : Cut) :
    (fun t => N c' t - P t) =o[atTop] Q := by
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.1 (isLittleO_iff.mp h hε)
  filter_upwards [eventually_gt_atTop T,eventually_gt_atTop 0] with t ht hp
  have he : ∀ᶠ s in 𝓝 t, (0 < s ∧ P s - ε * ‖Q s‖ ≤ N c s ∧
      N c s ≤ P s + ε * ‖Q s‖) := by
    filter_upwards [lt_mem_nhds hp,lt_mem_nhds ht] with s hs hts
    have hh := hT s hts.le
    rw [Real.norm_eq_abs,abs_le] at hh
    exact ⟨hs,by linarith,by linarith⟩
  have hl : P t - ε * ‖Q t‖ ≤ N c' t := by
    have hc : Continuous (fun s => P s - ε * ‖Q s‖) := by fun_prop
    apply le_of_tendsto (hc.continuousAt (x := t) |>.continuousWithinAt (s := Iio t))
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with s hs hh
    exact hh.2.1.trans (hN c c' s t hh.1 hs)
  have hr : N c' t ≤ P t + ε * ‖Q t‖ := by
    have hc : Continuous (fun s => P s + ε * ‖Q s‖) := by fun_prop
    apply ge_of_tendsto (hc.continuousAt (x := t) |>.continuousWithinAt (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with s hs hh
    exact (hN c' c t s hp hs).trans hh.2.2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem CutOrdered.jump {N : Cut → ℝ → ℝ} {P Q : ℝ → ℝ} {c : Cut}
    (hN : CutOrdered N) (hP : Continuous P) (hQ : Continuous Q)
    (h : (fun t => N c t - P t) =o[atTop] Q) :
    (fun t => N .closed t - N .strict t) =o[atTop] Q := by
  have h₁ := hN.transfer hP hQ h .closed
  have h₂ := hN.transfer hP hQ h .strict
  simpa only [sub_sub_sub_cancel_right] using h₁.sub h₂

theorem below_subset (S : Spectrum d) (c c' : Cut) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    below S c s ⊆ below S c' t := by
  have he : s ^ 2 < t ^ 2 := by nlinarith
  intro i hi
  have h : S.μ i ≤ s^2 := by cases c; exact hi; exact le_of_lt hi
  cases c'
  · exact h.trans he.le
  · exact h.trans_lt he

theorem ordered_count (h : BasisFor Ω D σ S) : CutOrdered (fun c => count S.μ c 1) := by
  intro c c' s t hs hst
  simp only [count,pow_one,mul_one]
  exact_mod_cast Set.ncard_le_ncard (below_subset S c c' hs hst) (finite_below h c' t)

theorem ordered_diagonal (h : BasisFor Ω D σ S) (x : V d) :
    CutOrdered (fun c t => diagonal S c t x) := by
  intro c c' s t hs hst
  change diagonal S c s x ≤ diagonal S c' t x
  rw [diagonal_finite c s x (finite_below h c s),diagonal_finite c' t x (finite_below h c' t)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact (finite_below h c' t).mem_toFinset.mpr
      (below_subset S c c' hs hst ((finite_below h c s).mem_toFinset.mp hj))
  · exact fun j _ _ => sq_nonneg _

theorem either_cutoff (h : BasisFor Ω D σ S) {c : Cut} {A B : ℝ}
    (h₁ : Law Ω (count S.μ c 1) A B) (c' : Cut) :
    Law Ω (count S.μ c' 1) A B := by
  let P := fun t : ℝ => A * vol Ω * t ^ d + B * surf Ω * t ^ (d-1)
  let Q := fun t : ℝ => t ^ (d-1)
  have hm : (fun t => count S.μ c 1 t - P t) =o[atTop] Q := by
    simp only [P, sub_add_eq_sub_sub]
    exact h₁
  have he := (ordered_count h).transfer (by unfold P; fun_prop : Continuous P)
    (by unfold Q; fun_prop : Continuous Q) hm c'
  simp only [P, sub_add_eq_sub_sub] at he
  exact he

theorem local_jump (h : BasisFor Ω D σ S) {x : V d} {c : Cut} (hl : LocalLaw S c x) :
    (fun t => diagonal S .closed t x - diagonal S .strict t x) =o[atTop]
      (fun t : ℝ => t ^ (d-1)) :=
  (ordered_diagonal h x).jump (P := fun t => a d * t^d) (c := c)
    (by fun_prop) (by fun_prop) hl

/-- A single positive lower bound for each jump suffices, without
needing any upper bound on the other modes at the same frequency. -/
theorem Ball.failure_of_jump {S : Spectrum 3} {Ω D : Set (V 3)} {σ : V 3 → ℝ}
    (h : BasisFor Ω D σ S) (x : V 3)
    (hj : ∀ k : ℕ, 1 ≤ k → Ball.freq k ^ 2 / (2*Real.pi) ≤
      diagonal S .closed (Ball.freq k) x - diagonal S .strict (Ball.freq k) x)
    (c : Cut) : ¬ LocalLaw S c x := by
  intro hl
  have hπ := Real.pi_pos
  have he := isLittleO_iff.mp (local_jump h hl) (show 0 < 1 / (4 * Real.pi) by positivity)
  have ht : Tendsto Ball.freq atTop atTop :=
    Tendsto.atTop_mul_const hπ tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hh⟩ := ((eventually_ge_atTop 1).and (ht.eventually he)).exists
  have hp : 0 < Ball.freq k := by
    unfold Ball.freq
    have : 0 < k := hk
    positivity
  change ‖diagonal S .closed (Ball.freq k) x - diagonal S .strict (Ball.freq k) x‖ ≤
    1 / (4 * Real.pi) * ‖Ball.freq k ^ 2‖ at hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Ball.freq k))] at hh
  have hb := (hj k hk).trans ((le_abs_self _).trans hh)
  field_simp at hb
  linarith

end Weyl

