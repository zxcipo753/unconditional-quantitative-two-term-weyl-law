module

public import TwoTermWeylLawLean.TimeSum
public import TwoTermWeylLawLean.BillMean

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

open BorelFlight

variable {d : ℕ} {Ω : Set (V d)} {o : Orbit d} {z : State d} {L : ℕ}

def crossings (Ω : Set (V d)) (o : Orbit d) (L : ℕ) :=
  {n : ℕ | (L:ℝ) < amount Ω o (n+1)}

/-- Index zero stands for the first positive hit. -/
def first (Ω : Set (V d)) (o : Orbit d) (L : ℕ) : ℕ := sInf (crossings Ω o L)

def stop (Ω : Set (V d)) (o : Orbit d) (L : ℕ) : ℝ := o.t (first Ω o L + 1)

def reciprocal (Ω : Set (V d)) (L : ℕ) (z : State d) : ℝ := by
  classical
  exact if h : ∃ o, Regular Ω z o then 1 / (1 + stop Ω h.choose L) else 0

theorem amount_lower (hΩ : Domain Ω) (h : Regular Ω z o) (n : ℕ) :
    (n:ℝ) ≤ amount Ω o n := by
  have hh := Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
    weight_ge (alpha_range hΩ h (i+1)))
  simpa [amount] using hh

theorem first_crossing (hΩ : Domain Ω) (h : Regular Ω z o) (L : ℕ) :
    (L:ℝ) < amount Ω o (first Ω o L+1) := by
  have hh : (L:ℝ) < amount Ω o (L+1) :=
    lt_of_lt_of_le (by simp) (amount_lower hΩ h (L+1))
  exact Nat.sInf_mem (show (crossings Ω o L).Nonempty from ⟨L,hh⟩)

theorem no_earlier {n : ℕ} (hn : n < first Ω o L) : amount Ω o (n+1) ≤ (L:ℝ) := by
  by_contra! hh
  exact hn.not_ge (Nat.sInf_le (s := crossings Ω o L) hh)

theorem stop_pos (h : Regular Ω z o) (L : ℕ) : 0 < stop Ω o L :=
  hit_positive h _

theorem reciprocal_eq (ho : IsOpen Ω) (h : Regular Ω z o) (L : ℕ) :
    reciprocal Ω L z = 1 / (1 + stop Ω o L) := by
  have he : ∃ p, Regular Ω z p := ⟨o,h⟩
  rw [reciprocal,dite_eq_left he,he.choose_spec.unique h ho]

theorem reciprocal_range (Ω : Set (V d)) (L : ℕ) (z : State d) :
    reciprocal Ω L z ∈ Icc 0 1 := by
  unfold reciprocal
  split
  next h =>
    have hh := stop_pos h.choose_spec L
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem reciprocal_above (hΩ : Domain Ω) {x : ℝ} (hx : 0 ≤ x) (L : ℕ) :
    x < reciprocal Ω L z ↔ ∃ o, Regular Ω z o ∧ ∃ n : ℕ,
      (L:ℝ) < amount Ω o (n+1) ∧ x < 1/(1+o.t (n+1)) := by
  constructor
  · intro hh
    unfold reciprocal at hh
    split at hh
    next h => exact ⟨_,h.choose_spec,_,first_crossing hΩ h.choose_spec L,hh⟩
    exact (hx.not_gt hh).elim
  · rintro ⟨o,h,n,hn,hh⟩
    have hle : first Ω o L ≤ n := Nat.sInf_le (s := crossings Ω o L) hn
    rw [reciprocal_eq hΩ.2.2.1 h]
    have hp := stop_pos h L
    exact hh.trans_le (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (h.mono.monotone (show (first Ω o L:ℤ)+1 ≤ (n:ℤ)+1 by omega)) _))

theorem amount_measurable (Ω : Set (V d)) (n : ℕ) :
    Measurable (fun p : Data d => amount Ω (read p) n) := by
  unfold amount
  apply Finset.measurable_fun_sum
  intro i _
  have h : Measurable (fun p : Data d => alpha Ω (read p) (i+1)) :=
    (vel_cont _).measurable.inner (𝕜 := ℝ) ((measurable_normal Ω).comp (point_cont _).measurable)
  exact measurable_const.add (measurable_const.div h).log

theorem reciprocal_measurable (hΩ : Domain Ω) (L : ℕ) : Measurable (reciprocal Ω L) := by
  apply measurable_of_Ioi
  intro x
  rcases lt_or_ge x 0 with hx|hx
  · rw [show reciprocal Ω L ⁻¹' Ioi x = univ from
      eq_univ_of_forall fun _ => hx.trans_le (reciprocal_range Ω L _).1]
    exact MeasurableSet.univ
  let S := {p : Data d | ∃ n : ℕ, (L:ℝ) < amount Ω (read p) (n+1) ∧
    x < 1/(1+(read p).t (n+1))}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_const (amount_measurable Ω (n+1))).inter
      (measurableSet_lt measurable_const
        (measurable_const.div (measurable_const.add (time_cont _).measurable)))
  convert project_regular hΩ.2.2.1 hs using 1
  ext z
  exact reciprocal_above hΩ hx L

end Charge
end Weyl
