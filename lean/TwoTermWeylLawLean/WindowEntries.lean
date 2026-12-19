module
public import TwoTermWeylLawLean.WindowInterior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}


/-- Crossing into a bad set is counted only once per excursion. -/
def entry {X : Type} (f : ℕ → X → ℝ) (ε : ℝ) (n : ℕ) :=
  {x | |f n x| ≤ ε ∧ ε < |f (n+1) x|}

def Stops {X : Type} [MeasurableSpace X] (μ : Measure X) (f : ℕ → X → ℝ) :=
  ∀ ε : ℚ, 0 < ε → ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ entry f ε n

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}

theorem stops_of_sum (h : ∀ ε : ℚ, 0 < ε → (∑' n, μ (entry f ε n)) ≠ ⊤) :
    Stops μ f := fun ε he => ae_eventually_notMem (h ε he)

theorem stops_of_limit (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Stops μ f := by
  intro ε he
  filter_upwards [h] with x hx
  have hh := (hx.comp (tendsto_add_atTop_nat 1)).abs
  rw [abs_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < ε by exact_mod_cast he))] with n hn
  exact fun he' => he'.2.not_ge hn.le

theorem Stops.limit (h : Stops μ f) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => f (p j) x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hh (ε : ℚ) : ∀ᵐ x ∂μ, 0 < ε → ∀ᶠ n in atTop, x ∉ entry f ε n := by
    by_cases he : 0 < ε
    · exact (h ε he).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ he' => (he he').elim
  filter_upwards [ae_all_iff.mpr hh,hl] with x hx hx'
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hx q (by exact_mod_cast hq))
  have ha := hx'.abs
  rw [abs_zero] at ha
  obtain ⟨j,hj,hj'⟩ := ((hp.eventually (eventually_ge_atTop m)).and
    (ha.eventually (gt_mem_nhds hq))).exists
  filter_upwards [eventually_ge_atTop (p j)] with n hn
  rw [Real.dist_eq,sub_zero]
  suffices |f n x| ≤ q from this.trans_lt hq'
  induction n,hn using Nat.le_induction with
  | base => exact hj'.le
  | succ n hn ih => exact le_of_not_gt fun ht => hm n (hj.trans hn) ⟨ih,ht⟩

end Weyl.Windows
