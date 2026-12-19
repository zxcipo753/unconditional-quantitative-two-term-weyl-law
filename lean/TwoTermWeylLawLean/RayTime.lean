module

public import TwoTermWeylLawLean.StoppingCost
public import TwoTermWeylLawLean.BorelWeight

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Budget

open Charge

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d} {L : ℕ} {ε : ℝ}

def rate (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (z : State d) : ℝ :=
  max (1 / (1+(L:ℝ))) (max (reciprocal Ω L z) (W Ω L ε z))

/-- One sixteenth of the earliest horizon. Taking the maximum of
reciprocal weights covers an empty near-return set as well. -/
def duration (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (z : State d) : ℝ :=
  (1 / rate Ω L ε z - 1) / 16

theorem rate_measurable (hΩ : Domain Ω) (L : ℕ) (ε : ℝ) : Measurable (rate Ω L ε) :=
  measurable_const.max ((reciprocal_measurable hΩ L).max (measurable_W hΩ.2.2.1 L ε))

theorem duration_measurable (hΩ : Domain Ω) (L : ℕ) (ε : ℝ) : Measurable (duration Ω L ε) :=
  ((measurable_const.div (rate_measurable hΩ L ε)).sub measurable_const).div_const _

theorem rate_pos (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (z : State d) : 0 < rate Ω L ε z :=
  lt_of_lt_of_le (by positivity : 0 < 1 / (1+(L:ℝ))) (le_max_left _ _)

theorem duration_iff {s : ℝ} (hs : 0 ≤ s) :
    s ≤ 16 * duration Ω L ε z ↔ s ≤ L ∧
      reciprocal Ω L z ≤ 1/(1+s) ∧ ∀ t, Near Ω L ε z t → s ≤ t := by
  have ht : s ≤ 16 * duration Ω L ε z ↔ rate Ω L ε z ≤ 1/(1+s) := by
    rw [duration,show 16*((1/rate Ω L ε z-1)/16) = 1/rate Ω L ε z - 1 by ring,
      le_sub_iff_add_le,le_div_iff₀ (rate_pos _ _ _ _),le_div_iff₀ (by positivity)]
    rw [add_comm s,mul_comm]
  have hlo (t : ℝ) (ht : 0 ≤ t) : 1/(1+t) ≤ 1/(1+s) ↔ s ≤ t := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    constructor <;> intro hh <;> linarith
  rw [ht,rate,max_le_iff,max_le_iff,hlo _ (Nat.cast_nonneg _)]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro hh t h
    apply (hlo t h.1.le).mp
    apply le_trans _ hh
    exact le_csSup ⟨1,weight_bdd Ω L ε z⟩ (Or.inr (mem_image_of_mem _ h))
  · intro he
    apply csSup_le ⟨0,Or.inl rfl⟩
    rintro _ (rfl|⟨t,ht,rfl⟩)
    · positivity
    exact (hlo t ht.1.le).mpr (he t ht)

theorem regular_duration (ho : IsOpen Ω) (h : Regular Ω z o) {s : ℝ} (hs : 0 ≤ s) :
    s ≤ 16 * duration Ω L ε z ↔ s ≤ L ∧ s ≤ stop Ω o L ∧
      ∀ t, Near Ω L ε z t → s ≤ t := by
  rw [duration_iff hs,reciprocal_eq ho h]
  have hp := stop_pos h L
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul,add_le_add_iff_left]

theorem duration_nonneg (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (z : State d) :
    0 ≤ duration Ω L ε z := by
  have hr := (duration_iff (Ω := Ω) (z := z) (L := L) (ε := ε) (le_refl 0)).mpr
    ⟨Nat.cast_nonneg _,by simpa using (reciprocal_range Ω L z).2,fun _ h => h.1.le⟩
  linarith

theorem rate_identity (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (z : State d) :
    rate Ω L ε z * (1+16 * duration Ω L ε z) = 1 := by
  have hp := rate_pos Ω L ε z
  unfold duration
  field_simp
  ring

end Budget
end Weyl
