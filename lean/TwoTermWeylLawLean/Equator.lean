module

public import TwoTermWeylLawLean.Strip

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

open scoped Pointwise

variable {d : ℕ} {N : V d} {b : ℝ}

def belt (N : V d) (b : ℝ) : Set (Dir d) := {v | |⟪N,v.val⟫| ≤ b}

theorem belt_measurable (N : V d) (b : ℝ) : MeasurableSet (belt N b) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

def slab (N : V d) (b : ℝ) := closedBall (0 : V d) 1 ∩ {v | |⟪N,v⟫| ≤ b}

theorem slab_volume (hn : ‖N‖ = 1) (b : ℝ) :
    volume (slab N b) ≤ ENNReal.ofReal (2*(2*b)) *
      volume (closedBall (0 : V d) 1 + closedBall 0 1) := by
  have hs : MeasurableSet (slab N b) :=
    measurableSet_closedBall.inter (isClosed_le (by fun_prop) continuous_const).measurableSet
  refine strip_volume hs (isCompact_closedBall _ _) inter_subset_left hn ?_
  intro x s t h₁ h₂
  have he : ⟪N,N⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have hs := abs_le.mp (show |⟪N,x+s • N⟫| ≤ b from h₁.2)
  have ht := abs_le.mp (show |⟪N,x+t • N⟫| ≤ b from h₂.2)
  simp only [inner_add_right,real_inner_smul_right,he,mul_one] at hs ht
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem direction_bound (d : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ N : V d, ‖N‖ = 1 → ∀ b : ℝ, 0 ≤ b → directions d (belt N b) ≤ C * ENNReal.ofReal b := by
  let B := closedBall (0 : V d) 1 + closedBall 0 1
  have hk : IsCompact B := (isCompact_closedBall _ _).add (isCompact_closedBall _ _)
  refine ⟨(d : ℝ≥0∞) * (ENNReal.ofReal 4 * volume B),ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.measure_lt_top.ne),?_⟩
  intro N hn b hb
  rw [directions,Measure.toSphere_apply' _ (belt_measurable N b)]
  have hsub : Ioo (0 : ℝ) 1 • Subtype.val '' belt N b ⊆ slab N b := by
    rintro _ ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    constructor
    · simpa [mem_closedBall_zero_iff,norm_smul,abs_of_pos hr.1] using hr.2.le
    · change |⟪N,r • v.val⟫| ≤ b
      rw [real_inner_smul_right,abs_mul,abs_of_pos hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans hv
  refine (mul_le_mul_right ((measure_mono hsub).trans (slab_volume hn b)) _).trans ?_
  rw [show 2*(2*b) = 4*b by ring,ENNReal.ofReal_mul (by norm_num)]
  simp only [V, finrank_euclideanSpace, Fintype.card_fin,B]
  exact le_of_eq (by ac_rfl)

end Collar
end Weyl
