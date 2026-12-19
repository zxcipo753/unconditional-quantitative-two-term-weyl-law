module
public import TwoTermWeylLawLean.R9Ivrii.QuadricMotion
import Mathlib.Tactic.Ring

/-! ## Evaluation of the transformed quadratic equation -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} (g : Motion n) (Q : Quadric n) (e a : Axes n)

theorem exchange_pairs {ι : Type} [Fintype ι] {A : Type} [AddCommMonoid A]
    (f : ι → ι → ι → ι → A) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have hh (i : ι) : (∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ j, f i j k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [hh]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Quadric.change_value (v : Coord n → R n) :
    (Q.moved g e a).value v =
      Q.value (fun i => ∑ j, C (g.pullEntry e a i j) * v j) := by
  simp only [value,form,lin,moved,← c_eq_algebraMap,map_sum,map_mul,
    Finset.sum_mul,Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [exchange_pairs]
    apply Finset.sum_congr rfl
    intros
    apply Finset.sum_congr rfl
    intros
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intros
    apply Finset.sum_congr rfl
    intros
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intros
    apply Finset.sum_congr rfl
    intros
    ring

theorem Quadric.moved_value (p : V n) :
    (Q.moved g e a).value ((Q.moved g e a).rel a (g.rotate p + g.shift)) = Q.value (Q.rel e p) := by
  rw [Q.change_value g e a,show (fun i => ∑ j, C (g.pullEntry e a i j) *
      (Q.moved g e a).rel a (g.rotate p + g.shift) j) = Q.rel e p from
        funext (Q.moved_rel g e a p)]

end Ivrii.Formal
