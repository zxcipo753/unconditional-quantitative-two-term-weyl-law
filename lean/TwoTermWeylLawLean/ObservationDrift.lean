module
public import TwoTermWeylLawLean.ObservationMesh

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

def loss (d : ℕ) (A B C : ℝ) := (C + (|A|+|B|)*d) * 2^(d-1)

theorem drift {s t C δ : ℝ} (ht : 2 ≤ t) (hs : |s-t| ≤ 1) (hδ : |s-t| ≤ δ)
    (hc : 0 ≤ C) (h : |N s - A*s^d - B*s^(d-1)| / s^(d-1) ≤ C * δ) :
    |N s - A*t^d - B*t^(d-1)| ≤ loss d A B C * δ * t^(d-1) := by
  have hp : 0 < s := by linarith [(abs_le.mp hs).1]
  have ht' : 0 < t := by linarith
  have he : 0 ≤ δ := (abs_nonneg _).trans hδ
  have hm : max |s| |t| ≤ 2*t := by
    rw [abs_of_pos hp,abs_of_pos ht']
    exact max_le (by linarith [(abs_le.mp hs).2]) (by linarith)
  have hs' : s ≤ 2*t := by linarith [(abs_le.mp hs).2]
  have bound (m : ℕ) (hm' : m ≤ d) : |s^m - t^m| ≤ δ*d*(2*t)^(d-1) := by
    refine (abs_pow_sub_pow_le s t m).trans ?_
    have hn : 1 ≤ 2*t := by linarith
    exact mul_le_mul (mul_le_mul hδ (Nat.cast_le.mpr hm') (Nat.cast_nonneg _) he)
      ((pow_le_pow_left₀ (by positivity) hm _).trans (pow_le_pow_right₀ hn
        (Nat.sub_le_sub_right hm' _))) (by positivity) (by positivity)
  have hw := ((div_le_iff₀ (by positivity)).mp h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hs' (d-1)) (by positivity))
  rw [show N s - A*t^d - B*t^(d-1) = N s - A*s^d - B*s^(d-1) +
    A*(s^d-t^d) + B*(s^(d-1)-t^(d-1)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  refine (add_le_add (add_le_add hw (mul_le_mul_of_nonneg_left
    (bound d le_rfl) (abs_nonneg _))) (mul_le_mul_of_nonneg_left
      (bound (d-1) (Nat.sub_le _ _)) (abs_nonneg _))).trans_eq ?_
  rw [mul_pow]
  unfold loss
  ring

theorem bracket {x y t C δ : ℝ} (ht : 2 ≤ t) (hx : x ≤ t) (hy : t ≤ y)
    (hm : MonotoneOn N (Ioi 0)) (hc : 0 ≤ C)
    (h : ∀ s ∈ ({x,y} : Set ℝ), |s-t| ≤ 1 ∧ |s-t| ≤ δ ∧
      |N s - A*s^d - B*s^(d-1)| / s^(d-1) ≤ C * δ) :
    |N t - A*t^d - B*t^(d-1)| / t^(d-1) ≤ loss d A B C * δ := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := h x (by simp)
  obtain ⟨hy₁,hy₂,hy₃⟩ := h y (by simp)
  have hxt := hm (show 0 < x by linarith [(abs_le.mp hx₁).1]) (show 0 < t by linarith) hx
  have hyt := hm (show 0 < t by linarith) (show 0 < y by linarith) hy
  have hp : 0 < t := by linarith
  rw [div_le_iff₀ (by positivity),abs_le]
  exact ⟨(abs_le.mp (drift ht hx₁ hx₂ hc hx₃)).1.trans
    (sub_le_sub (sub_le_sub hxt le_rfl) le_rfl),
    (sub_le_sub (sub_le_sub hyt le_rfl) le_rfl).trans (abs_le.mp (drift ht hy₁ hy₂ hc hy₃)).2⟩

end Weyl.Windows
