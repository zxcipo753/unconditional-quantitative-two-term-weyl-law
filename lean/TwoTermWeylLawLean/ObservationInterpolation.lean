module
public import TwoTermWeylLawLean.ObservationDrift

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

theorem mesh_iff : MeshObservation ↔ SparseObservation := by
  refine ⟨?_,mesh_of_sparse⟩
  intro h d Ω hΩ w β hb hb'
  obtain ⟨γ,hγ,hγ'⟩ := exists_rat_btwn hb'
  obtain ⟨S,hS,C,a,m,hC,ha,hh⟩ := h d Ω hΩ w γ (hb.trans hγ) hγ'
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  let X := Weyl.a d * vol Ω
  let Y := w.sign * b d * surf Ω
  refine ⟨S,hS,loss d X Y C,a/2,m,by unfold loss; positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (M+1),cost_near hΩ hb hγ] with t ht hM' hnear
  intro _ n hm hn
  let k : ℕ := 2^n
  have hk : 0 < k := by unfold k; positivity
  have hi : 1 / (k:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hk)
  have hi' : 1/(k:ℝ) ≤ dynamicCost Ω β t k := le_add_of_nonneg_right (integral_nonneg fun _ => W_nonneg)
  obtain ⟨p,q,hp,hq,hp',hq'⟩ := neighbors (show 0 < t by linarith) hk
  refine bracket (N:=count S.μ .closed 1) (A:=X) (B:=Y) (δ:=dynamicCost Ω β t k) ht hp hq
    (mono_cut (ordered_count hS) .closed) hC.le ?_
  intro s hs
  have hs' : |s-t| ≤ 1/(k:ℝ) ∧ ∃ j : ℕ, s = (j:ℝ)/k := by
    rcases hs with rfl|hs
    · exact ⟨hp',p,rfl⟩
    rw [mem_singleton_iff] at hs
    subst s
    exact ⟨hq',q,rfl⟩
  have he := hs'.1.trans hi
  obtain ⟨hl,hc⟩ := hnear s he
  have hh' : (k:ℝ) ≤ a * Real.log s := by
    change (k:ℝ) ≤ a/2 * Real.log t at hn
    linarith [mul_le_mul_of_nonneg_left hl ha.le]
  exact ⟨he,hs'.1.trans hi',(hM s (by linarith [(abs_le.mp he).1]) n hm hh' hs'.2).trans
    (mul_le_mul_of_nonneg_left (hc k) hC.le)⟩

end Weyl.Windows
