module
public import TwoTermWeylLawLean.R5Unit

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

theorem recenter (hd : 1 ≤ d) {s q c : ℝ} {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (he : ∀ᶠ n in atTop, (p n:ℝ) = (n:ℝ)+(q-s))
    (hl : Lower (fun n => c * defect d N A B n s) 0) :
    Lower (fun n => c * defect d N A B n q) 0 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := ((fixed_ratio (q-s)).pow (d-1)).comp ht
  have ha := ((fixed_power (q-s) d).const_mul A).comp ht
  intro b hb
  have hv := ((hr.const_mul (b/2 + c*model d A B s)).add (ha.const_mul c)).sub_const
    (c*model d A B q)
  rw [one_pow,mul_one,show b/2 + c*model d A B s + c*(A*(d*(q-s))) - c*model d A B q = b/2
    by unfold model; ring] at hv
  filter_upwards [he,hp.eventually (hl (b/2) (by linarith)),eventually_gt_atTop (0:ℕ),
    hp.eventually (eventually_gt_atTop 0),hv.eventually (lt_mem_nhds (by linarith : b < b/2))]
    with n hn h h₁ h₂ hh
  have hr' : 0 < (p n:ℝ) := by positivity
  have he' : (p n:ℝ)+s = (n:ℝ)+q := by linarith
  simp only [Function.comp_apply,← hn] at hh
  refine hh.trans_le ?_
  refine le_trans (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add h.le le_rfl)
      (by positivity : 0 ≤ ((p n:ℝ)/n)^(d-1))) le_rfl) le_rfl) ?_
  unfold defect sample
  rw [he',div_pow,div_pow,show (n:ℝ)^d = (n:ℝ)^(d-1)*n by rw [← pow_succ,Nat.sub_add_cancel hd]]
  apply le_of_eq
  field_simp
  ring

theorem UnitMean.samples (hu : UnitMean d N A B) (hd : 1 ≤ d)
    (hm : MonotoneOn N (Ioi 0)) (hf : ShellFloor d N A) : Samples d N A B := by
  intro q
  obtain ⟨k,hk⟩ := exists_nat_gt (1+|(q:ℝ)|)
  have hl : Lower (fun n => 1 * defect d N A B n q) 0 := by
    apply recenter hd (p:=fun n => n-k) (s:=(q:ℝ)+k) (tendsto_sub_atTop_nat k)
    · filter_upwards [eventually_ge_atTop k] with n hn
      rw [Nat.cast_sub hn]; ring
    exact hu.side hm hf _ (.inl ⟨rfl,by linarith [neg_le_abs (q:ℝ)]⟩)
  have hr : Lower (fun n => -1 * defect d N A B n q) 0 := by
    apply recenter hd (p:=fun n => n+k) (s:=(q:ℝ)-k) (tendsto_add_atTop_nat k)
    · exact Eventually.of_forall fun n => by push_cast; ring
    exact hu.side hm hf _ (.inr ⟨rfl,by linarith [le_abs_self (q:ℝ)]⟩)
  change Tendsto _ _ (𝓝 (model d A B q))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hl (b-model d A B q) (by linarith)] with n hn
    unfold defect at hn
    linarith
  · intro b hb
    filter_upwards [hr (model d A B q-b) (by linarith)] with n hn
    unfold defect at hn
    linarith


end Weyl.Windows
