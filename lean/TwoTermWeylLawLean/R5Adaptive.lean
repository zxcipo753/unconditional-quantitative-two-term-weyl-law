module
public import TwoTermWeylLawLean.R5Octave

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

theorem octave_grid {n k : ℕ} (hk : 0 < k) {t : ℝ}
    (hl : 2^n ≤ t) (hu : t ≤ 2*2^n) :
    ∃ p q : ℕ, (p:ℝ)/k ≤ t ∧ t ≤ (q:ℝ)/k ∧
      ∀ s ∈ ({(p:ℝ)/k,(q:ℝ)/k} : Set ℝ), s ∈ Icc (2^n) (2*2^n+1) ∧ |s-t| ≤ 1/k := by
  let p := ⌊t*k⌋₊
  have ht := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^n) hl
  have h₁ : (p:ℝ) ≤ t*k := Nat.floor_le (by positivity)
  have h₂ : t*k < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : 0 < (k:ℝ) := by positivity
  have h₄ : 2^n * k ≤ (p:ℝ) := by
    have h : (2:ℕ)^n * k ≤ p := Nat.le_floor (by push_cast; gcongr)
    exact_mod_cast h
  have h₅ : (p:ℝ)/k ≤ t := (div_le_iff₀ h₃).mpr h₁
  have h₆ : 1/(k:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hk)
  have h₇ : t ≤ (p:ℝ)/k + 1/k := by rw [← add_div,le_div_iff₀ h₃]; exact h₂.le
  refine ⟨p,p+1,h₅,?_,?_⟩
  · push_cast; rw [add_div]; exact h₇
  have hp := (le_div_iff₀ h₃).mpr h₄
  intro s hs
  rcases hs with rfl|hs
  · rw [mem_Icc,abs_le]; constructor <;> constructor <;> linarith
  rw [mem_singleton_iff] at hs
  rw [hs,mem_Icc,abs_le,Nat.cast_add,Nat.cast_one,add_div]
  constructor <;> constructor <;> linarith

theorem octaves_iff : Octaves ↔ MeshObservation := by
  refine ⟨?_,octaves_of_mesh⟩
  intro h d Ω hΩ w β hb hb'
  obtain ⟨γ,hg,hg'⟩ := exists_rat_btwn hb'
  obtain ⟨S,hS,C,hC,hh⟩ := h d Ω hΩ w γ (hb.trans hg) hg'
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  let X := a d * vol Ω
  let Y := w.sign * b d * surf Ω
  refine ⟨S,hS,loss d X Y C * 2,1/2,1,by unfold loss; positivity,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop ((2:ℝ)^M),
    horizon_range hb hg] with t ht hpow hnear
  let n := Nat.log 2 ⌊t⌋₊
  have h₁ : 2^M ≤ ⌊t⌋₊ := Nat.le_floor (by push_cast; exact hpow)
  have hn : M ≤ n := (Nat.le_log_iff_pow_le (by decide) (by
    exact ne_of_gt (lt_of_lt_of_le (by positivity) h₁))).mpr h₁
  let s := (2:ℝ)^n
  have hl : s ≤ t := by
    have h₂ : 2^n ≤ ⌊t⌋₊ := Nat.pow_log_le_self 2 (by
      exact ne_of_gt (lt_of_lt_of_le (by positivity) h₁))
    exact (show s ≤ (⌊t⌋₊:ℝ) by unfold s; exact_mod_cast h₂).trans (Nat.floor_le (by linarith))
  have hu : t ≤ 2*s := by
    have h₂ : ⌊t⌋₊ < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have h₃ := (Nat.floor_lt (by linarith : 0 ≤ t)).mp h₂
    push_cast at h₃
    rw [pow_succ,mul_comm] at h₃
    exact h₃.le
  let k := horizon Ω γ s
  have hk : 0 < k := horizon_pos _ _ _
  obtain ⟨p,q,hp,hq,he⟩ := octave_grid (n:=n) hk hl hu
  have ht' : normalized d (err Ω w S .closed) t ≤ loss d X Y C * (1/(k:ℝ)) := by
    refine bracket (N:=count S.μ .closed 1) (A:=X) (B:=Y) ht hp hq
      (mono_cut (ordered_count hS) .closed) hC.le ?_
    intro r hr
    obtain ⟨hr',hd⟩ := he r hr
    refine ⟨hd.trans (div_le_self zero_le_one (by exact_mod_cast hk)),hd,?_⟩
    rcases hr with rfl|hr
    · exact hM n hn p hr'
    rw [mem_singleton_iff] at hr
    subst r
    exact hM n hn q hr'
  intro i hi hi' _
  obtain ⟨hs,hc⟩ := hnear s hu
  rw [mul_assoc]
  refine ht'.trans (mul_le_mul_of_nonneg_left ((horizon_lower (β:=γ) hΩ hi
    (show ((2^i:ℕ):ℝ) ≤ Real.log s by linarith)).trans ?_) (by unfold loss; positivity))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
      (W_integrable hΩ (measurable_W hΩ.2.2.1 _ _))
      (Eventually.of_forall fun _ => W_mono le_rfl hc))) (by norm_num)


end Weyl.Windows
