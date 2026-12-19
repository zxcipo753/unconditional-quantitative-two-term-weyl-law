module
public import TwoTermWeylLawLean.Upgrade58.DyadicPairs
@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Upgrade58
open Real Impact
variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
variable {G : MvPolynomial (Fin d) ℝ} {o : Bool}

variable {B s t T : ℝ} {x : V d} {L r : ℕ}

def rowCost (Ω : Set (V d)) (B : ℝ) (L : ℕ) (T : ℝ) (x : V d) (t : ℝ) :=
  √(rowLoss Ω B L T x) / T + 1 / √t

theorem rational_row (hT : 0 < T) (h : T*2^r ≤ 2*L) (t : ℝ)
    (x : V d) (B : ℝ) (Ω : Set (V d)) :
    ∃ a : ℚ, T ≤ (a:ℝ) ∧ (a:ℝ)*2^r ≤ 2*L ∧
      rowCost Ω B L T x t ≤ 2*rowCost Ω B L a x t := by
  let b : ℚ := (2*L:ℚ)/2^r
  have hb : T ≤ (b:ℝ) := by
    unfold b; push_cast; exact (le_div_iff₀ (by positivity)).mpr h
  let c := if T ≤ (L:ℝ) then min b (L:ℚ) else b
  have hc : T ≤ (c:ℝ) := by unfold c; split <;> simp [*]
  have he : ∃ a : ℚ, T ≤ (a:ℝ) ∧ (a:ℝ) ≤ c ∧ (a:ℝ) ≤ 2*T := by
    rcases hc.eq_or_lt with he|he
    · exact ⟨c,hc,le_rfl,by linarith⟩
    obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn (lt_min he (show T < 2*T by linarith))
    exact ⟨a,h₁.le,(lt_min_iff.mp h₂).1.le,(lt_min_iff.mp h₂).2.le⟩
  obtain ⟨a,ha,hc',ha'⟩ := he
  have hab : (a:ℝ) ≤ b := hc'.trans (by unfold c; split <;> simp)
  have hl : rowLoss Ω B L T x ≤ rowLoss Ω B L a x := by
    unfold rowLoss
    by_cases hm : T ≤ (L:ℝ)
    · have hL : (a:ℝ) ≤ L := hc'.trans (by simp [c,hm])
      rw [ite_eq_right (not_lt.mpr hm),ite_eq_right (not_lt.mpr hL)]
      have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
      refine measureReal_mono ?_ (measure_ne_top _ _)
      apply compl_subset_compl.mpr
      intro v hv
      refine ⟨hv.1,fun ⟨w,hw,o,ho,n,hn,he⟩ => hv.2 ⟨w,hw,o,ho,n,hn,?_⟩⟩
      linarith
    · rw [ite_eq_left (lt_of_not_ge hm),ite_eq_left ((lt_of_not_ge hm).trans_le ha)]
  unfold b at hab
  push_cast at hab
  refine ⟨a,ha,(le_div_iff₀ (by positivity)).mp hab,?_⟩
  have hp := hT.trans_le ha
  have hm : √(rowLoss Ω B L T x)/T ≤ (2*√(rowLoss Ω B L a x))/a := by
    rw [div_le_div_iff₀ hT hp,mul_assoc]
    have hu := mul_le_mul (Real.sqrt_le_sqrt hl) ha' hp.le (sqrt_nonneg _)
    linarith
  rw [mul_div_assoc] at hm
  unfold rowCost
  linarith [show 0 ≤ 1 / √t by positivity]

variable {K : Set (V d)} {c : Cut}

def RowBound (Ω : Set (V d)) (S : Spectrum d) (c : Cut) (B s C M : ℝ)
    (x : V d) (t : ℝ) : Prop :=
  ∃ (L J : ℕ) (T : ℕ → ℚ), 1 ≤ L ∧ doubleLog t ≤ M * L ∧
    (J:ℝ)+1 ≤ M * doubleLog t ∧
    (∀ r ≤ J, s ≤ (T r : ℝ) ∧ (T r : ℝ) * 2^r ≤ 2 * L) ∧
    |diagonal S c t x - a d * t ^ d| / t^(d-1) ≤
      ∑ r ∈ Finset.range (J+1), ((r:ℝ)+1) * (C * rowCost Ω B L (T r) x t)

theorem mixed_iff_rows (hs : 0 < s) :
    MixedPairs Ω S c K B s ↔ ∃ C M t₀ : ℝ, 0 < C ∧ 0 < M ∧
      ∀ᵐ x ∂dx K, ∀ t ≥ t₀, RowBound Ω S c B s C M x t := by
  constructor
  · rintro ⟨C,M,t₀,hC,hM,h⟩
    refine ⟨2*C,M,t₀,by positivity,hM,?_⟩
    filter_upwards [h] with x hx
    intro t ht
    obtain ⟨L,J,F,hl,hl',hj,hf,hr⟩ := hx t ht
    have hrow (r : ℕ) : ∃ a : ℚ, r ≤ J → s ≤ (a:ℝ) ∧ (a:ℝ)*2^r ≤ 2*L ∧
        ∀ i ≤ r, |F r i| ≤ 2*C*rowCost Ω B L a x t := by
      by_cases h : r ≤ J
      · obtain ⟨T,ht,ht',hb⟩ := hr r h
        obtain ⟨a,ha,ha',ha''⟩ := rational_row (hs.trans_le ht) ht' t x B Ω
        refine ⟨a,fun _ => ⟨ht.trans ha,ha',fun i hi => (hb i hi).trans ?_⟩⟩
        exact (mul_le_mul_of_nonneg_left ha'' hC.le).trans_eq (by ring)
      exact ⟨0,fun e => (h e).elim⟩
    choose T hT using hrow
    refine ⟨L,J,T,hl,hl',hj,fun r h => ⟨(hT r h).1,(hT r h).2.1⟩,hf.trans ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r h => ?_)
    have h' : r ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp h)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi =>
      (hT r h').2.2 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
  · rintro ⟨C,M,t₀,hC,hM,h⟩
    refine ⟨C,M,t₀,hC,hM,?_⟩
    filter_upwards [h] with x hx
    intro t ht
    obtain ⟨L,J,T,hl,hl',hj,hT,hf⟩ := hx t ht
    refine ⟨L,J,fun r _ => C*rowCost Ω B L (T r) x t,hl,hl',hj,?_,?_⟩
    · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact hf.trans (le_abs_self _)
    · intro r hr
      obtain ⟨h₁,h₂⟩ := hT r hr
      refine ⟨T r,h₁,h₂,fun i hi => ?_⟩
      have ht := hs.trans_le h₁
      unfold rowCost
      exact (abs_of_nonneg (by positivity)).le

end Weyl.Upgrade58
