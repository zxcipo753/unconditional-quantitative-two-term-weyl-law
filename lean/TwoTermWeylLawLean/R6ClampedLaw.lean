module
public import TwoTermWeylLawLean.R6Clamp

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows

theorem thin_weight (hΩ : Domain Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ w : V d → ℝ, ContDiff ℝ ∞ w ∧ tsupport w ⊆ Ω ∧ (∀ x ∈ Ω, 0 ≤ 1-w x^2) ∧
      (∫ x, 1-w x^2 ∂dx Ω) < ε := by
  obtain ⟨k,hk,hb,_,hi⟩ := small_collar hΩ (show 0 < ε/4 by positivity)
  obtain ⟨w,hw,hs,hn⟩ := deep_cut hΩ hk.continuous (fun x hx => (hb x hx).ge)
  refine ⟨w,hw,hs,fun x hx => (hn x hx).1,?_⟩
  have := finite_dx hΩ.2.2.2.1
  refine (integral_mono_ae ((integrable_const (1:ℝ)).sub (square_int hΩ hw.continuous))
    ((square_int hΩ hk.continuous).const_mul 4)
    ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => (hn x hx).2)).trans_lt ?_
  rw [integral_const_mul]
  linarith

/-- The leading constant is sharp for every positive clamping order.
Both cutoff conventions use the same family of interior trials. -/
theorem clamped_limit (hΩ : Domain Ω) {m : ℕ} (hm : 1 ≤ m) (c : Cut) :
    Tendsto (fun t => clampN Ω m c t / t^d) atTop (𝓝 (a d * vol Ω)) := by
  obtain ⟨S,h⟩ := Dirichlet.basis hΩ
  have hd := isClosed_frontier (s:=Ω) |>.measurableSet
  have ht := natural_count_limit hΩ hd h
  have ha := coefficient_pos d
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨w,hw,hs,hn,he⟩ := thin_weight hΩ
      (div_pos (sub_pos.mpr hb) (by positivity : 0 < 2*a d))
    let W := fun x => 1-w x^2
    let A := a d * vol Ω - 2 * (a d * ∫ x, W x ∂dx Ω)
    have hA : b < A := by
      rw [lt_div_iff₀ (by positivity)] at he
      unfold A W
      linarith
    have hh : Tendsto (fun p : ℝ => A*p^d) (𝓝[<] 1) (𝓝 A) := by
      have hh' : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [one_pow,mul_one] using (hh'.pow d).const_mul A
    have hpos : ∀ᶠ p : ℝ in 𝓝[<] 1, 0 < p := (lt_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds
    have hlt : ∀ᶠ p : ℝ in 𝓝[<] 1, p < 1 := self_mem_nhdsWithin
    obtain ⟨p,hp,hp',hpA⟩ := (hpos.and (hlt.and (hh.eventually (lt_mem_nhds hA)))).exists
    have hw' : ContDiff ℝ ∞ W := contDiff_const.sub (hw.pow 2)
    have hl := (((ht.sub ((natural_weighted hΩ hd h hw').const_mul 2)).comp
      (tendsto_id.const_mul_atTop hp)).mul_const (p^d))
    filter_upwards [hl.eventually (lt_mem_nhds hpA),clamp_lower hΩ h hm hp hp' hw hs hn,
      eventually_gt_atTop (0:ℝ)] with t hl' hc hpos
    refine hl'.trans_le (le_trans ?_ (div_le_div_of_nonneg_right (hc c) (by positivity :
      0 ≤ t^d)))
    dsimp only [Function.comp_apply,id,W]
    rw [mul_pow]
    exact le_of_eq (by field_simp)
  intro b hb
  filter_upwards [ht.eventually (gt_mem_nhds hb),eventually_gt_atTop (0:ℝ)] with t ht' hp
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (clamp_upper hΩ h hm c hp)
    (by positivity)) ht'

end Weyl.Packets
