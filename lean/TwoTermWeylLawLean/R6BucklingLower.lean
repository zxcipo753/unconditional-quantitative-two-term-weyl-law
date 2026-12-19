module
public import TwoTermWeylLawLean.R6BucklingRank

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows

theorem buckling_lower (hΩ : Domain Ω) {b : ℝ} (hb : b < a d * vol Ω) :
    ∀ᶠ t : ℝ in atTop, ∃ n ∈ dimensions (clamped Ω 2) (energy Ω 1) (energy Ω 2) .closed (t^2),
      b < (n:ℝ) / t^d := by
  obtain ⟨S,h⟩ := Dirichlet.basis hΩ
  have hd := isClosed_frontier (s:=Ω) |>.measurableSet
  have ht := natural_count_limit hΩ hd h
  have ha := coefficient_pos d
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
  filter_upwards [hl.eventually (lt_mem_nhds hpA),buckling_rank hΩ h hp hp' hw hs hn,
    eventually_gt_atTop (0:ℝ)] with t hl' hc hpos
  obtain ⟨n,hn',hc'⟩ := hc
  refine ⟨n,hn',hl'.trans_le (le_trans ?_ (div_le_div_of_nonneg_right hc' (by positivity :
    0 ≤ t^d)))⟩
  dsimp only [Function.comp_apply,id,W]
  rw [mul_pow]
  exact le_of_eq (by field_simp)

end Weyl.Packets
