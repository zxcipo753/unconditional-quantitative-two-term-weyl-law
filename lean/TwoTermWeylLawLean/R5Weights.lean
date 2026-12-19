module
public import TwoTermWeylLawLean.R5Anchor

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

/-- One unit interval for each weight, with no separate counting input. -/
def UnitWeights (Ω D : Set (V d)) (S : Spectrum d) :=
  ∀ w : V d → ℝ, ContDiff ℝ ∞ w → (∀ x ∈ closure Ω, 0 ≤ w x) →
    UnitMean d (bulkTest Ω S w) (a d * (∫ x, w x ∂dx Ω))
      (b d * ((∫ x in frontier Ω \ D, w x ∂area Ω) - ∫ x in D, w x ∂area Ω))

theorem UnitWeights.positive (hw : UnitWeights Ω D S) (hΩ : Domain Ω)
    (hs : BasisFor Ω D σ S) (hl : LocalBlocks Ω S) : PositiveWeights Ω D S := by
  intro w h hp
  have hm := bulk_mono hΩ hs h.continuous hp
  exact ((hw w h hp).samples (le_trans (by decide) hΩ.1) hm
    (fun _ _ he => lower_shell hΩ hs hl h.continuous hp he)).means hm

theorem unitWeights_iff (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (hl : LocalBlocks Ω S) :
    UnitWeights Ω D S ↔ PositiveWeights Ω D S := by
  refine ⟨fun hw => hw.positive hΩ hs hl,fun h w hw hp => ?_⟩
  simpa only [Rat.cast_zero,Rat.cast_one,UnitMean] using h w hw hp 0 1 zero_lt_one

/-- Single-window Tauberian criterion for general ordered counts. -/
theorem means_unit (hd : 1 ≤ d) (hm : MonotoneOn N (Ioi 0)) :
    Means d N A B ↔ UnitMean d N A B ∧ ShellFloor d N A := by
  refine ⟨fun h => ⟨?_,?_⟩,fun ⟨hu,hf⟩ => (hu.samples hd hm hf).means hm⟩
  · simpa only [Rat.cast_zero,Rat.cast_one,UnitMean] using h 0 1 zero_lt_one
  intro p q _ b hb
  have hh := (means_iff hd hm).mp h
  have ht := ((hh.translate hd q).sub (hh.translate hd p)).comp tendsto_natCast_atTop_atTop
  rw [← mul_sub,← mul_sub] at ht
  simpa only [Function.comp_apply,sample,← sub_div,sub_sub_sub_cancel_right] using
    ht.eventually (lt_mem_nhds hb)


end Weyl.Windows
