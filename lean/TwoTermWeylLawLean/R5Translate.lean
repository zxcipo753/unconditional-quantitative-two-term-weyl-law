module
public import TwoTermWeylLawLean.R5Compare

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {M : ℝ → ℝ}

theorem NearCounts.law (h : NearCounts d N M) (hd : 1 ≤ d)
    (hn : MonotoneOn N (Ioi 0)) (hm : MonotoneOn M (Ioi 0)) (ht : twoTerms d M A B) :
    twoTerms d N A B := by
  refine Samples.full ?_ hd hn
  intro q
  let s := Int.fract (q:ℝ)
  let k := ⌊(q:ℝ)⌋
  let p := fun n : ℕ => ((n:ℤ)+k).toNat
  have hp : Tendsto p atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    filter_upwards [eventually_ge_atTop (i+(-k).toNat)] with n hn'
    unfold p
    omega
  have he : ∀ᶠ n in atTop, (p n:ℝ) = (n:ℝ)+((q:ℝ)-s) := by
    filter_upwards [eventually_ge_atTop (-k).toNat] with n hn'
    have hk : (p n:ℤ) = (n:ℤ)+k := Int.toNat_of_nonneg (by omega)
    rw [show (q:ℝ)-s = (k:ℝ) by unfold s Int.fract k; ring]
    exact_mod_cast hk
  have hs := h.inside hn hm (samples hd ht) (s:=s)
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hl (c : ℝ) : Lower (fun n => c * defect d N A B n q) 0 := by
    refine recenter hd hp he ?_
    have hh := (hs.sub_const (model d A B s)).const_mul c
    rw [sub_self,mul_zero] at hh
    exact fun _ hb => hh.eventually (lt_mem_nhds hb)
  change Tendsto _ _ (𝓝 (model d A B q))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hl 1 (b-model d A B q) (by linarith)] with n hh
    unfold defect at hh
    linarith
  · intro b hb
    filter_upwards [hl (-1) (model d A B q-b) (by linarith)] with n hh
    unfold defect at hh
    linarith

theorem distance_law (hΩ : Domain Ω) (hn : MonotoneOn N (Ioi 0)) (hm : MonotoneOn M (Ioi 0))
    (ht : Law Ω M A B) : NearCounts d N M ↔ Law Ω N A B :=
  ⟨fun h => h.law (le_trans (by decide) hΩ.1) hn hm
    (show twoTerms d M (A*vol Ω) (B*surf Ω) from ht),
   fun h => near_of_laws (le_trans (by decide) hΩ.1) hn hm
    (show twoTerms d N (A*vol Ω) (B*surf Ω) from h) ht⟩


end Weyl.Windows
