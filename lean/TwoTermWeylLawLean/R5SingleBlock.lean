module
public import TwoTermWeylLawLean.R5Joint

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

theorem principal_mono (d : ℕ) : MonotoneOn (principal d) (Ioi 0) := by
  have ha : 0 < a d := div_pos (div_pos (by positivity)
    (Real.Gamma_pos_of_pos (by positivity))) (by positivity)
  exact fun _ hx _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hx) h _) ha.le

theorem bulk_limit (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (x : V d) :
    Tendsto (fun n => bulkError S n x) atTop (𝓝 0) ↔ LocalLaw S .closed x := by
  have hn := mono_cut (ordered_diagonal hs x) .closed
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have hp : twoTerms d (principal d) (a d) 0 := by
    simp only [twoTerms,principal,sub_self,zero_mul]
    exact isLittleO_zero _ _
  constructor
  · intro h
    have he : NearCounts d (sectionDiag S x) (principal d) := h
    simpa only [LocalLaw,twoTerms,sectionDiag,zero_mul,sub_zero] using
      he.law hd hn (principal_mono d) hp
  intro hl
  exact near_of_laws hd hn (principal_mono d)
    (show twoTerms d (sectionDiag S x) (a d) 0 by
      simpa only [LocalLaw,twoTerms,sectionDiag,zero_mul,sub_zero] using hl) hp

theorem single_block (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) :
    Blocks (dx Ω) Ω (bulkError S) 0 ↔ LocalBlocks Ω S := by
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  rw [localBlocks_iff hΩ hs]
  constructor
  · intro h
    exact (h.limit (ae_restrict_mem hΩ.2.2.1.measurableSet)).mono fun x hx =>
      (bulk_limit hΩ hs x).mp hx
  intro h
  exact blocks_of_limit (fun n _ => bulk_error_meas hΩ hs n _)
    (h.mono fun x hx => (bulk_limit hΩ hs x).mpr hx)

theorem relative_limit {τ : V d → ℝ} (hΩ : Domain Ω)
    (hs : BasisFor Ω D σ S) (hr : BasisFor Ω D τ R) {x : V d} (hl : LocalLaw S .closed x) :
    Tendsto (fun n => spanGap R S n x) atTop (𝓝 0) ↔ LocalLaw R .closed x := by
  have hn := mono_cut (ordered_diagonal hr x) .closed
  have hm := mono_cut (ordered_diagonal hs x) .closed
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have ht : twoTerms d (sectionDiag S x) (a d) 0 := by
    simpa only [LocalLaw,twoTerms,sectionDiag,zero_mul,sub_zero] using hl
  constructor
  · intro h
    have he : NearCounts d (sectionDiag R x) (sectionDiag S x) := h
    simpa only [LocalLaw,twoTerms,sectionDiag,zero_mul,sub_zero] using he.law hd hn hm ht
  intro h
  exact near_of_laws hd hn hm
    (show twoTerms d (sectionDiag R x) (a d) 0 by
      simpa only [LocalLaw,twoTerms,sectionDiag,zero_mul,sub_zero] using h) ht


end Weyl.Windows
