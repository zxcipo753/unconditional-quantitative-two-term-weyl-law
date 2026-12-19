module
public import TwoTermWeylLawLean.R5Excursions
public import TwoTermWeylLawLean.R5EntryVolume

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {b : ℝ}

def Rises (μ : Measure X) (f : ℕ → X → ℝ) (b : ℝ) :=
  ∀ e : ℝ, 0 < e → Summable (fun k => ∫ x, rise f b e k x ∂μ)

theorem Rises.blocks [IsFiniteMeasure μ] (h : Rises μ f b)
    (hf : ∀ n, Integrable (f n) μ) (K : Set X)
    (ha : ∀ e : ℝ, 0 < e → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ m in atTop, μ.real {x | e < |f m x-b|} < δ) : Blocks μ K f b := by
  intro ε hε δ hδ
  by_cases ht : δ = ⊤
  · exact ⟨0,fun _ => ht ▸ le_top⟩
  let e := (ε:ℝ)/2
  have he : 0 < e := half_pos (by exact_mod_cast hε)
  have hd := ENNReal.toReal_pos hδ.ne' ht
  let g := fun k => ∫ x, rise f b e k x ∂μ
  have hg : Summable g := h e he
  have hh := hg.hasSum.tendsto_sum_nat
  obtain ⟨m,hm,hg'⟩ := ((ha e he (δ.toReal/2) (by positivity)).and_eventually
    (hh.eventually (lt_mem_nhds (show (∑' k, g k)-e*(δ.toReal/2) < ∑' k, g k by
      linarith [mul_pos he hd])))).exists
  refine ⟨m,fun n => ?_⟩
  have hu : ∑ k ∈ Finset.Ico m n, g k ≤ e * (δ.toReal/2) := by
    rcases le_total m n with hle|hle
    · rw [Finset.sum_Ico_eq_sub _ hle]
      exact (sub_le_sub (hg.sum_le_tsum _ (fun _ _ =>
        integral_nonneg fun _ => le_max_right _ _)) hg'.le).trans_eq (by ring)
    rw [Finset.Ico_eq_empty_of_le hle,Finset.sum_empty]
    positivity
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mp
  apply le_of_mul_le_mul_left _ he
  rw [show (ε:ℝ) = e+e by unfold e; ring]
  exact (block_split hf K b e e he.le m n).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hm.le he.le) hu).trans_eq (by ring))

theorem Rises.gap [IsFiniteMeasure (dx Ω)] {T U : Operator Ω}
    {hS : Realization Ω D T S} {hR : Realization Ω D U R} {c : Cut} {q : ℝ}
    (h : Rises (dx Ω) (gaps R S c q) 0)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, traceClose hS hR c r ε) :
    Stops (dx Ω) (gaps R S c q) := by
  have hi (n) : Integrable (gaps R S c q n) (dx Ω) :=
    ((hR.integrable c _).sub (hS.integrable c _)).div_const _
  apply stops_of_limit
  refine (h.blocks hi univ ?_).limit (Eventually.of_forall fun _ => mem_univ _)
  intro e he δ hd
  have hu := tendsto_atTop_add_const_right atTop q
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply Eventually.frequently
  filter_upwards [((gap_l1 ht).comp hu).eventually
    (gt_mem_nhds (mul_pos he hd))] with n hn
  apply lt_of_mul_lt_mul_left _ he.le
  simp only [sub_zero]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (measureReal_mono
    (show {x | e < |gaps R S c q n x|} ⊆ {x | e ≤ |gaps R S c q n x|}
      from fun x hx => (show e < |gaps R S c q n x| from hx).le)) he.le) ?_
  exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hi n).abs e).trans_lt (by simpa only [Function.comp_apply,Real.norm_eq_abs,gaps] using hn)


end Weyl.Windows
