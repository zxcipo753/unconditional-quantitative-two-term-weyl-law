module
public import TwoTermWeylLawLean.WindowGap

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}

/-- Only upward motion above a fixed floor contributes. -/
def excess (f : ℕ → X → ℝ) (b e : ℝ) (i : ℕ) (x : X) :=
  max (|f i x - b| - e) 0

def rise (f : ℕ → X → ℝ) (b e : ℝ) (i : ℕ) (x : X) :=
  max (excess f b e (i+1) x - excess f b e i x) 0

omit [MeasurableSpace X] in
theorem climb (b e : ℝ) (x : X) {i m n : ℕ} (hi : i ∈ Icc m n) :
    excess f b e i x ≤ excess f b e m x + ∑ k ∈ Finset.Ico m n, rise f b e k x := by
  have h := Finset.sum_le_sum (s:=Finset.Ico m i) (fun k _ =>
    le_max_left (excess f b e (k+1) x - excess f b e k x) 0)
  rw [Finset.sum_Ico_sub (fun k => excess f b e k x) hi.1] at h
  have hh : (∑ k ∈ Finset.Ico m i, rise f b e k x) ≤
      ∑ k ∈ Finset.Ico m n, rise f b e k x :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico le_rfl hi.2) (fun _ _ _ => le_max_right _ _)
  exact (sub_le_iff_le_add'.mp (h.trans hh))

theorem integrable_excess [IsFiniteMeasure μ] (hf : ∀ n, Integrable (f n) μ) (b e : ℝ) (n) :
    Integrable (excess f b e n) μ :=
  ((((hf n).sub (integrable_const b)).abs.sub (integrable_const e))).sup (integrable_const 0)

theorem integrable_rise [IsFiniteMeasure μ] (hf : ∀ n, Integrable (f n) μ) (b e : ℝ) (n) :
    Integrable (rise f b e n) μ :=
  ((integrable_excess hf b e _).sub (integrable_excess hf b e _)).sup (integrable_const 0)

theorem block_volume [IsFiniteMeasure μ] (hf : ∀ n, Integrable (f n) μ)
    (K : Set X) (b e δ : ℝ) (hδ : 0 ≤ δ) (m n : ℕ) :
    δ * μ.real (bad K f b (e+δ) m n) ≤ (∫ x, excess f b e m x ∂μ) +
      ∑ k ∈ Finset.Ico m n, ∫ x, rise f b e k x ∂μ := by
  have hi := integrable_rise hf b e
  have ht := (integrable_excess hf b e m).add
    (integrable_finsetSum (Finset.Ico m n) (fun k _ => hi k))
  have hn : ∀ᵐ x ∂μ, 0 ≤ excess f b e m x + ∑ k ∈ Finset.Ico m n, rise f b e k x :=
    Eventually.of_forall fun x => add_nonneg (le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  rw [← integral_finsetSum _ (fun k _ => hi k),← integral_add (integrable_excess hf b e m)
    (integrable_finsetSum _ (fun k _ => hi k))]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hδ)
    (mul_meas_ge_le_integral_of_nonneg hn ht δ)
  rintro x ⟨_,i,hi',hx⟩
  exact le_trans (le_trans (by linarith : δ ≤ |f i x-b|-e) (le_max_left _ 0)) (climb b e x hi')


/-- The initial exceptional set is charged by volume alone. This permits
concentration of spectral mass in a shrinking boundary layer. -/
theorem block_split [IsFiniteMeasure μ] (hf : ∀ n, Integrable (f n) μ)
    (K : Set X) (b e δ : ℝ) (hδ : 0 ≤ δ) (m n : ℕ) :
    δ * μ.real (bad K f b (e+δ) m n) ≤ δ * μ.real {x | e < |f m x-b|} +
      ∑ k ∈ Finset.Ico m n, ∫ x, rise f b e k x ∂μ := by
  have hi := integrable_rise hf b e
  have ht := integrable_finsetSum (Finset.Ico m n) (fun k _ => hi k)
  have hn : ∀ᵐ x ∂μ, 0 ≤ ∑ k ∈ Finset.Ico m n, rise f b e k x :=
    Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hs : bad K f b (e+δ) m n ⊆ {x | e < |f m x-b|} ∪
      {x | δ ≤ ∑ k ∈ Finset.Ico m n, rise f b e k x} := by
    rintro x ⟨_,i,hi',hx⟩
    by_cases h : e < |f m x-b|
    · exact Or.inl h
    have hh := climb (f:=f) b e x hi'
    rw [show excess f b e m x = 0 from max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),
      zero_add] at hh
    exact Or.inr ((le_trans (by linarith : δ ≤ |f i x-b|-e) (le_max_left _ 0)).trans hh)
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono hs).trans
    (measureReal_union_le _ _)) hδ).trans ?_
  rw [mul_add,← integral_finsetSum _ (fun k _ => hi k)]
  exact add_le_add le_rfl (mul_meas_ge_le_integral_of_nonneg hn ht δ)

end Weyl.Windows
