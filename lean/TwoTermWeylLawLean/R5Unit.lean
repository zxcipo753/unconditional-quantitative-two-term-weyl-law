module
public import TwoTermWeylLawLean.R5Lower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

def UnitMean (d : ℕ) (N : ℝ → ℝ) (A B : ℝ) :=
  Tendsto (fun n => ∫ s in Icc (0:ℝ) 1, sample d N A n s)
    atTop (𝓝 (∫ s in Icc (0:ℝ) 1, model d A B s))

def ShellFloor (d : ℕ) (N : ℝ → ℝ) (A : ℝ) :=
  ∀ p q : ℝ, p ≤ q → Lower (fun n => sample d N A n q - sample d N A n p)
    (A * (d*(q-p)))

def defect (d : ℕ) (N : ℝ → ℝ) (A B : ℝ) (n : ℕ) (s : ℝ) :=
  sample d N A n s - model d A B s

theorem UnitMean.side (hu : UnitMean d N A B) (hm : MonotoneOn N (Ioi 0))
    (hf : ShellFloor d N A) {q : ℝ} (c : ℝ)
    (hc : c = 1 ∧ 1 ≤ q ∨ c = -1 ∧ q ≤ 0) :
    Lower (fun n => c * defect d N A B n q) 0 := by
  let I := Icc (0:ℝ) 1
  let F := fun n s => c * (sample d N A n q - sample d N A n s)
  let G := fun s => c * (model d A B q - model d A B s)
  have hi := sample_mono hm A d 0 1
  have hI : ∀ᶠ n in atTop, IntegrableOn (sample d N A n) I := by
    filter_upwards [hi] with n hn
    exact hn.integrableOn_isCompact isCompact_Icc
  have ig : IntegrableOn (model d A B) I :=
    (show Continuous (model d A B) by unfold model; fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc
  have ic (b : ℝ) : IntegrableOn (fun _ => b) I :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hl : Lower (fun n => ∫ s in I, F n s) (∫ s in I, G s) := by
    refine lower_integral (hI.mono fun n hn => ((ic _).sub hn).const_mul c) ?_
      (((ic _).sub ig).const_mul c) ?_
    · filter_upwards [sample_mono hm A d (min q 0) (max q 1)] with n hn
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with s hs
      have hq : q ∈ Icc (min q 0) (max q 1) := ⟨min_le_left _ _,le_max_left _ _⟩
      have hs' : s ∈ Icc (min q 0) (max q 1) :=
        ⟨(min_le_right _ _).trans hs.1,hs.2.trans (le_max_right _ _)⟩
      unfold F
      rcases hc with ⟨rfl,h⟩|⟨rfl,h⟩
      · simpa using sub_nonneg.mpr (hn hs' hq (hs.2.trans h))
      · simpa using sub_nonneg.mpr (hn hq hs' (h.trans hs.1))
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with s hs
    unfold F G model
    rcases hc with ⟨rfl,h⟩|⟨rfl,h⟩
    · simp only [one_mul,add_sub_add_right_eq_sub,← mul_sub]
      exact hf s q (hs.2.trans h)
    · simp only [neg_one_mul,neg_sub,add_sub_add_right_eq_sub,← mul_sub]
      convert hf q s (h.trans hs.1) using 1
      ring
  have hh := (show Tendsto _ _ _ from hu).const_mul c
  intro b hb
  filter_upwards [hI,hl ((∫ s in I, G s)+b/2) (by linarith),
    hh.eventually (lt_mem_nhds (show c*(∫ s in I, model d A B s)+b/2 <
      c*(∫ s in I, model d A B s) by linarith))] with n hn hn' hx
  have hconst (z : ℝ) : (∫ _ in I, z) = z := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le zero_le_one]; ring
  simp only [F,G,integral_const_mul,integral_sub (ic _) hn,integral_sub (ic _) ig,hconst] at hn'
  unfold defect
  unfold I at *
  linarith


end Weyl.Windows
