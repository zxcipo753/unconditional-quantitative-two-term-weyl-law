module
public import TwoTermWeylLawLean.WindowInterior
public import TwoTermWeylLawLean.SystemCutoffs

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}

theorem Means.nonzero_tail (h : Means d N A B) (hd : 1 ≤ d) (ha : 0 < A) :
    ¬ (∀ᶠ t in atTop, N t = 0) := by
  intro hz
  have h₁ := h 0 1 (by norm_num)
  have h₂ := h 1 2 (by norm_num)
  norm_num only [Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat] at h₁ h₂
  rw [model_integral _ _ (by norm_num)] at h₁ h₂
  obtain ⟨M,hM⟩ := eventually_atTop.mp hz
  have he : ∀ᶠ n in atTop,
      (∫ s in Icc (0:ℝ) 1, sample d N A n s) = ∫ s in Icc (1:ℝ) 2, sample d N A n s := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)]
      with n hn
    have hh (a b : ℝ) (ha : 0 ≤ a) (hb : b-a = 1) :
        (∫ s in Icc a b, sample d N A n s) = (0-A*(n:ℝ)^d)/(n:ℝ)^(d-1) := by
      have he : (∫ s in Icc a b, sample d N A n s) =
          ∫ _ in Icc a b, (0-A*(n:ℝ)^d)/(n:ℝ)^(d-1) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [sample,hM _ (by linarith [hs.1])]
      rw [he,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith),hb,one_mul]
    exact (hh _ _ le_rfl (by norm_num)).trans (hh _ _ zero_le_one (by norm_num)).symm
  have hh := tendsto_nhds_unique (h₁.congr' he) h₂
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  unfold model at hh
  linarith only [hh,mul_pos ha hp]

def AverageLaw (Ω : Set (V d)) (N : ℝ → ℝ) (A B : ℝ) :=
  Means d N (A*vol Ω) (B*surf Ω)

theorem average_iff (hΩ : Domain Ω) (hm : MonotoneOn N (Ioi 0)) :
    AverageLaw Ω N A B ↔ Law Ω N A B :=
  means_iff (by have := hΩ.1; omega) hm

theorem volume_pos (hΩ : Domain Ω) : 0 < vol Ω :=
  ENNReal.toReal_pos (hΩ.2.2.1.measure_pos volume hΩ.2.1).ne'
    hΩ.2.2.2.1.measure_lt_top.ne

def PositiveMeans {F : Type} (Ω : Set (V d)) (mode : ℝ → F → Prop)
    (ip : F → F → ℂ) (A B : ℝ) :=
  AverageLaw Ω (fun t => (sSup (modeDims mode ip .closed (t^2)) : ℕ)) A B

theorem positive_iff {F : Type} {mode : ℝ → F → Prop} {ip : F → F → ℂ}
    (hΩ : Domain Ω) (ha : 0 < A) :
    PositiveMeans Ω mode ip A B ↔ PositiveLaw Ω mode ip 1 A B := by
  rw [positive_iff_closed zero_lt_one]
  simp only [div_one]
  let Z := modeDims mode ip .closed
  have hz : Monotone Z := by
    intro x y hxy n hn
    obtain ⟨u,s,hu,ho⟩ := hn
    exact ⟨u,s,fun i => ⟨(hu i).1,le_trans (hu i).2.1 hxy,(hu i).2.2⟩,ho⟩
  have hi (hb : ∀ E, BddAbove (Z E)) :
      MonotoneOn (fun t : ℝ => ((sSup (Z (t^2)) : ℕ):ℝ)) (Ioi 0) := by
    intro x hx y _ hxy
    exact Nat.cast_le.mpr (csSup_le_csSup' (hb _)
      (hz (pow_le_pow_left₀ (le_of_lt hx) hxy _)))
  refine ⟨fun h => ?_,fun h => (average_iff hΩ (hi h.1)).mpr h.2⟩
  have hb (E) : BddAbove (Z E) := by
    by_contra he
    apply Means.nonzero_tail h (by have := hΩ.1; omega) (mul_pos ha (volume_pos hΩ))
    filter_upwards [eventually_ge_atTop E,eventually_ge_atTop 1] with t ht ht'
    have hu : ¬ BddAbove (Z (t^2)) :=
      fun h => he (h.mono (hz (ht.trans (le_self_pow₀ ht' (by decide)))))
    change ((sSup (Z (t^2)) : ℕ):ℝ) = _
    rw [Nat.sSup_of_not_bddAbove hu,Nat.cast_zero]
  exact ⟨hb,(average_iff hΩ (hi hb)).mp h⟩

end Weyl.Windows
