module
public import TwoTermWeylLawLean.R6Rank
public import TwoTermWeylLawLean.R6Homogeneous
public import TwoTermWeylLawLean.R6Moment

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows Module
variable {w : V d → ℝ} {p : ℝ} {m : ℕ}

def clampN (Ω : Set (V d)) (m : ℕ) (c : Cut) (t : ℝ) : ℝ :=
  (sSup (dimensions (clamped Ω m) (mass Ω) (energy Ω m) c (t^(2*m))) : ℕ)

theorem clamp_lower (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hm : 1 ≤ m)
    (hp : 0 < p) (hp' : p < 1)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (hn : ∀ x ∈ Ω, 0 ≤ 1-w x^2) :
    ∀ᶠ t : ℝ in atTop, ∀ c : Cut,
      count S.μ .closed 1 (p*t) - 2 * bulkTest Ω S (fun x => 1-w x^2) (p*t) ≤
        clampN Ω m c t := by
  obtain ⟨q,hpq,hq⟩ := exists_between hp'
  obtain ⟨B,hb⟩ := energy_tail hΩ h m hp hpq hq.le hw hs
  have hk : 0 < 1-q^(2*m) := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ hq (hp.trans hpq).le
      (show 2*m ≠ 0 by omega))
  have ht : Tendsto (fun t : ℝ => (1-q^(2*m))*t^(2*m)) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2*m ≠ 0)).const_mul_atTop hk
  filter_upwards [hb,ht.eventually (eventually_gt_atTop (2*B)),eventually_gt_atTop (0:ℝ)]
    with t hbt ht' ht₀
  intro c
  obtain ⟨W,hr,hW⟩ := mass_space hΩ h hw hn (p*t)
  refine hr.trans (Nat.cast_le.mpr (le_csSup (Clamped.bounded hΩ hm c _)
    (trial_dimension hΩ h hw hs W _ ?_ c)))
  intro z hz hz'
  have hf := hW z hz hz'
  refine ⟨lt_of_lt_of_le (by norm_num) hf,(hbt z hz').trans_lt ?_⟩
  have hl := mul_le_mul_of_nonneg_left hf (mul_nonneg hk.le (pow_nonneg ht₀.le (2*m)))
  rw [mul_pow]
  linarith only [ht',hl]

theorem clamp_upper (hΩ : Domain Ω) (h : BasisFor Ω (frontier Ω) 0 S)
    (hm : 1 ≤ m) (c : Cut) {t : ℝ} (ht : 0 < t) :
    clampN Ω m c t ≤ count S.μ .closed 1 t := by
  refine (Clamped.count_le hΩ h hm c ht).trans ?_
  simp only [count,pow_one,mul_one,Nat.cast_le]
  apply Set.ncard_le_ncard _ (finite_below h .closed t)
  intro i hi
  cases c
  · exact hi
  exact (show S.μ i < t^2 from hi).le

end Weyl.Packets
