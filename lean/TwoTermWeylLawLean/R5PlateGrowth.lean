module
public import TwoTermWeylLawLean.R5PlateRank

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Plate
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm
open scoped ComplexConjugate
variable {d : ℕ} {Ω : Set (V d)} {f : Func d} {S : Spectrum d}

/-- No regularity theorem for eigenfunctions or Weyl asymptotic is used.
The bound holds simultaneously for all smooth trial restrictions. -/
theorem plate_growth (hΩ : Domain Ω) {α : ℝ}
    (ha : -1 / ((d : ℝ) - 1) < α) (hb : α < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop,
      ∀ P : Func d → Prop, (∀ f, P f → ContDiff ℝ ∞ f) → ∀ c,
      ((sSup (dimensions P (mass Ω) (plateEnergy Ω α) c (r^4)) : ℕ) : ℝ) ≤ B*r^d := by
  obtain ⟨S,hs⟩ := Dirichlet.basis hΩ
  obtain ⟨F,hF,h⟩ := plate_compare hΩ hs ha hb
  have hd := isClosed_frontier (s:=Ω) |>.measurableSet
  obtain ⟨A,hA,he⟩ := natural_growth hΩ hd ((constantOp_iff hd 0).mpr hs)
  refine ⟨((d:ℝ)+1)*A*F^d+1,by positivity,?_⟩
  filter_upwards [h,(tendsto_id.const_mul_atTop hF).eventually he,eventually_gt_atTop 0]
    with r hr hr' hp
  intro P hP c
  calc
    _ ≤ ((d:ℝ)+1) * count S.μ .closed 1 (F*r) := by
      simpa [count,below] using (Nat.cast_le (α:=ℝ)).mpr (hr P hP c)
    _ ≤ ((d:ℝ)+1) * (A*(F*r)^d) := mul_le_mul_of_nonneg_left hr' (by positivity)
    _ ≤ _ := by rw [mul_pow]; linarith only [show 0 ≤ r^d by positivity]

theorem clamped_growth (hΩ : Domain Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in atTop, ∀ m : ℕ, 1 ≤ m → ∀ c,
      ((sSup (dimensions (clamped Ω m) (mass Ω) (energy Ω m) c (r^(2*m))) : ℕ):ℝ)
        ≤ B*r^d := by
  obtain ⟨S,hs⟩ := Dirichlet.basis hΩ
  have hd := isClosed_frontier (s:=Ω) |>.measurableSet
  obtain ⟨A,hA,he⟩ := natural_growth hΩ hd ((constantOp_iff hd 0).mpr hs)
  refine ⟨A,hA,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with r hr hp
  intro m hm c
  refine le_trans (b:=((sSup (dimensions (clamped Ω m) (mass Ω) (energy Ω m)
    .closed (r^(2*m))) : ℕ):ℝ)) ?_ ((Clamped.count_le hΩ hs hm .closed hp).trans hr)
  apply Nat.cast_le.mpr
  apply csSup_le_csSup' (Clamped.bounded hΩ hm .closed _)
  rintro n ⟨u,hu⟩
  refine ⟨u,fun z hz => ?_⟩
  obtain ⟨hf,hp',hc⟩ := hu z hz
  exact ⟨hf,hp',by cases c; exact hc; exact le_of_lt hc⟩


end Weyl.Plate
