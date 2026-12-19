module

public import TwoTermWeylLawLean.Upgrade58.AbelHeat
public import TwoTermWeylLawLean.Upgrade58.CountFromNatural
public import TwoTermWeylLawLean.Upgrade58.WeightedLaw

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- The tangent inequality for the exponential bounds the change of heat
trace in terms of the unshifted, heat-weighted boundary mass. -/
theorem heat_difference (hΩ : Domain Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {t : ℝ} (hp : 0 < t) (hz : Summable (heatTerm S t))
    (hr : Summable (heatTerm R t))
    (hb : Summable (fun j => heatTerm R t j * ‖wallVector hR j‖^2)) :
    (∑' j, heatTerm R t j) - (∑' j, heatTerm S t j) ≤
      t * ‖T-U‖ * ∑' j, heatTerm R t j * ‖wallVector hR j‖^2 := by
  let w := fun j => -(‖T-U‖ * ‖wallVector hR j‖^2)
  have hw (j) : let x := wallVector hR j
      ⟪x,T x⟫.re + w j ≤ ⟪x,U x⟫.re := by
    let x := wallVector hR j
    have h := (Complex.re_le_norm ⟪x,(T-U) x⟫).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((T-U).le_opNorm x) (norm_nonneg _)))
    change ⟪x,T x - U x⟫.re ≤ _ at h
    rw [inner_sub_right,Complex.sub_re] at h
    change ⟪x,T x⟫.re + -(‖T-U‖ * ‖x‖^2) ≤ ⟪x,U x⟫.re
    linarith
  obtain ⟨hs,hs'⟩ := heat_gain hΩ ht hS hR hw hp hz
  refine (sub_le_sub_left hs' _).trans ?_
  rw [← hr.tsum_sub hs,← tsum_mul_left]
  refine (hr.sub hs).tsum_le_tsum (fun j => ?_) (hb.mul_left _)
  dsimp only [heatTerm,w]
  rw [show -t * (R.μ j - -(‖T-U‖ * ‖wallVector hR j‖^2)) =
    -t * R.μ j + -t * (‖T-U‖ * ‖wallVector hR j‖^2) by ring,exp_add]
  linarith [mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-t * (‖T-U‖ * ‖wallVector hR j‖^2))) (exp_pos (-t * R.μ j)).le]

/-- No heat trace input is needed. A unit band estimate for the natural
boundary condition suffices for *both* constant Robin endpoints. -/
theorem windows_of_natural (hΩ : Domain Ω)
    (hs : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hS : Realization Ω D (constantOp Ω 0) S) (hw : UnitWindow hS)
    {p m : ℝ} {P M : Spectrum d}
    (hm : Realization Ω D (constantOp Ω m) M)
    (hp : Realization Ω D (constantOp Ω p) P) :
    ScalarWindows hS M P := by
  have law (b : ℝ) (X : Spectrum d) (hx : Realization Ω D (constantOp Ω b) X) :=
    hw.count_law hΩ hs (constantOp_symm Ω b) hx .closed
  obtain ⟨A,hA,ha⟩ := heat_size hm (law m M hm)
  obtain ⟨_,_,hp'⟩ := heat_size hp (law p P hp)
  obtain ⟨K,hK,hk⟩ := hw.cumulative hΩ hm
  obtain ⟨C,hC,hc⟩ := heat_growth hm (w := fun j => ‖wallVector hm j‖^2)
    (fun j => sq_nonneg _) hK hk
  obtain ⟨F,hF,hf⟩ := hw.band
  let N := ‖constantOp Ω p - constantOp Ω m‖
  have hn : 0 ≤ N := norm_nonneg _
  refine ⟨A,N*C,F,hA,by positivity,hF,?_⟩
  filter_upwards [ha,hp',hc,eventually_ge_atTop 1] with r h₁ h₂ h₃ hr
  have hr' : 0 < r := by linarith
  let t := (r^2)⁻¹
  have ht : 0 < t := by unfold t; positivity
  refine ⟨⟨h₁.1,h₁.2,?_⟩,fun v hv hv' I hi => hf r hr (r+v) v (by linarith) hv.le
    (by linarith) I (fun i h => ⟨(hi i h).1,by linarith [(hi i h).2]⟩)⟩
  have hpow : t ^ (1 - (d : ℝ) / 2) = t * r ^ d := by
    unfold t
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr'.le,
      ← Real.rpow_neg hr'.le, ← Real.rpow_neg hr'.le, ← Real.rpow_natCast r d, ← Real.rpow_add hr']
    congr 1
    push_cast
    ring
  rw [hpow]
  exact (heat_difference hΩ (constantOp_symm Ω p) hp hm ht h₂.1 h₁.1 h₃.1).trans
    ((mul_le_mul_of_nonneg_left h₃.2 (by positivity : 0 ≤ t*N)).trans_eq (by ring))

theorem windows_of_unit (hΩ : Domain Ω) (hd : Partition Ω D) (he : LocalE Ω)
    (hS : Realization Ω D (constantOp Ω 0) S) (hw : UnitWindow hS)
    {p m : ℝ} {P M : Spectrum d}
    (hm : Realization Ω D (constantOp Ω m) M)
    (hp : Realization Ω D (constantOp Ω p) P) :
    ScalarWindows hS M P :=
  windows_of_natural hΩ ((mixed_count hΩ he hd (constantOp_symm Ω 0)).2 S hS .closed)
    hS hw hm hp

theorem weighted_of_unit (hΩ : Domain Ω) (hd : Partition Ω D) (he : LocalE Ω)
    (ht : U.IsSymmetric) (hS : Realization Ω D (constantOp Ω 0) S)
    (hw : UnitWindow hS) :
    (∃ R, Realization Ω D U R) ∧ ∀ R, Realization Ω D U R → ∀ c ψ,
      ContDiff ℝ ∞ ψ → WeightedLaw Ω D R c ψ := by
  obtain ⟨M,hm⟩ := (he D hd (fun _ => -(‖U‖+1)) contDiff_const).1
  obtain ⟨P,hp⟩ := (he D hd (fun _ => ‖U‖) contDiff_const).1
  have hD := hd.2.1.measurableSet
  exact mixed_weighted hΩ hd he ht hS hm hp (windows_of_unit hΩ hd he hS hw
    ((constantOp_iff hD _).mpr hm) ((constantOp_iff hD _).mpr hp))

end Weyl.Upgrade58.NonlocalRobinTraceNorm
