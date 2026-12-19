module
public import TwoTermWeylLawLean.R10Energy
public import TwoTermWeylLawLean.R10Unscreen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz

theorem far (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      ∀ {D : Set (V d)} {S : Spectrum d}, MeasurableSet D →
      ∀ (h : BasisFor Ω D 0 S) (c : Cut),
        (∫ ξ in outside d r, |defect h 1 c r ξ|) ≤ K*r^(d-1) := by
  obtain ⟨_,B,_,hB,hh⟩ := wavelength hΩ
  obtain ⟨L,_,hs⟩ := positive_screens Ω
  obtain ⟨C,hC,hc⟩ := mixed_surface hΩ
  have hd := hΩ.1
  refine ⟨2*C+(2*(4+d*L^2)+8)*B,by positivity,?_⟩
  filter_upwards [hh,hc,eventually_ge_atTop 1] with r hw he hr
  have hp : 0 < r := by linarith
  obtain ⟨k,hk,hkn,hkz,_,_,hks,hm⟩ := hw
  obtain ⟨w,hn,hw'⟩ := hs r k hp hk hkn hkz hks
  intro D S hD h c
  have hS := (constantOp_iff hD 0).mpr h
  have h₁ := energy_outside hΩ hD hS hr hk.continuous hw'
  have h₂ := (abs_le.mp (he hD hS)).1
  have h₃ := unscreen hΩ h hk.continuous hn hw' (outside d r) c
  have h₄ := mul_le_mul_of_nonneg_left (hm hD hS)
    (show 0 ≤ (2*(4+d*L^2)+8)*r by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg r)
  have hi : (∫ ξ in outside d r, |defect h 1 c r ξ|) =
      ∫ ξ in outside d r, Packets.density h 1 c r ξ := by
    apply setIntegral_congr_fun (show MeasurableSet (outside d r) from measurableSet_ball.compl)
    intro ξ hξ
    have hn' : ξ ∉ ball (0 : V d) (radius r) := by
      rw [mem_ball_zero_iff,not_lt]
      rw [outside,mem_compl_iff,mem_ball_zero_iff,not_lt] at hξ
      linarith [show 0 ≤ radius r by unfold radius; positivity]
    dsimp only
    rw [defect,flat,indicator_of_notMem hn',sub_zero,abs_of_nonneg
      (show 0 ≤ Packets.density h 1 c r ξ from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hi]
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  rw [show r^(d+1) = r^(d-1)*r^2 by rw [← pow_add]; congr 1; omega] at h₂
  rw [show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]] at h₄
  rw [show (finite_below h .closed r).toFinset = lowSet hS .closed r from rfl] at h₅
  linarith only [h₁,h₂,h₄,h₅]


end Weyl.Fringe
