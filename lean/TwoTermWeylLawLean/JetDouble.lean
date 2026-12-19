module

public import TwoTermWeylLawLean.JetLinearModel
public import TwoTermWeylLawLean.JetTwoObstruction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable (a b : Lines d →L[ℝ] V (d-1)) (hd : 1 ≤ d)

/-- Two horizontal tangent planes one unit apart, with independent
slope a and offset b. -/
def doubleTrial : Trial d where
  a := a
  b := b
  l := fun _ _ => 1
  u := fun i s => if i = 1 then -lifted a hd s else lifted a hd s
  P := fun i s => if i = 1 then horizontal d (b s)
    else horizontal d ((b-a) s) + -vertical hd

theorem double_velocity (i : ℕ) :
    let U := (doubleTrial a b hd).u i
    polyV 1 U ∧ same 1 (fun s => ⟪U s,U s⟫) (fun _ => 1) := by
  by_cases hi : i = 1
  · simp only [doubleTrial,hi,ite_true,inner_neg_left,inner_neg_right,neg_neg]
    refine ⟨?_,lifted_unit a hd⟩
    have he : (fun s => -lifted a hd s) =
        (fun s => (-(horizontal d).comp a) s + -vertical hd) := by
      funext x
      change -(horizontal d (a x) + vertical hd) = -(horizontal d (a x)) + -vertical hd
      abel
    rw [he]
    exact polyV_affine _ _
  · simp only [doubleTrial,ite_eq_right hi]
    exact ⟨lifted_poly a hd,lifted_unit a hd⟩

theorem double_position (i : ℕ) : polyV 1 ((doubleTrial a b hd).P i) := by
  by_cases hi : i = 1
  · simp only [doubleTrial,hi,ite_true]
    exact polyV_linear ((horizontal d).comp b)
  · simp only [doubleTrial,ite_eq_right hi]
    exact polyV_affine ((horizontal d).comp (b-a)) _

theorem double_rank (hb : Function.Surjective b) (hc : Function.Surjective (b-a)) (i : ℕ) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ ((doubleTrial a b hd).P i) 0).toLinearMap) = d-1 := by
  by_cases hi : i = 1
  · have he : (doubleTrial a b hd).P i = fun s => horizontal d (b s) + (0 : V d) := by
      funext s
      simp [doubleTrial,hi]
    rw [he]
    exact horizontal_full b 0 hb
  · have he : (doubleTrial a b hd).P i = fun s => horizontal d ((b-a) s) + -vertical hd := by
      funext s
      simp [doubleTrial,hi]
    rw [he]
    exact horizontal_full (b-a) (-vertical hd) hc

theorem double_side (s : Lines d) :
    (doubleTrial a b hd).P 2 s - (doubleTrial a b hd).P 1 s = -lifted a hd s := by
  change horizontal d (b s - a s) + -vertical hd - horizontal d (b s) =
    -(horizontal d (a s) + vertical hd)
  rw [map_sub]
  abel

theorem double_normal (i : ℕ) (hi : i ∈ Icc 1 2) :
    let T := doubleTrial a b hd
    (∀ k, same 0 (fun s => ⟪T.jump i s,fderiv ℝ (T.P i) s (axis k)⟫)
      (fun _ => 0)) ∧ 0 < ‖T.jump i 0‖ ^ 2 := by
  have hn : vertical hd ≠ 0 := fun he =>
    one_ne_zero ((rear_vertical hd).symm.trans (by rw [he,map_zero]))
  have hp : 0 < ‖(2 : ℝ) • vertical hd‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (smul_ne_zero two_ne_zero hn)) 2
  have hj₁ : (doubleTrial a b hd).jump 1 0 = (2 : ℝ) • vertical hd := by
    simp [Trial.jump,doubleTrial,lifted,two_smul,sub_neg_eq_add]
  have hj₂ : (doubleTrial a b hd).jump 2 0 = -((2 : ℝ) • vertical hd) := by
    norm_num [Trial.jump,doubleTrial,lifted,two_smul]
    abel
  have hh : i = 1 ∨ i = 2 := by rw [mem_Icc] at hi; omega
  rcases hh with rfl|rfl
  · refine ⟨fun k => same.zero ?_,by rw [hj₁]; exact hp⟩
    rw [hj₁,real_inner_smul_left]
    have ht := horizontal_normal b 0 hd (axis k)
    simp only [add_zero] at ht
    change 2 * ⟪vertical hd,fderiv ℝ (fun s => horizontal d (b s)) 0 (axis k)⟫ = 0
    rw [ht,mul_zero]
  · refine ⟨fun k => same.zero ?_,by rw [hj₂,norm_neg]; exact hp⟩
    rw [hj₂,inner_neg_left,real_inner_smul_left]
    change -(2 * ⟪vertical hd,fderiv ℝ
      (fun s => horizontal d ((b-a) s) + -vertical hd) 0 (axis k)⟫) = 0
    rw [horizontal_normal,mul_zero,neg_zero]

end Jet
end Weyl
