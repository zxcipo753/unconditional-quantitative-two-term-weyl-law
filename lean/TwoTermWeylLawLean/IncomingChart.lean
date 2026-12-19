module

public import TwoTermWeylLawLean.JetLinearModel
public import TwoTermWeylLawLean.TrialRank

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

open scoped InnerProductSpace

/-- An affine slice in the ambient phase space, transverse to both
translation along the ray and changes of speed. -/
structure Slice (d : ℕ) where
  O : V d ≃ₗᵢ[ℝ] V d
  z : Lines d → Phase d
  a : Lines d → V (d-1)
  b : Lines d → V (d-1)

structure SliceAt (p : Phase d) (C : Slice d) : Prop where
  zero : C.z 0 = p
  smooth : ContDiff ℝ ∞ C.z
  angle : ContDiff ℝ ∞ C.a
  base : ContDiff ℝ ∞ C.b
  scale : ∀ s, rear d (C.O (C.z s).2) ≠ 0
  slope : ∀ s, front d (C.O (C.z s).2) = rear d (C.O (C.z s).2) • C.a s
  line : ∀ s, front d (C.O (C.z s).1) = C.b s + rear d (C.O (C.z s).1) • C.a s
  bij : Function.Bijective (fderiv ℝ (fun s => (C.a s,C.b s)) 0)

theorem slice_exists (hd : 1 ≤ d) (p : Phase d) (hv : p.2 ≠ 0) :
    ∃ C, SliceAt p C := by
  have hh : ‖vertical hd‖ = 1 := by
    have ht := (vertical_dot hd _).trans (rear_vertical hd)
    rw [real_inner_self_eq_norm_sq] at ht
    nlinarith [norm_nonneg (vertical hd)]
  let r := ‖p.2‖
  have hr : 0 < r := norm_pos_iff.mpr hv
  let O := (ℝ ∙ (p.2 - r • vertical hd))ᗮ.reflection
  have hO : O p.2 = r • vertical hd := Submodule.reflection_sub
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hh,mul_one])
  obtain ⟨a,b,hi,_,_⟩ := split_lines d
  let w := O p.1
  let B := fun s => b s + front d w
  let X := fun s => w + horizontal d (b s + rear d w • a s)
  let U := fun s => r • (horizontal d (a s) + vertical hd)
  let Z := fun s => (O.symm (X s),O.symm (U s))
  have hX : ContDiff ℝ ∞ X := contDiff_const.add ((horizontal d).contDiff.comp
    (b.contDiff.add (a.contDiff.const_smul _)))
  have hU : ContDiff ℝ ∞ U :=
    (((horizontal d).contDiff.comp a.contDiff).add contDiff_const).const_smul _
  have hZ : ContDiff ℝ ∞ Z :=
    (O.symm.contDiff.comp hX).prodMk (O.symm.contDiff.comp hU)
  refine ⟨⟨O,Z,a,B⟩,?_,hZ,a.contDiff,b.contDiff.add contDiff_const,?_,?_,?_,?_⟩
  · change Z 0 = p
    have hx : X 0 = w := by simp [X]
    have hu : U 0 = O p.2 := by simp [U,hO]
    simp [Z,hx,hu,w]
  · intro s
    change rear d (O (O.symm (U s))) ≠ 0
    unfold U
    rw [O.apply_symm_apply,map_smul,map_add,rear_horizontal,rear_vertical,
      zero_add,smul_eq_mul,mul_one]
    exact hr.ne'
  · intro s
    change front d (O (O.symm (U s))) = rear d (O (O.symm (U s))) • a s
    simp only [O.apply_symm_apply,U,map_smul,map_add,front_horizontal,rear_horizontal,
      front_vertical,rear_vertical,zero_add,add_zero,smul_eq_mul,mul_one]
  · intro s
    change front d (O (O.symm (X s))) = B s + rear d (O (O.symm (X s))) • a s
    simp only [O.apply_symm_apply,X,B,map_add,front_horizontal,rear_horizontal,add_zero]
    abel
  · have ht : HasFDerivAt (fun s => (a s,B s)) (a.prod b) 0 :=
      a.hasFDerivAt.prodMk (b.hasFDerivAt.add_const _)
    change Function.Bijective (fderiv ℝ (fun s => (a s,B s)) 0)
    rw [ht.fderiv]
    rw [(a.hasFDerivAt.prodMk b.hasFDerivAt).fderiv] at hi
    exact hi

end Jet
end Weyl
