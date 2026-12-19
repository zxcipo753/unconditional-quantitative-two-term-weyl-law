module
public import TwoTermWeylLawLean.JetFocusRank

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Jet
open Variation
open scoped RealInnerProductSpace
variable {d q j k : ℕ} {T : Trial d}

def width (T : Trial d) (x : Lines d) (i : ℕ) :=
  ‖tang (T.u i 0) (fderiv ℝ (T.P i) 0 x)‖

theorem width_switch {v u w : V d} (hu : ⟪u,u⟫ = 1) (hw : ⟪w,w⟫ = 1)
    (he : ⟪u-w,v⟫ = 0) : ‖tang u v‖ = ‖tang w v‖ := by
  rw [inner_sub_left] at he
  have hh := sub_eq_zero.mp he
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  simp only [← real_inner_self_eq_norm_sq,tang,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,hu,hw,real_inner_comm u v,real_inner_comm w v,hh]

theorem width_drift {u p r v : V d} {l a : ℝ} (hu : ⟪u,u⟫ = 1) (hv : ⟪v,u⟫ = 0)
    (hl : 0 < l) (he : r-p = l • v + a • u) :
    |‖tang u r‖ - ‖tang u p‖| ≤ l * ‖v‖ := by
  have hh : tang u r - tang u p = l • v := by
    rw [sub_eq_iff_eq_add.mp he]
    simp only [tang,inner_add_left,real_inner_smul_left,hu,hv,mul_zero,mul_one,
      zero_add,add_smul]
    abel
  exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [hh,norm_smul,Real.norm_of_nonneg hl.le])

theorem Germs.edge_width (h : Germs q j T) (hj : 2 ≤ j) {i : ℕ}
    (hi : i ∈ Icc 1 q) (x : Lines d) :
    |width T x (if i=q then 1 else i+1) - width T x i| ≤
      T.l i 0 * ‖fderiv ℝ (T.u i) 0 x‖ := by
  let r := if i=q then 1 else i+1
  have hr : r ∈ Icc 1 q := cyclic_mem hi
  have hc := h.contacts (hi.1.trans hi.2) hj
  have he : T.u (r-1) 0 = T.u i 0 := by
    unfold r
    split
    · next hh => rw [hh]; exact h.close.1.symm
    · simp
  have hw := hc.wall r hr x
  rw [Trial.jump,he] at hw
  have hd := (h.edge i hi).test (by omega : 1 ≤ j)
    ((at_test (h.P r hr) x).sub (at_test (h.P i hi) x))
    ((at_test (h.l i hi) x).smul (at_test (h.u i hi.2) x))
  change |width T x r - width T x i| ≤ _
  rw [width,← width_switch (hc.unit i hi.2) (hc.unit r hr.2) hw]
  exact width_drift (hc.unit i hi.2) (hc.velocity i hi.2 x) (h.pos i hi) hd


end Weyl.Jet
