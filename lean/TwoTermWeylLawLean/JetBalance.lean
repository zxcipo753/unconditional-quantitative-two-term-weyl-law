module
public import TwoTermWeylLawLean.JetInfinitePath

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Jet
open Variation
open scoped RealInnerProductSpace

variable {d q j k : ℕ} {T : Trial d}

def bending (T : Trial d) (i : ℕ) (x : Lines d) :=
  ⟪fderiv ℝ (T.u (i-1)) 0 x - fderiv ℝ (T.u i) 0 x,fderiv ℝ (T.P i) 0 x⟫

def kinetic (T : Trial d) (i : ℕ) (x : Lines d) :=
  T.l i 0 * ‖fderiv ℝ (T.u i) 0 x‖^2

theorem Germs.balance (h : Germs q j T) (hq : 1 ≤ q) (hj : 2 ≤ j) (x : Lines d) :
    ∑ i ∈ Finset.range q, bending T (i+1) x =
    ∑ i ∈ Finset.range q, kinetic T (i+1) x := by
  let f := fun i => ⟪fderiv ℝ (T.u i) 0 x,fderiv ℝ (T.P (if i=q then 1 else i+1)) 0 x⟫
  have hj' : 1 ≤ j := by omega
  have he (i : ℕ) (hi : i ∈ Finset.range q) :
      kinetic T (i+1) x - bending T (i+1) x = f (i+1) - f i := by
    have hl := Finset.mem_range.mp hi
    have hm : i+1 ∈ Icc 1 q := ⟨Nat.succ_pos _,hl⟩
    have hn := cyclic_mem hm
    have hd := (h.edge (i+1) hm).test hj'
      ((at_test (h.P _ hn) x).sub (at_test (h.P _ hm) x))
      ((at_test (h.l _ hm) x).smul (at_test (h.u _ hm.2) x))
    have hc := congrArg (fun v => ⟪fderiv ℝ (T.u (i+1)) 0 x,v⟫) hd
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,
      (h.contacts hq hj).velocity _ hm.2 x,real_inner_self_eq_norm_sq,mul_zero,add_zero] at hc
    simp only [kinetic,bending,inner_sub_left,Nat.add_sub_cancel,f,ite_eq_right hl.ne]
    linarith
  have hc := h.close.test hj' (at_test (h.u q le_rfl) x) (at_test (h.u 0 (Nat.zero_le _)) x)
  have hh := Finset.sum_congr (rfl : Finset.range q = Finset.range q) he
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub] at hh
  simp only [f,hc,ite_true,ite_eq_right (show 0 ≠ q by omega),zero_add,sub_self] at hh
  exact (sub_eq_zero.mp hh).symm

theorem Germs.focusing (h : Germs q j T) (hj : 2 ≤ j) (hk : k ∈ Icc 1 q)
    {x : Lines d} (hx : x ≠ 0) (hp : fderiv ℝ (T.P k) 0 x = 0) :
    0 < ∑ i ∈ Finset.range q, bending T (i+1) x := by
  have hq := hk.1.trans hk.2
  have hc := h.contacts hq hj
  have hi := (hc.joint k hk).bounce (hc.wall k hk)
    (hc.velocity _ ((Nat.sub_le _ _).trans hk.2)) (hc.transverse k hk).1 (hc.symmetric k hk)
  have hn : fderiv ℝ (T.u k) 0 x ≠ 0 := fun hz => hx (hi x hp hz)
  rw [h.balance hq hj]
  apply Finset.sum_pos'
  · exact fun i hi => mul_nonneg (h.pos _ ⟨Nat.succ_pos _,Finset.mem_range.mp hi⟩).le (sq_nonneg _)
  · refine ⟨k-1,Finset.mem_range.mpr (by have := hk.1; have := hk.2; omega),?_⟩
    rw [Nat.sub_add_cancel hk.1]
    exact mul_pos (h.pos k hk) (pow_pos (norm_pos_iff.mpr hn) 2)

end Weyl.Jet
