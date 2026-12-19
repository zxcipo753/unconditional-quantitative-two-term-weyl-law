module

public import TwoTermWeylLawLean.ContactJets

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {q : ℕ} {T : Trial d}

/-- A system of smooth reflected germs. Rank will be deduced from
the normal equations and the differential of the incoming chart. -/
structure Germs (q j : ℕ) (T : Trial d) : Prop where
  a : ContDiffAt ℝ ∞ T.a 0
  b : ContDiffAt ℝ ∞ T.b 0
  u : ∀ i ≤ q, ContDiffAt ℝ ∞ (T.u i) 0
  P : ∀ i ∈ Icc 1 q, ContDiffAt ℝ ∞ (T.P i) 0
  l : ∀ i ∈ Icc 1 q, ContDiffAt ℝ ∞ (T.l i) 0
  unit : ∀ i ≤ q, same j (fun s => ⟪T.u i s,T.u i s⟫) (fun _ => 1)
  close : same j (T.u q) (T.u 0)
  angle : same j (fun s => dropLast (T.u 0 s)) (fun s => last (T.u 0 s) • T.a s)
  base : same j (fun s => dropLast (T.P 1 s)) (fun s => T.b s + last (T.P 1 s) • T.a s)
  nz : last (T.u 0 0) ≠ 0
  invertible : Function.Bijective (fderiv ℝ (fun s => (T.a s,T.b s)) 0)
  edge : ∀ i ∈ Icc 1 q, same j (fun s => T.P (if i = q then 1 else i+1) s - T.P i s)
    (fun s => T.l i s • T.u i s)
  normal : ∀ i ∈ Icc 1 q, ∀ k, same (j-1)
    (fun s => ⟪T.jump i s,fderiv ℝ (T.P i) s (axis k)⟫) (fun _ => 0)
  pos : ∀ i ∈ Icc 1 q, 0 < T.l i 0
  jump : ∀ i ∈ Icc 1 q, 0 < ‖T.jump i 0‖ ^ 2

theorem at_test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V k → F} (hf : ContDiffAt ℝ ∞ f 0) (x : V k) :
    TestD f 0 x (fderiv ℝ f 0 x) := TestD.of_diff (hf.differentiableAt (by simp)) x

theorem Germs.wall (h : Germs q j T) (i : ℕ) (hi : i ∈ Icc 1 q) (x : Lines d) :
    ⟪T.jump i 0,fderiv ℝ (T.P i) 0 x⟫ = 0 := by
  rw [← axis_expansion x,map_sum,inner_sum]
  apply Finset.sum_eq_zero
  intro a _
  have ht : ⟪T.jump i 0,fderiv ℝ (T.P i) 0 (axis a)⟫ = 0 := (h.normal i hi a).1
  rw [map_smul,real_inner_smul_right,ht,mul_zero]

theorem Germs.symmetry (h : Germs q j T) (hj : 2 ≤ j) (i : ℕ) (hi : i ∈ Icc 1 q)
    (x y : Lines d) :
    ⟪fderiv ℝ (T.u (i-1)) 0 x - fderiv ℝ (T.u i) 0 x,fderiv ℝ (T.P i) 0 y⟫ =
    ⟪fderiv ℝ (T.u (i-1)) 0 y - fderiv ℝ (T.u i) 0 y,fderiv ℝ (T.P i) 0 x⟫ := by
  have hn : ContDiffAt ℝ ∞ (T.jump i) 0 :=
    (h.u _ ((Nat.sub_le i 1).trans hi.2)).sub (h.u i hi.2)
  have g := trunc_matchV _ (h.P i hi) j
  have f := trunc_matchV _ hn j
  have he (a) := ((f.lower (Nat.sub_le _ 1)).dot
    (g.axis_deriv (by omega) a)).eqs.trans (h.normal i hi a)
  have ht := normal_symmetry (trunc_polyV _ _).smooth (trunc_polyV _ _).smooth hj he x y
  rw [f.eqs.fst (by omega),g.eqs.fst (by omega)] at ht
  have hd : fderiv ℝ (T.jump i) 0 =
      fderiv ℝ (T.u (i-1)) 0 - fderiv ℝ (T.u i) 0 :=
    (((h.u _ ((Nat.sub_le i 1).trans hi.2)).differentiableAt (by simp)).hasFDerivAt.sub
      ((h.u i hi.2).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hd] at ht
  exact ht

theorem Germs.contacts (h : Germs q j T) (hq : 1 ≤ q) (hj : 2 ≤ j) : Contacts q T := by
  have hj' : 1 ≤ j := by omega
  refine ⟨incoming_injective hj' (h.u 0 (Nat.zero_le _)) (h.P 1 ⟨le_rfl,hq⟩) h.a h.b
    h.angle h.base h.nz h.invertible,fun i hi => (h.unit i hi).1,?_,h.wall,?_,h.symmetry hj,?_⟩
  · intro i hi x
    have ht := at_test (h.u i hi) x
    have he := (h.unit i hi).test hj' (ht.dot ht) (TestD.const _ _ 1)
    rw [real_inner_comm (fderiv ℝ (T.u i) 0 x)] at he
    linarith
  · intro i hi he
    have h₁ := h.jump i hi
    simp [he] at h₁
  · intro i hi x
    have hm : i ∈ Icc 1 q := ⟨hi.1,hi.2.le⟩
    have hn : i+1 ∈ Icc 1 q := ⟨by omega,hi.2⟩
    have he := h.edge i hm
    rw [ite_eq_right hi.2.ne] at he
    have hd := he.test hj' ((at_test (h.P _ hn) x).sub (at_test (h.P _ hm) x))
      ((at_test (h.l i hm) x).smul (at_test (h.u i hm.2) x))
    exact ⟨_,sub_eq_iff_eq_add'.mp hd⟩

theorem Germs.valid (h : Germs q j T) (hq : 1 ≤ q) (hj : 2 ≤ j) : Valid q j T :=
  ⟨h.a,h.b,h.u,h.P,h.l,h.unit,h.close,h.angle,h.base,h.nz,h.invertible,h.edge,h.normal,
    h.pos,h.jump,(h.contacts hq hj).rank⟩

end Jet
end Weyl
