module

public import TwoTermWeylLawLean.JetThreeGeometry

@[expose] public section
noncomputable section

open Set
open scoped RealInnerProductSpace ContDiff

namespace Weyl.Jet

variable {d : ℕ}

theorem Valid.germs {j q : ℕ} {T : Trial d} (h : Valid q j T) : Germs q j T :=
  ⟨h.a,h.b,h.u,h.P,h.l,h.unit,h.close,h.angle,h.base,h.nz,h.invertible,
    h.edge,h.normal,h.pos,h.jump⟩

theorem Germs.first_pair {T : Trial d} (h : Germs 3 3 T) :
    Joint (fderiv ℝ (T.P 1) 0) (fderiv ℝ (T.P 2) 0) := by
  have hc := h.contacts (by decide) (by decide)
  have h1 : 1 ∈ Icc 1 3 := ⟨le_rfl,by decide⟩
  have hj := hc.initial.bounce (hc.wall 1 h1) (hc.velocity 0 (by decide))
    (hc.transverse 1 h1).1 (hc.symmetric 1 h1)
  intro x ha hb
  obtain ⟨a,he⟩ := hc.flight 1 ⟨le_rfl,by decide⟩ x
  rw [ha,hb,zero_add] at he
  have e := congrArg (fun v => ⟪v,T.u 1 0⟫) he
  rw [inner_zero_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    hc.velocity 1 h1.2 x,hc.unit 1 h1.2,mul_zero,zero_add,mul_one] at e
  rw [← e,zero_smul,add_zero] at he
  exact hj x ha ((smul_eq_zero.mp he.symm).resolve_left (h.pos 1 h1).ne')

open Tri in
/-- Three independent reflecting germs cannot pass the third test.
Only two derivatives of the edges and of the normal equations are used. -/
theorem three_infeasible : ¬ feasible d 3 3 := by
  intro h
  obtain ⟨T,hu,hp,hl,ht⟩ : ∃ T : Trial d, (∀ i ≤ 3, ContDiff ℝ ∞ (T.u i)) ∧
      (∀ i ∈ Icc 1 3, ContDiff ℝ ∞ (T.P i)) ∧ (∀ i ∈ Icc 1 3, ContDiff ℝ ∞ (T.l i)) ∧
      Valid 3 3 T := by
    obtain ⟨T,ha,hb,hU,hc,hs,hb',hn,hi,hv⟩ := h
    have hU' := fun i h => (hU i h).1.smooth
    have hp := fun i h => (hv i h).1.smooth
    have hl := fun i h => (hv i h).2.1.smooth
    exact ⟨T,hU',hp,hl,ha.smooth.contDiffAt,hb.smooth.contDiffAt,
      fun i h => (hU' i h).contDiffAt,fun i h => (hp i h).contDiffAt,
      fun i h => (hl i h).contDiffAt,fun i h => (hU i h).2,hc,hs,hb',hn,hi,
      fun i h => (hv i h).2.2.1,fun i h => (hv i h).2.2.2.1,
      fun i h => (hv i h).2.2.2.2.1,fun i h => (hv i h).2.2.2.2.2.1,
      fun i h => (hv i h).2.2.2.2.2.2⟩
  have hr := ht.germs.first_pair
  have h1 : 1 ∈ Icc 1 3 := ⟨le_rfl,by decide⟩
  have h2 : 2 ∈ Icc 1 3 := ⟨by decide,by decide⟩
  have h3 : 3 ∈ Icc 1 3 := ⟨by decide,le_rfl⟩
  have h0 : 0 ≤ (3 : ℕ) := by decide
  have h₁ := ht.edge 1 h1
  have h₂ := ht.edge 2 h2
  have h₃ := ht.edge 3 h3
  simp only [show (1 : ℕ) ≠ 3 by decide,show (2 : ℕ) ≠ 3 by decide,
    ite_false,ite_true] at h₁ h₂ h₃
  have hc : Match 3 (T.u 3) (T.u 0) := ⟨ht.u 3 le_rfl,ht.u 0 h0,ht.close⟩
  have hca := h₃.trans ((Match.refl (ht.l 3 h3)).smul hc).eqs
  have hm (i) : same 2
      (fun s => ⟪T.u 2 s - T.u 0 s,der (T.P 3) (axis i) s⟫) (fun _ => 0) := by
    have hh := ((Match.refl (ht.u 2 h2.2)).sub (hc.symm.lower (by decide : 2 ≤ 3))).dot
      (Match.refl (((ht.P 3 h3).fderiv_right (by simp)).clm_apply
        (contDiffAt_const (c := axis i))))
    exact hh.eqs.trans (ht.normal 3 h3 i)
  have he : T.u 2 0 - T.u 0 0 ≠ 0 := by
    rw [← ht.close.1]
    exact ht.germs.contacts (by decide) (by decide) |>.turn 3 h3
  apply Triple.impossible (A := T.P 1) (B := T.P 2) (C := T.P 3)
    (u := T.u 1) (w := T.u 2) (v := T.u 0) (f := T.l 1) (g := T.l 2) (h := T.l 3)
  have hj := (ht.germs.contacts (by decide) (by decide)).turn
  exact ⟨⟨hp 1 h1,hp 2 h2,hu 1 h1.2,hl 1 h1,(ht.unit 1 h1.2).lower (by decide),
      h₁.lower (by decide),ht.pos 1 h1⟩,
    ⟨hp 2 h2,hp 3 h3,hu 2 h2.2,hl 2 h2,(ht.unit 2 h2.2).lower (by decide),
      h₂.lower (by decide),ht.pos 2 h2⟩,
    ⟨hp 3 h3,hp 1 h1,hu 0 h0,hl 3 h3,(ht.unit 0 h0).lower (by decide),
      hca.lower (by decide),ht.pos 3 h3⟩,
    ⟨hj 1 h1,ht.normal 1 h1⟩,⟨hj 2 h2,ht.normal 2 h2⟩,⟨he,hm⟩,hr⟩

theorem three_failure (d : ℕ) : 3 ∈ failures d 3 :=
  ⟨by decide,three_infeasible⟩

theorem three_index_le (d : ℕ) : index d 3 ≤ 3 := Nat.sInf_le (three_failure d)

end Weyl.Jet
