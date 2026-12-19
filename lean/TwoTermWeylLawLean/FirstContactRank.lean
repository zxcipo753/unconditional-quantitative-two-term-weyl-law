module

public import TwoTermWeylLawLean.JetToReturn

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {q : ℕ} {T : Trial d}

theorem Germs.symmetry_of_normal (h : Germs q j T)
    (hs : ∀ i ∈ Icc 1 q, ∀ k, same 1
      (fun s => ⟪T.jump i s,fderiv ℝ (T.P i) s (axis k)⟫) (fun _ => 0)) (i : ℕ) (hi : i ∈ Icc 1 q)
    (x y : Lines d) :
    ⟪fderiv ℝ (T.u (i-1)) 0 x - fderiv ℝ (T.u i) 0 x,fderiv ℝ (T.P i) 0 y⟫ =
    ⟪fderiv ℝ (T.u (i-1)) 0 y - fderiv ℝ (T.u i) 0 y,fderiv ℝ (T.P i) 0 x⟫ := by
  have hn : ContDiffAt ℝ ∞ (T.jump i) 0 :=
    (h.u _ ((Nat.sub_le i 1).trans hi.2)).sub (h.u i hi.2)
  have g := trunc_matchV _ (h.P i hi) 2
  have f := trunc_matchV _ hn 2
  have he (a) := ((f.lower (Nat.sub_le _ 1)).dot
    (g.axis_deriv (by omega) a)).eqs.trans (hs i hi a)
  have ht := normal_symmetry (trunc_polyV _ _).smooth (trunc_polyV _ _).smooth (j := 2) le_rfl he x y
  rw [f.eqs.fst (by omega),g.eqs.fst (by omega)] at ht
  have hd : fderiv ℝ (T.jump i) 0 =
      fderiv ℝ (T.u (i-1)) 0 - fderiv ℝ (T.u i) 0 :=
    (((h.u _ ((Nat.sub_le i 1).trans hi.2)).differentiableAt (by simp)).hasFDerivAt.sub
      ((h.u i hi.2).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hd] at ht
  exact ht

theorem Germs.contacts_of_normal (h : Germs q j T) (hq : 1 ≤ q) (hj : 1 ≤ j)
    (hs : ∀ i ∈ Icc 1 q, ∀ k, same 1
      (fun s => ⟪T.jump i s,fderiv ℝ (T.P i) s (axis k)⟫) (fun _ => 0)) : Contacts q T := by
  have hj' : 1 ≤ j := by omega
  refine ⟨incoming_injective hj' (h.u 0 (Nat.zero_le _)) (h.P 1 ⟨le_rfl,hq⟩) h.a h.b
    h.angle h.base h.nz h.invertible,fun i hi => (h.unit i hi).1,?_,h.wall,?_,h.symmetry_of_normal hs,?_⟩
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


variable {Ω : Set (V d)} {x : Logbook d} {C : Slice d}

/-- The actual mirrors satisfy the normal equations independently of
the order to which the section returns. This also treats order one. -/
theorem Cycle.contacts (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (hq : 1 ≤ q) (hj : 1 ≤ j) (hf : Flat Ω q j x) : Contacts q (realization Ω x C) :=
  (h.germs hΩ hc hf).contacts_of_normal hq hj (h.normal (j := 2) hΩ hc)

theorem trial_of_flat_pos (hΩ : Domain Ω) (hq : 1 ≤ q) (hj : 1 ≤ j)
    (hx : x ∈ periodicRecords Ω q) (hf : Flat Ω q j x) : feasible d q j := by
  have h := recorded_cycle hΩ hx
  obtain ⟨C,hC⟩ := slice_exists (le_trans (by decide) hΩ.1) x.1 h.hist.1
  have g := h.germs hΩ hC hf
  have hv : Valid q j (realization Ω x C) :=
    ⟨g.a,g.b,g.u,g.P,g.l,g.unit,g.close,g.angle,g.base,g.nz,g.invertible,g.edge,
      g.normal,g.pos,g.jump,(h.contacts hΩ hC hq hj hf).rank⟩
  exact hv.feasible hq hj

theorem order_le_index (hΩ : Domain Ω) (hq : 1 ≤ q) (hj : (failures d q).Nonempty)
    (hx : x ∈ periodicRecords Ω q) :
    ∃ n ∈ Icc 1 (index d q), iteratedFDeriv ℝ n (sectionDefect Ω q x) x.1 ≠ 0 := by
  have h : index d q ∈ failures d q := Nat.sInf_mem hj
  by_contra! hf
  exact h.2 (trial_of_flat_pos hΩ hq h.1 hx hf)

end Jet
end Weyl
