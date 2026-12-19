module

public import TwoTermWeylLawLean.TrialMap

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {Ω : Set (V d)} {x : Logbook d} {q : ℕ} {C : Slice d}

theorem jump_formula (Ω : Set (V d)) (x : Logbook d) (C : Slice d)
    (i : ℕ) (s : Lines d) :
    let y := (trail Ω x C (i+1) s).1
    let v := (trail Ω x C i s).2
    (realization Ω x C).jump (i+1) s =
      ‖(C.z s).2‖⁻¹ • ((2 * ⟪v,normal Ω y⟫) • C.O (normal Ω y)) := by
  intro y v
  rw [Trial.jump,Nat.add_sub_cancel]
  change ‖(C.z s).2‖⁻¹ • C.O v -
    ‖(C.z s).2‖⁻¹ • C.O (reflect (normal Ω y) v) = _
  rw [← smul_sub,← map_sub,reflect,sub_sub_cancel,map_smul]

theorem Cycle.turns (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ∈ Icc 1 q) :
    0 < ‖(realization Ω x C).jump i 0‖ ^ 2 := by
  obtain _|i := i
  · exact (Nat.not_succ_le_zero _ hi.1).elim
  have hturn := h.hist.2.2.2.2 i (by have := hi.2; omega)
  rw [jump_formula,h.trail_zero hΩ hc (i+1) (hi.2.trans (Nat.le_succ _)),
    h.trail_zero hΩ hc i (by have := hi.2; omega)]
  apply pow_pos
  apply norm_pos_iff.mpr
  apply smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hc.nonzero 0)))
  apply smul_ne_zero (mul_ne_zero two_ne_zero hturn.2.2.1)
  apply norm_ne_zero_iff.mp
  rw [C.O.norm_map]
  exact (normal_norm hΩ hturn.2.1).trans_ne one_ne_zero

theorem wall_orthogonal {P : V k → V d} (hΩ : Domain Ω)
    (hp : ContDiffAt ℝ ∞ P 0) (hw : ∀ᶠ s in 𝓝 0, P s ∈ frontier Ω) (v : V k) :
    ∀ᶠ s in 𝓝 0, ⟪normal Ω (P s),fderiv ℝ P s v⟫ = 0 := by
  have hsd : sd Ω ∘ P =ᶠ[𝓝 0] fun _ => 0 := hw.mono fun _ hy => sd_boundary hy
  have hh : ContDiffAt ℝ 1 P 0 := hp.of_le (by simp)
  filter_upwards [hw,hh.eventually (by simp),hsd.fderiv (𝕜 := ℝ)] with s hy hd he
  have ht := ((hΩ.2.2.2.2 _ hy).differentiableAt (by simp)).hasFDerivAt.comp s
    (hd.differentiableAt one_ne_zero).hasFDerivAt
  rw [ht.fderiv,(hasFDerivAt_const (0 : ℝ) s).fderiv] at he
  rw [normal_eval,neg_eq_zero]
  exact DFunLike.congr_fun he v

theorem Cycle.normal_germ (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ∈ Icc 1 q) (a : Fin (2*(d-1))) :
    let T := realization Ω x C
    (fun s => ⟪T.jump i s,fderiv ℝ (T.P i) s (axis a)⟫) =ᶠ[𝓝 0] fun _ => 0 := by
  obtain _|i := i
  · exact (Nat.not_succ_le_zero _ hi.1).elim
  have hq := hi.2.trans (Nat.le_succ q)
  let P := fun s => (trail Ω x C (i+1) s).1
  have hp : ContDiffAt ℝ ∞ P 0 := (h.trail_diff hΩ hc _ hq).fst
  have hw := h.on_wall hΩ hc i (by have := hi.2; omega)
  have hh : ContDiffAt ℝ 1 P 0 := hp.of_le (by simp)
  filter_upwards [wall_orthogonal hΩ hp hw (axis a),hh.eventually (by simp)] with s he hs
  have hd : HasFDerivAt ((realization Ω x C).P (i+1))
      (C.O.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ P s)) s :=
    C.O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp s
      (hs.differentiableAt one_ne_zero).hasFDerivAt
  change ⟪(realization Ω x C).jump (i+1) s,
      fderiv ℝ ((realization Ω x C).P (i+1)) s (axis a)⟫ = 0
  rw [jump_formula,hd.fderiv,real_inner_smul_left,real_inner_smul_left]
  have ht : ⟪C.O (normal Ω (P s)),C.O (fderiv ℝ P s (axis a))⟫ = 0 :=
    (C.O.inner_map_map _ _).trans he
  exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ht)

theorem Cycle.normal (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ∈ Icc 1 q) (a : Fin (2*(d-1))) :
    let T := realization Ω x C
    same (j-1) (fun s => ⟪T.jump i s,fderiv ℝ (T.P i) s (axis a)⟫) (fun _ => 0) := by
  have hJ : ContDiffAt ℝ ∞ ((realization Ω x C).jump i) 0 :=
    (h.at_vel hΩ hc _ ((Nat.sub_le i 1).trans hi.2)).sub (h.at_vel hΩ hc i hi.2)
  have ht := (h.at_pos hΩ hc i (hi.2.trans (Nat.le_succ _))).fderiv_right
    (m := ∞) (by simp)
  exact (Match.germ (hJ.inner ℝ (ht.clm_apply contDiffAt_const))
    (h.normal_germ hΩ hc i hi a)).eqs

end Jet
end Weyl
