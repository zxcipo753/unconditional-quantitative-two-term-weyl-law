module
public import TwoTermWeylLawLean.R9Ivrii.BallPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! ## The sharp dimensions in Theorem A, §18.4
On the equilateral level the flight time is constant. The elapsed time
can be recovered from the scalar product of position and velocity, which
provides a smooth left inverse of suspension on this level. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
namespace Ivrii.Ball

variable {d : ℕ} {z : State d}

def altitude := Real.sqrt 3 / 2

theorem altitude_pos : 0 < altitude := by unfold altitude; positivity
theorem altitude_sq : altitude ^ 2 = 3 / 4 := by
  rw [altitude, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem frame_exists (hd : 2 ≤ d) : (faces d altitude).Nonempty := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  have hij : i ≠ j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  have hi : ‖e i‖ = 1 := e.orthonormal.1 i
  have hj : ‖e j‖ = 1 := e.orthonormal.1 j
  have ho := e.orthonormal.inner_eq_zero hij
  let v := (-altitude) • e i + (1/2 : ℝ) • e j
  have he : ⟪e i, v⟫ = -altitude := by
    rw [show v = (-altitude) • e i + (1/2 : ℝ) • e j from rfl,
      inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hi, ho]
    ring
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [v]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
      norm_smul, norm_smul, hi, hj, norm_neg, Real.norm_of_nonneg altitude_pos.le,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    nlinarith [altitude_sq]
  have hinc : incidence (state (e i) v) = altitude := by
    rw [incidence, pos_state, vel_state, he, neg_neg]
  exact ⟨state (e i) v, section_iff.mpr ⟨hi, hv, hinc.symm ▸ altitude_pos⟩, hinc⟩

theorem tri_positions (h : z ∈ faces d altitude) :
    pos (B (table d) (B (table d) z)) = -pos (B (table d) z) - pos z := by
  have ht : 2 * cosine z = -1 := by rw [cosine, h.2, altitude_sq]; norm_num
  rw [recurrence h.1, ht, neg_one_smul]

theorem tri_next (h : z ∈ faces d altitude) : B (table d) z ∈ faces d altitude :=
  ⟨next_mem h.1, (invariant h.1).trans h.2⟩

theorem tri_close (h : z ∈ faces d altitude) : z ∈ fixed (table d) 3 := by
  let b := B (table d)
  have h3 : pos (b (b (b z))) = pos z := by
    rw [tri_positions (tri_next h), tri_positions h]
    abel
  have h4 : pos (b (b (b (b z)))) = pos (b z) := by
    rw [tri_positions (tri_next (tri_next h)), h3, tri_positions h]
    abel
  have hvel : vel (b (b (b z))) = vel z := by
    have hm : b (b (b z)) ∈ faces d altitude := tri_next (tri_next (tri_next h))
    have hc := chord hm.1
    rw [hm.2] at hc
    have hc' := chord h.1
    rw [h.2] at hc'
    change pos (b (b (b (b z)))) = _ at hc
    rw [h4, h3] at hc
    exact smul_right_injective (E d) (mul_pos two_pos altitude_pos).ne'
      (add_left_cancel (hc.symm.trans hc'))
  refine ⟨⟨h.1, fun i _ => regular (all_hits h.1 i).1⟩, ?_⟩
  change b (b (b z)) = z
  exact (eta_state _).symm.trans (by rw [h3, hvel, eta_state])

theorem gram_eq_iff : gram z = (1, 1, -altitude) ↔ z ∈ faces d altitude := by
  constructor
  · intro he
    simp only [gram, Prod.mk.injEq] at he
    have hp : ‖pos z‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (he.1.trans (one_pow _).symm)
    have hv : ‖vel z‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (he.2.1.trans (one_pow _).symm)
    have hi : incidence z = altitude := by rw [incidence, he.2.2, neg_neg]
    exact ⟨section_iff.mpr ⟨hp, hv, hi.symm ▸ altitude_pos⟩, hi⟩
  · rintro ⟨hz, he⟩
    obtain ⟨hp, hv, _⟩ := section_iff.mp hz
    simp only [gram, hp, hv, one_pow, ← he, incidence, neg_neg]

theorem tri_rank (h : z ∈ faces d altitude) :
    ∃ D : State d →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt gram D z ∧ Function.Surjective D :=
  gram_rank (section_iff.mp h.1).1 h.1.2.1 (by rw [h.2, altitude_sq]; norm_num)

theorem section_sharp (hd : 2 ≤ d) :
    dimH (fixed (table d) 3) = ((2*d-3 : ℕ) : ℝ≥0∞) := by
  refine le_antisymm (fixed_dimension hd 3 (by decide)).1 ?_
  obtain ⟨z, hz⟩ := frame_exists hd
  obtain ⟨D, hd', hs⟩ := tri_rank hz
  have he := regular_level_lower (S := fixed (table d) 3) hd' hs
    (Eventually.of_forall (fun y hy => tri_close (gram_eq_iff.mp
      (hy.trans (gram_eq_iff.mpr hz)))))
  simpa only [state_rank, Module.finrank_prod, Module.finrank_self] using he

def elapsed (w : State d) := ⟪pos w, vel w⟫ + altitude
def recover (w : State d) : State d × ℝ :=
  (state (pos w - elapsed w • vel w) (vel w), elapsed w)

theorem recover_differentiable (d : ℕ) : Differentiable ℝ (recover (d := d)) := by
  have hp : Differentiable ℝ (pos (d := d)) := (location d).differentiable
  have hv : Differentiable ℝ (vel (d := d)) := (direction d).differentiable
  have ht : Differentiable ℝ (elapsed (d := d)) := (hp.inner ℝ hv).add_const _
  exact ((WithLp.contDiff_toLp.differentiable (n := 1) one_ne_zero).comp
    ((hp.sub (ht.smul hv)).prodMk hv)).prodMk ht

theorem left_inverse (h : z ∈ faces d altitude) (t : ℝ) :
    recover (state (ray z t) (vel z)) = (z,t) := by
  have ht : elapsed (state (ray z t) (vel z)) = t := by
    have hi := h.2
    rw [incidence] at hi
    rw [elapsed, pos_state, vel_state, ray, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, h.1.2.1]
    linarith
  rw [recover, ht, pos_state, vel_state, ray, add_sub_cancel_right, eta_state]

theorem flow_sharp (hd : 2 ≤ d) :
    dimH (suspend (table d) (fixed (table d) 3)) = ((2*d-2 : ℕ) : ℝ≥0∞) := by
  refine le_antisymm ((fixed_dimension hd 3 (by decide)).flow.trans
    (Nat.cast_le.mpr (by omega))) ?_
  let S := suspend (table d) (fixed (table d) 3)
  obtain ⟨z, hz⟩ := frame_exists hd
  obtain ⟨D, hd', hs⟩ := tri_rank hz
  let w : State d × ℝ := (z, altitude)
  have hf := hd'.comp w (ContinuousLinearMap.fst ℝ (State d) ℝ).hasStrictFDerivAt
  have hsur : Function.Surjective (D.comp (ContinuousLinearMap.fst ℝ (State d) ℝ)) := by
    intro y
    obtain ⟨a, ha⟩ := hs y
    exact ⟨(a,0), ha⟩
  have hmem : ∀ᶠ u in 𝓝 w, gram u.1 = gram z → u ∈ recover '' S := by
    have hI : w.2 ∈ Ioo 0 (2 * altitude) := ⟨altitude_pos, by
      change altitude < _
      linarith [altitude_pos]⟩
    filter_upwards [continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hI)] with u hu he
    have hy := gram_eq_iff.mp (he.trans (gram_eq_iff.mpr hz))
    refine ⟨state (ray u.1 u.2) (vel u.1), ⟨u.1, tri_close hy, u.2, ?_, rfl⟩, left_inverse hy _⟩
    rw [flight_eq hy.1, hy.2]
    exact hu
  have he := (regular_level_lower hf hsur hmem).trans
    (recover_differentiable d).differentiableOn.dimH_image_le
  simp only [Module.finrank_prod, state_rank, Module.finrank_self] at he
  exact (Nat.cast_le.mpr (by omega)).trans he

theorem sharp (hd : 2 ≤ d) : Sharp d :=
  ⟨smooth d, section_sharp hd, flow_sharp hd⟩

end Ivrii.Ball
