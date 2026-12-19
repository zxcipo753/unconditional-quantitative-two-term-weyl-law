module
public import TwoTermWeylLawLean.R9Ivrii.Frames
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-! ## All regular periods in the unit ball

The cosine of the angle subtended by a chord satisfies a Chebyshev
equation at every return. This bounds the number of incidence values
for each period without a choice of polar coordinates. -/

public section
noncomputable section
open Set MeasureTheory Polynomial Polynomial.Chebyshev
open scoped RealInnerProductSpace ENNReal ContDiff
namespace Ivrii.Ball

variable {d : ℕ} {z : State d}

theorem correlation (h : z ∈ sectionSpace (table d)) (q : ℕ) :
    ⟪pos z, pos ((B (table d))^[q] z)⟫ = (T ℝ q).eval (cosine z) := by
  induction q using Nat.twoStepInduction with
  | zero => simp [(section_iff.mp h).1]
  | one =>
    simp only [Function.iterate_one, Nat.cast_one, T_one, eval_X, chord h,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (section_iff.mp h).1, cosine, incidence]
    ring
  | more i hi hi' =>
    have hs := all_hits h i
    have hc : cosine ((B (table d))^[i] z) = cosine z := by
      simp only [cosine, hs.2]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      recurrence hs.1, hc, inner_sub_right, real_inner_smul_right,
      ← Function.iterate_succ_apply' (B (table d)) i z, hi, hi']
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub, eval_mul,
      eval_ofNat, eval_X]

theorem period_equation {q : ℕ} (h : z ∈ fixed (table d) q) :
    (T ℝ q).eval (cosine z) = 1 := by
  rw [← correlation h.1.1, h.2, real_inner_self_eq_norm_sq, (section_iff.mp h.1.1).1, one_pow]

theorem incidence_finite (d q : ℕ) (hq : 0 < q) :
    (incidence '' fixed (table d) q).Finite := by
  let F := fun x : ℝ => 1 - 2*x^2
  have hfinite : {x : ℝ | (T ℝ q).eval x = (1 : Polynomial ℝ).eval x}.Finite := by
    by_contra h
    have he := Polynomial.eq_of_infinite_eval_eq (T ℝ q) 1 h
    have hd := congrArg Polynomial.natDegree he
    simp only [natDegree_T, Int.natAbs_natCast, natDegree_one] at hd
    exact hq.ne' hd
  refine Set.Finite.of_finite_image (f := F) (hfinite.subset ?_) ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (period_equation hw).trans eval_one.symm
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
    apply (sq_eq_sq₀ (section_iff.mp hv.1.1).2.2.le (section_iff.mp hw.1.1).2.2.le).mp
    dsimp [F] at he
    linarith

theorem face_bound_all (hd : 2 ≤ d) (c : ℝ) : DimensionBounds (2*d-3) (faces d c) := by
  by_cases hc : c ^ 2 = 1
  · let p : E d → State d := fun x => state x (-x)
    have hp : DifferentiableOn ℝ p (frontier (table d)) :=
      (WithLp.contDiff_toLp.differentiable (n := 1) one_ne_zero).comp_differentiableOn
        (differentiableOn_id.prodMk differentiableOn_id.neg)
    have hh := (smooth d).boundary_bounds.image hp
    have hsub : faces d c ⊆ p '' frontier (table d) := by
      rintro w ⟨hw, rfl⟩
      obtain ⟨hx, hv, hi⟩ := section_iff.mp hw
      have hi1 : incidence w = 1 := (sq_eq_sq₀ hi.le zero_le_one).mp (by rw [hc, one_pow])
      have he : -pos w = vel w := by
        apply (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (x := -pos w) (by rw [norm_neg, hx]) hv).mp
        rw [inner_neg_left]
        exact hi1
      exact ⟨pos w, hw.1, by simp only [p, he, eta_state]⟩
    exact ⟨(hh.mono hsub).1.trans (Nat.cast_le.mpr (by omega)),
      (hh.mono hsub).2.trans (Nat.cast_le.mpr (by omega))⟩
  · exact face_bounds d hc

theorem fixed_dimension (hd : 2 ≤ d) (q : ℕ) (hq : 0 < q) :
    DimensionBounds (2*d-3) (fixed (table d) q) := by
  let A := incidence '' fixed (table d) q
  have : Countable A := (incidence_finite d q hq).countable.to_subtype
  apply (DimensionBounds.iUnion (fun c : A => face_bound_all hd c.val)).mono
  intro z hz
  exact mem_iUnion.mpr ⟨⟨incidence z, z, hz, rfl⟩, hz.1.1, rfl⟩

theorem periodic_dimension (hd : 2 ≤ d) :
    DimensionBounds (2*d-3) (periodic (table d)) :=
  DimensionBounds.iUnion fun q => fixed_dimension hd (q+1) (Nat.succ_pos _)

theorem ivrii (hd : 2 ≤ d) : IvriiNull (table d) := by
  have hb := periodic_dimension hd
  exact ⟨section_null_of_dim hd hb.1, flow_null_of_dim hd
    (hb.flow.trans (Nat.cast_le.mpr (by omega)))⟩

end Ivrii.Ball
