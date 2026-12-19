module

public import TwoTermWeylLawLean.Eikonal
public import TwoTermWeylLawLean.Backward

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

/-! The free line before and after a reflection is recorded at a common
time origin. At the impact time the two diagonal blocks of the
linearized change of line are the same orthogonal reflection. -/

variable {d : ℕ}

def shift (s : ℝ) : Phase d →L[ℝ] Phase d :=
  ContinuousLinearMap.prod ((ContinuousLinearMap.fst ℝ (V d) (V d)) + s • (ContinuousLinearMap.snd ℝ (V d) (V d)))
    (ContinuousLinearMap.snd ℝ (V d) (V d))

theorem shift_eval (s : ℝ) (z : Phase d) : shift s z = (z.1 + s • z.2,z.2) := rfl

theorem det_comp (A B : Phase d →L[ℝ] Phase d) :
    (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

theorem involution_abs_det {A : Phase d →L[ℝ] Phase d} (h : ∀ z, A (A z) = z) :
    |A.det| = 1 := by
  have he : A.comp A = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext h
  have ht := det_comp A A
  rw [he,show (ContinuousLinearMap.id ℝ (Phase d)).det = 1 from LinearMap.det_id] at ht
  rcases sq_eq_one_iff.mp (by rw [sq,← ht] : A.det ^ 2 = 1) with ha|ha <;> simp [ha]

theorem shear_abs_det {A : Phase d →L[ℝ] Phase d}
    (h₁ : ∀ z, (A z).1 = z.1) (h₂ : ∀ w, A (0,w) = (0,w)) : |A.det| = 1 := by
  let J : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.fst ℝ (V d) (V d)).prod (-(ContinuousLinearMap.snd ℝ (V d) (V d)))
  have hj (z : Phase d) : J z = (z.1,-z.2) := rfl
  have hd : |J.det| = 1 := involution_abs_det (by intro z; simp [hj])
  have hi : |(J.comp A).det| = 1 := by
    apply involution_abs_det
    intro z
    have he : J (A z) = z - (0,(A z).2 + z.2) := by
      ext1 <;> simp [hj,h₁]
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,
      map_sub,h₂,hj]
    ext1 <;> simp [h₁]
  rwa [det_comp,abs_mul,hd,one_mul] at hi

theorem block_abs_det {A : Phase d →L[ℝ] Phase d} {N : V d} (hn : ⟪N,N⟫ = 1)
    (h₁ : ∀ z, (A z).1 = reflect N z.1)
    (h₂ : ∀ w, A (0,w) = (0,reflect N w)) : |A.det| = 1 := by
  have hh : |(A.comp A).det| = 1 := by
    apply shear_abs_det
    · intro z
      rw [ContinuousLinearMap.comp_apply,h₁,h₁,reflect_involutive hn]
    · intro w
      rw [ContinuousLinearMap.comp_apply,h₂,h₂,reflect_involutive hn]
  rw [det_comp,abs_mul,← sq] at hh
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hh)

theorem switch_abs_det {A : Phase d →L[ℝ] Phase d} {N : V d} (hn : ⟪N,N⟫ = 1)
    (s : ℝ) (h₁ : ∀ z, (shift s (A z)).1 = reflect N (shift s z).1)
    (h₂ : ∀ w, (A (shift (-s) (0,w))).2 = reflect N w) : |A.det| = 1 := by
  have he (z : Phase d) : shift s (shift (-s) z) = z := by simp [shift_eval]
  have hi : (shift (d := d) s).det * (shift (d := d) (-s)).det = 1 := by
    rw [← det_comp,show (shift (d := d) s).comp (shift (-s)) = ContinuousLinearMap.id ℝ _
      from ContinuousLinearMap.ext he]
    exact LinearMap.det_id
  have ht : |((shift s).comp (A.comp (shift (-s)))).det| = 1 := by
    apply block_abs_det hn
    · intro z
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h₁,he]
    · intro w
      apply Prod.ext
      · rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h₁,he]
        simp [reflect]
      · exact h₂ w
  rwa [det_comp,det_comp,mul_left_comm,hi,mul_one] at ht

end Impact
end Weyl
