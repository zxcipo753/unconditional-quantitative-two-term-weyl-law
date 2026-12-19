module
public import TwoTermWeylLawLean.R9Ivrii.TangentSlice

/-! # Generic projections from points on the tangent line -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.TangentSlice
open Polynomial
variable {n : ℕ} {L : Type} [Field L] [Algebra ℂ L]
  {c : Vars n → L} {y : L} {i : Fin n} (w : TangentSlice c y i)

theorem fixed (j : Vars n) (hj : j ≠ .inr i) : w.G (c j) = 0 := by
  cases j with
  | inl k => exact w.slopes k
  | inr k => exact w.offsets k (by simpa using hj)

theorem generic_slope (hc : AlgebraicIndependent ℂ c) :
    AlgebraicIndependent ℂ (line c i w.T (c (.inl i))) := by
  have h := replace_free hc w.G w.constants w.fixed w.speed
  have he : Function.update c (.inr i) w.T ∘ Equiv.swap (.inl i) (.inr i) =
      line c i w.T (c (.inl i)) := by
    funext j
    rcases j with j|j <;> by_cases hj : j = i
    · subst j; simp
    · simp [Equiv.swap_apply_def,line,hj]
    · subst j; simp
    · simp [Equiv.swap_apply_def,line,hj]
  exact (algebraicIndependent_equiv' _ he).mpr h

theorem free_intercept (hc : AlgebraicIndependent ℂ c) {r : L} (hr : w.G r = 0)
    (hr' : ∀ d : Subfield L, r ∈ d)
    {b : L} (hb : w.G b ≠ 0) :
    AlgebraicIndependent ℂ (line c i (c (.inl i) + r) b) := by
  let a := c (.inl i) + r
  let d := Function.update c (.inl i) a
  have hd : AlgebraicIndependent ℂ d := by
    apply exchange_of_mem hc rfl
    intro j
    have h : d j ∈ sectionBase d := IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
    by_cases hj : j = .inl i
    · subst j
      rw [show d (.inl i) = a from Function.update_self _ _ _] at h
      exact (add_sub_cancel_right (c (.inl i)) r) ▸
        (sectionBase d).sub_mem h (hr' (sectionBase d).toSubfield)
    · rwa [show d j = c j from Function.update_of_ne hj _ _] at h
  have he : line c i a b = Function.update d (.inr i) b := by
    funext j
    rcases j with j|j <;> by_cases hj : j = i <;> simp [line,d,hj]
  change AlgebraicIndependent ℂ (line c i a b)
  rw [he]
  apply replace_free hd w.G w.constants _ hb
  intro k hk
  by_cases he : k = .inl i
  · subst k
    rw [show d (.inl i) = a from Function.update_self _ _ _]
    exact (map_add w.G _ r).trans (by rw [w.slopes,hr,zero_add])
  · rw [show d k = c k from Function.update_of_ne he _ _]
    exact w.fixed k hk

/-- If z is a second height on the tangent line, then a generic line
passes through it. One of the original slope and that slope plus one works. -/
theorem generic_at (hc : AlgebraicIndependent ℂ c) {z : L} (hz : z ≠ y) :
    ∃ a b, AlgebraicIndependent ℂ (line c i a b) ∧ b + a*z = w.U + w.T*z := by
  let b (a : L) := w.U + w.T*z - a*z
  have good (a : L) : b a + a*z = w.U + w.T*z := sub_add_cancel _ _
  let a := c (.inl i)
  by_cases hv : w.G (b a) = 0
  · refine ⟨a+1,b (a+1), w.free_intercept hc (Derivation.map_one_eq_zero _)
      (fun K => K.one_mem) ?_,good _⟩
    intro h
    have he : b a - b (a + 1) = z := by unfold b; ring
    have hz' : w.G z = 0 := by rw [← he,map_sub,hv,h,sub_zero]
    unfold b a at hv
    rw [map_sub,map_add,w.offset_rate,Derivation.leibniz,Derivation.leibniz,hz',
      w.slopes,smul_zero,smul_zero,smul_zero,zero_add,zero_add,sub_zero,smul_eq_mul,
      ← add_mul,neg_add_eq_sub] at hv
    exact mul_ne_zero (sub_ne_zero.mpr hz) w.speed hv
  · refine ⟨a,b a,?_,good _⟩
    simpa only [add_zero] using w.free_intercept hc (map_zero _)
      (fun K => K.zero_mem) hv

theorem simple_eval (e : Axes n) (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℂ} (hir : Irreducible F) (hd : 2 ≤ F.totalDegree)
    {z : L} (hz : (lineSectionPolyC e c F).eval z = 0) :
    (derivative (lineSectionPolyC e c F)).eval z ≠ 0 := by
  have hh : Irreducible (lineSectionPolyC e (sectionCoords c) F) :=
    (lineSectionPolyC_irreducible e hc hir hd).1
  have h := hh.separable.aeval_derivative_ne_zero ((section_aeval e c F z).trans hz)
  rw [aeval_def,← eval_map,← derivative_map] at h
  have he : (lineSectionPolyC e (sectionCoords c) F).map (algebraMap (sectionBase c) L) =
      lineSectionPolyC e c F := lineSectionPolyC_map (sectionBase c).val e (sectionCoords c) F
  rwa [he] at h

end Ivrii.Formal.TangentSlice
