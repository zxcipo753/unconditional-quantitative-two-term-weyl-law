module

public import TwoTermWeylLawLean.R9Ivrii.ContactPair

/-! # Relative degree of a second marked intersection -/

public section
noncomputable section
namespace Ivrii.Formal
open Polynomial NullArc

variable {L M : Type} [Field L] [Field M] {K : Subfield M} {n : ℕ}

theorem degree_le_of_map (φ : L →+* M) {E : Subfield L} (hle : ∀ a ∈ E, φ a ∈ K)
    {x : L} (hx : IsAlgebraic E x) :
    (minpoly K (φ x)).natDegree ≤ (minpoly E x).natDegree := by
  let j := (φ.comp E.subtype).codRestrict K (fun a => hle a a.2)
  have he : aeval (φ x) ((minpoly E x).map j) = 0 := by
    rw [aeval_def, ← eval_map, Polynomial.map_map]
    change ((minpoly E x).map (φ.comp (algebraMap E L))).eval (φ x) = 0
    rw [← Polynomial.map_map,eval_map_apply,eval_map,← aeval_def,minpoly.aeval,map_zero]
  have h := natDegree_le_natDegree (minpoly.min K (φ x) ((minpoly.monic hx.isIntegral).map j) he)
  rwa [natDegree_map] at h

theorem degree_le_of_mem {x y : M} (hy : IsAlgebraic K y) (hx : x ∈ insertRoot K y) :
    (minpoly K x).natDegree ≤ (minpoly K y).natDegree := by
  let H := IntermediateField.adjoin K ({y} : Set M)
  let _ : FiniteDimensional K H := IntermediateField.adjoin.finiteDimensional hy.isIntegral
  let z : H := ⟨x,hx⟩
  have he := minpoly.natDegree_le (A := K) z
  rw [← IntermediateField.adjoin.finrank hy.isIntegral]
  rwa [← show minpoly K x = minpoly K z from minpoly.algHom_eq H.val H.val.injective z] at he

theorem sectionBase_insert [Algebra ℂ M] (c : Vars n → M) (y : M) :
    insertRoot (sectionBase c).toSubfield y =
      (IntermediateField.adjoin ℂ (insert y (Set.range c))).toSubfield := by
  apply le_antisymm
  · exact insertRoot_le (show sectionBase c ≤ IntermediateField.adjoin ℂ (insert y (Set.range c))
      from IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _))
      (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
  intro z hz
  change z ∈ IntermediateField.adjoin ℂ (insert y (Set.range c)) at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl|hz
    · exact root_mem _ _
    · exact le_insertRoot _ _ (IntermediateField.subset_adjoin ℂ _ hz)
  | algebraMap z => exact le_insertRoot _ _ ((sectionBase c).algebraMap_mem z)
  | add z w _ _ hz hw => exact Subfield.add_mem _ hz hw
  | inv z _ hz => exact Subfield.inv_mem _ hz
  | mul z w _ _ hz hw => exact Subfield.mul_mem _ hz hw

open scoped Classical in
theorem section_degree_pair [Algebra ℂ M] (e : Axes n) {c : Vars n → M}
    (hc : AlgebraicIndependent ℂ c) {F G : MvPolynomial (Axis n) ℂ}
    (hF : Irreducible F) (hf : 2 ≤ F.totalDegree)
    (hG : Irreducible G) (hg : 2 ≤ G.totalDegree)
    {y z : M} (hy : (lineSectionPolyC e c F).eval y = 0)
    (hz : (lineSectionPolyC e c G).eval z = 0) (hne : y ≠ z) :
    let H := insertRoot (sectionBase c).toSubfield y
    (minpoly H z).natDegree = if F ∣ G then G.totalDegree - 1 else G.totalDegree := by
  classical
  rw [sectionBase_insert]
  let H := IntermediateField.adjoin ℂ (insert y (Set.range c))
  let v : Vars n → H := fun i =>
    ⟨c i,IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩
  let a : H := ⟨y,IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩
  have hv : AlgebraicIndependent ℂ v := .of_comp H.val hc
  have hr : aeval z (lineSectionPolyC e v G) = 0 := by
    rw [aeval_def, ← eval_map]
    exact (congrArg (eval z) (lineSectionPolyC_map H.val e v G)).trans hz
  have deg (p : H[X]) (hi : Irreducible p) (hr' : aeval z p = 0) :
      (minpoly H z).natDegree = p.natDegree := by
    rw [← minpoly.eq_of_irreducible hi hr',natDegree_mul hi.ne_zero
      (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))),natDegree_C,Nat.add_zero]
  change (minpoly H z).natDegree = _
  split
  next hd =>
    have hy' : (lineSectionPolyC e c G).eval y = 0 := by
      obtain ⟨Q,hQ⟩ := hd
      rw [hQ,lineSectionPolyC,map_mul,eval_mul]
      exact mul_eq_zero_of_left hy _
    let p := (lineSectionPolyC e v G) /ₘ (X - C a)
    have h : Irreducible p ∧ p.natDegree = G.totalDegree - 1 ∧
        lineSectionPolyC e v G = (X - C a) * p :=
      lineSectionPolyC_residual_irreducible e hc hG hg hy'
    rw [h.2.2,map_mul,map_sub,aeval_X,aeval_C] at hr
    exact (deg _ h.1 ((mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hne.symm))).trans h.2.1
  next hd =>
    have h : Irreducible (lineSectionPolyC e v G) :=
      (lineSectionPolyC_marked_irreducible e hc hF hf hy).2 G hG hg hd
    exact (deg _ h hr).trans (lineSectionPolyC_natDegree_eq e hv hG.ne_zero)

end Ivrii.Formal
