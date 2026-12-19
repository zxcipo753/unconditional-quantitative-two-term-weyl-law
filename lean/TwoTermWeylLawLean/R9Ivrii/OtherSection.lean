module
public import TwoTermWeylLawLean.R9Ivrii.TangentSquares

/-! # Every different mirror splits on the ordinary tangent pencil -/

public section
noncomputable section
namespace Ivrii.Formal.TangentSlice
open Polynomial NullArc

variable {n : ℕ} {M : Type} [Field M] {y : M}

theorem lift_all [IsAlgClosed M] {p : Polynomial (PowerSeries M)} (hp : p.Monic)
    (hs : ∀ z, (p.map PowerSeries.constantCoeff).eval z = 0 →
      (derivative (p.map PowerSeries.constantCoeff)).eval z ≠ 0) :
    (p.map (algebraMap (PowerSeries M) (LocalField M))).Splits := by
  classical
  let g := p.map PowerSeries.constantCoeff
  have hm : g.Monic := hp.map _
  have hn : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra! h
    obtain ⟨hz,hz'⟩ := (one_lt_rootMultiplicity_iff_isRoot hm.ne_zero).mp h
    exact hs z hz hz'
  let ts := g.roots.toList
  have ht : ts.Nodup := Multiset.coe_nodup.mp (by rwa [Multiset.coe_toList])
  have he : g = (ts.map (fun t => X - C t)).prod := by
    conv => lhs; rw [(IsAlgClosed.splits g).eq_prod_roots_of_monic hm]
    rw [← Multiset.coe_toList g.roots,Multiset.map_coe,Multiset.prod_coe]
  obtain ⟨rs,q,hq,hr,hfac⟩ := powerSeries_hensel_lift_roots ts ht p hp (by
    intro t ht'
    have hh : g.eval t = 0 := (mem_roots hm.ne_zero).mp (Multiset.mem_toList.mp ht')
    exact ⟨hh,hs t hh⟩)
  have hred : q.map PowerSeries.constantCoeff = 1 := by
    have ha := congrArg (Polynomial.map PowerSeries.constantCoeff) hfac
    rw [Polynomial.map_mul, Polynomial.map_list_prod] at ha
    have hb : ((rs.map (fun r => X - C r)).map (Polynomial.map PowerSeries.constantCoeff)) =
        ts.map (fun t => X - C t) := by
      rw [← hr,List.map_map,List.map_map]
      congr 1; funext r; simp
    rw [hb,← he] at ha
    exact mul_right_cancel₀ hm.ne_zero (ha.symm.trans (one_mul g).symm)
  have hq1 := hq.natDegree_eq_zero.mp ((hq.natDegree_map PowerSeries.constantCoeff).symm.trans
    ((congrArg Polynomial.natDegree hred).trans natDegree_one))
  rw [hfac,hq1,one_mul]
  clear hfac hr
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.prod_cons,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C]
    exact (Splits.X_sub_C _).mul ih

variable [Algebra ℂ M] {c : Vars n → M} {i : Fin n} {w : TangentSlice c y i}
    {j : sectionBase c →ₐ[ℂ] LocalField M} (e : Axes n)

theorem different_root (hc : AlgebraicIndependent ℂ c)
    {F G : MvPolynomial (Axis n) ℂ} (hf : Irreducible F) (hdf : 2 ≤ F.totalDegree)
    (hg : Irreducible G) (hdg : 2 ≤ G.totalDegree) (hne : ¬ F ∣ G)
    (hy : (lineSectionPolyC e c F).eval y = 0) :
    (lineSectionPolyC e c G).eval y ≠ 0 := by
  let H := IntermediateField.adjoin ℂ (insert y (Set.range c))
  let v : Vars n → H := fun k =>
    ⟨c k,IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_range_self k))⟩
  let a : H := ⟨y,IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩
  have hv : AlgebraicIndependent ℂ v := .of_comp H.val hc
  have hr : Irreducible (lineSectionPolyC e v G) :=
    (lineSectionPolyC_marked_irreducible e hc hf hdf hy).2 G hg hdg hne
  intro he
  have hz : aeval y (lineSectionPolyC e v G) = 0 := by
    rw [aeval_def,← eval_map]
    exact (congrArg (eval y) (lineSectionPolyC_map H.val e v G)).trans he
  have hmin : minpoly H y = X - C a := minpoly.eq_X_sub_C_of_algebraMap_inj a (algebraMap H M).injective
  have h := congrArg Polynomial.natDegree (minpoly.eq_of_irreducible hr hz)
  rw [natDegree_mul hr.ne_zero (C_ne_zero.mpr (inv_ne_zero
    (leadingCoeff_ne_zero.mpr hr.ne_zero))),natDegree_C,lineSectionPolyC_natDegree_eq e hv hg.ne_zero,
    hmin,natDegree_X_sub_C] at h
  omega

variable [IsAlgClosed M] [Algebra ℝ M] [IsScalarTower ℝ ℂ M]

theorem Specializes.other_splits (h : w.Specializes j)
    (hc : AlgebraicIndependent ℂ c) {G : MvPolynomial (Axis n) ℝ}
    (hg : Irreducible (complexifyPoly (Axis n) G)) (hd : 2 ≤ G.totalDegree)
    (hy : (lineSectionPolyC e c (complexifyPoly (Axis n) G)).eval y ≠ 0) :
    ((lineSectionPolyC e (sectionCoords c) (complexifyPoly (Axis n) G)).map j.toRingHom).Splits := by
  let A := complexifyPoly (Axis n) G
  let f := lineSectionPolyC e w.params A
  let p := lineSectionPolyC e (perturb w.params i) A
  have hd' : 2 ≤ A.totalDegree := by rw [complex_degree]; exact hd
  have hs : ∀ z, f.eval z = 0 → (derivative f).eval z ≠ 0 := by
    intro z hz
    apply w.other_simple e hc hg hd' _ hz
    rintro rfl
    have h' : c (.inr i) + c (.inl i)*z = w.U + w.T*z := by rw [U]; ring
    have he : line c i (c (.inl i)) (c (.inr i)) = c := by
      funext k
      rcases k with k|k <;> by_cases hk : k = i <;> simp [line,hk]
    exact hy ((congrArg (fun d => (lineSectionPolyC e d A).eval z) he.symm).trans
      ((slope_change (c := c) (i := i) e h' A).1.trans hz))
  obtain ⟨b,hb⟩ := (w.lead_unit e hc hg.ne_zero hd).exists_right_inv
  have hb0 := ((isUnit_of_mul_isUnit_right (hb ▸ isUnit_one) : IsUnit b).map
    PowerSeries.constantCoeff).ne_zero
  have hm : (C b * p).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one ((mul_comm _ _).trans hb)
  have hh : ∀ z, ((C b * p).map PowerSeries.constantCoeff).eval z = 0 →
      (derivative ((C b * p).map PowerSeries.constantCoeff)).eval z ≠ 0 := by
    intro z
    rw [Polynomial.map_mul,map_C,reduction]
    simpa [derivative_mul,hb0] using hs z
  have he : p = C p.leadingCoeff * (C b * p) := by
    rw [← mul_assoc,← C_mul,hb,map_one,one_mul]
  rw [h.section_map]
  change (p.map _).Splits
  rw [he,Polynomial.map_mul,map_C]
  exact (Splits.C _).mul (lift_all hm hh)

end Ivrii.Formal.TangentSlice
