module
public import TwoTermWeylLawLean.R9Ivrii.TangentPerturbation

/-! # Monic normalization at the ordinary tangent -/

public section
noncomputable section
namespace Ivrii.Formal.TangentSlice
open Polynomial NullArc

variable {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [IsScalarTower ℝ ℂ L]
  {c : Vars n → L} {i : Fin n} {y : L} (w : TangentSlice c y i) (e : Axes n)

theorem real_section (d : Vars n → L) (F : MvPolynomial (Axis n) ℝ) :
    lineSectionPolyC e d (complexifyPoly (Axis n) F) =
      restrict (foot e (d ∘ Sum.inr)) (vector e (d ∘ Sum.inl)) F := by
  rw [lineSectionPolyC_complexify,lineSectionPoly,restrict]
  congr 2
  funext j
  obtain ⟨_|k,rfl⟩ := e.surjective j <;> simp [foot,vector]

theorem complex_degree (F : MvPolynomial (Axis n) ℝ) :
    (complexifyPoly (Axis n) F).totalDegree = F.totalDegree := by
  unfold complexifyPoly MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective F Complex.ofRealHom.injective]

theorem maximal_degree (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℝ} (hf : complexifyPoly (Axis n) F ≠ 0)
    (hd : 2 ≤ F.totalDegree) :
    (lineSectionPolyC e w.params (complexifyPoly (Axis n) F)).natDegree = F.totalDegree := by
  let d := line c i w.T (c (.inl i))
  have he := lineSectionPolyC_natDegree_eq e (w.generic_slope hc) hf
  rw [complex_degree,real_section] at he
  let p := restrict (foot e (d ∘ Sum.inr)) (vector e (d ∘ Sum.inl)) F
  have hp : p.natDegree = F.totalDegree := he
  have hn : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hp; omega
  have hx : p.coeff F.totalDegree ≠ 0 := by
    rw [← hp,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
  rw [real_section]
  obtain ⟨hle,he'⟩ := restrict_top (foot e (w.params ∘ Sum.inr)) (vector e (w.params ∘ Sum.inl)) F
  apply natDegree_eq_of_le_of_coeff_ne_zero hle
  rw [he']
  exact ((restrict_top (foot e (d ∘ Sum.inr)) (vector e (d ∘ Sum.inl)) F).2.symm.trans_ne hx)

theorem lead_unit (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℝ} (hf : complexifyPoly (Axis n) F ≠ 0)
    (hd : 2 ≤ F.totalDegree) :
    IsUnit (lineSectionPolyC e (perturb w.params i) (complexifyPoly (Axis n) F)).leadingCoeff := by
  let f := complexifyPoly (Axis n) F
  let p := lineSectionPolyC e (perturb w.params i) f
  have he : p.natDegree = F.totalDegree :=
    (lineSectionPolyC_natDegree_eq e (w.perturb_free hc) hf).trans (complex_degree F)
  have he' : (p.map PowerSeries.constantCoeff).natDegree = F.totalDegree :=
    (congrArg Polynomial.natDegree (reduction e w.params i f)).trans (w.maximal_degree e hc hf hd)
  have hn : p.map PowerSeries.constantCoeff ≠ 0 := by
    intro hz; rw [hz,natDegree_zero] at he'; omega
  change IsUnit p.leadingCoeff
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_natDegree,← coeff_map,
    he,← he',coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hn

theorem monic_family [IsAlgClosed L] (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℝ} (hir : Irreducible (complexifyPoly (Axis n) F))
    (hd : 2 ≤ F.totalDegree) (hy : (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0) :
    let f := lineSectionPolyC e (perturb w.params i) (complexifyPoly (Axis n) F)
    ∃ (p : Polynomial (PowerSeries L)) (ts : List L), p.Monic ∧ ts.Nodup ∧ y ∉ ts ∧
      p.map PowerSeries.constantCoeff = (X - C y)^2 * (ts.map (fun t => X - C t)).prod ∧
      PowerSeries.coeff 1 (p.eval (PowerSeries.C y)) ≠ 0 ∧ f = C f.leadingCoeff * p := by
  intro f
  let g := complexifyPoly (Axis n) F
  have hd' : 2 ≤ g.totalDegree := by rw [complex_degree]; exact hd
  obtain ⟨h0,h1,h2,h3⟩ := w.ordinary e hc hir hd' hy
  obtain ⟨b,hb⟩ := (w.lead_unit e hc hir.ne_zero hd).exists_right_inv
  have hb' : IsUnit b := isUnit_of_mul_isUnit_right (hb ▸ isUnit_one)
  have hb0 := (hb'.map PowerSeries.constantCoeff).ne_zero
  have hm : (C b * f).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one ((mul_comm _ _).trans hb)
  have he : (C b * f).map PowerSeries.constantCoeff =
      C (PowerSeries.constantCoeff b) * lineSectionPolyC e w.params g := by
    rw [Polynomial.map_mul,map_C,reduction]
  obtain ⟨ts,hn,hy',ht⟩ := factor_scaled hb0 (he ▸ hm.map PowerSeries.constantCoeff)
    h0 h1 h2 (fun _ hz => w.other_simple e hc hir hd' hz)
  refine ⟨_,ts,hm,hn,hy',he.trans ht,?_,?_⟩
  · rw [eval_mul,eval_C,PowerSeries.coeff_one_mul,reduction_at,h0,mul_zero,zero_add,perturb_first]
    exact mul_ne_zero h3 hb0
  · rw [← mul_assoc,← C_mul,hb,map_one,one_mul]

end Ivrii.Formal.TangentSlice
