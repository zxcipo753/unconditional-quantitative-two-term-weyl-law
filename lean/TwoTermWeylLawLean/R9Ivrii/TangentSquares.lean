module
public import TwoTermWeylLawLean.R9Ivrii.InertiaSquare

/-! # Testing quadratic elements on a transverse pencil -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.TangentSlice
open Polynomial Equiv NullArc

variable {n : ℕ} {M : Type} [Field M] [Algebra ℂ M] {c : Vars n → M}
    {y : M} {i : Fin n} (w : TangentSlice c y i)

abbrev LocalField (M : Type) [Field M] := FractionRing (PowerSeries M)

def Specializes (j : sectionBase c →ₐ[ℂ] LocalField M) : Prop :=
  ∀ k, j (sectionCoords c k) = algebraMap (PowerSeries M) (LocalField M) (perturb w.params i k)

theorem specializes (hc : AlgebraicIndependent ℂ c) :
    ∃ j : sectionBase c →ₐ[ℂ] LocalField M, w.Specializes j := by
  let r := algebraMap (PowerSeries M) (LocalField M)
  have hi : AlgebraicIndependent ℂ (r ∘ perturb w.params i) :=
    (w.perturb_free hc).map' (f := IsScalarTower.toAlgHom ℂ (PowerSeries M) (LocalField M))
      (IsFractionRing.injective _ _)
  exact rational_rename hc hi

variable {j : sectionBase c →ₐ[ℂ] LocalField M} {w} (h : w.Specializes j)

theorem Specializes.section_map (h : w.Specializes j) (e : Axes n) (F : MvPolynomial (Axis n) ℂ) :
    (lineSectionPolyC e (sectionCoords c) F).map j.toRingHom =
      (lineSectionPolyC e (perturb w.params i) F).map (algebraMap (PowerSeries M) (LocalField M)) := by
  rw [lineSectionPolyC_map j,show j ∘ sectionCoords c = _ from funext h]
  exact (lineSectionPolyC_map (IsScalarTower.toAlgHom ℂ (PowerSeries M) (LocalField M))
    e (perturb w.params i) F).symm

variable [CharZero M] [IsAlgClosed M] [Algebra ℝ M] [IsScalarTower ℝ ℂ M]

theorem Specializes.descend (h : w.Specializes j) (e : Axes n) (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℝ} (hir : Irreducible (complexifyPoly (Axis n) F))
    (hd : 2 ≤ F.totalDegree) (hy : (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0)
    {z : M} (hz : z ∈ (sectionClosure e c (complexifyPoly (Axis n) F)).toSubfield)
    (h2 : z^2 ∈ sectionBase c) {s : LocalField M} (hs : s^2 = j ⟨z^2,h2⟩) :
    z ∈ sectionBase c := by
  let K := sectionBase c
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let G := complexifyPoly (Axis n) F
  let f := lineSectionPolyC e (sectionCoords c) G
  have hf : Irreducible f ∧ f.natDegree = G.totalDegree :=
    lineSectionPolyC_irreducible e hc hir (by rw [complex_degree]; exact hd)
  let N := IntermediateField.adjoin K (f.rootSet M)
  let _ : IsSplittingField K N f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let _ : FiniteDimensional K N := IsSplittingField.finiteDimensional N f
  let _ : IsGalois K N := IsGalois.of_separable_splitting_field hf.1.separable
  let _ : IsSplittingField K.toSubfield (show IntermediateField K.toSubfield M from N) f :=
    (inferInstance : IsSplittingField K N f)
  obtain ⟨x,hx,_,hr,hg⟩ := roots_numbered (K := K.toSubfield) (N := N) (f := f) hf.1.separable
    (hf.2.trans (complex_degree F)) ⟨0,by omega⟩ ((section_aeval e c G y).trans hy)
  obtain ⟨ρ,hρ⟩ := w.symmetric e hc hir hd hy N x hx hr hg
  obtain ⟨p,ts,hp,hn,ht,hrd,hord,he⟩ := w.monic_family e hc hir hd hy
  let r := algebraMap (PowerSeries M) (LocalField M)
  let q := lineSectionPolyC e (perturb w.params i) G
  have hm : f.map j.toRingHom = q.map r := h.section_map e G
  have hl := congrArg Polynomial.leadingCoeff hm
  rw [leadingCoeff_map,leadingCoeff_map_of_injective
    (show Function.Injective r from IsFractionRing.injective _ _)] at hl
  have hmap : f.map j.toRingHom = C (j.toRingHom f.leadingCoeff) * p.map r := by
    rw [hm,hl,show q = C q.leadingCoeff * p from he,Polynomial.map_mul,map_C]
    rw [leadingCoeff_mul,hp.leadingCoeff,mul_one,leadingCoeff_C]
  let b : N := ⟨z,hz⟩
  let a : K := ⟨z^2,h2⟩
  have hb : b^2 = algebraMap K N a := rfl
  obtain ⟨σ,u,v,hσ,hne,hact⟩ := lifted_swap (K := K) (N := N) hd hf.1.ne_zero hx
    (numbered_factorization hf.1.separable hx hr) hg j.toRingHom hp hn ht hrd hord hmap hb hs
  have hswap : ρ σ = swap u v := Equiv.ext fun k => hx ((hρ σ k).symm.trans (hact k))
  have hb' : b ∈ (⊥ : IntermediateField K N) := by
    rw [← IsGalois.fixedField_top,IntermediateField.mem_fixedField_iff]
    exact fun τ _ => fixed_of_swap hb ρ hσ hne hswap τ
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp hb'
  exact (show (v : M) = z from congrArg Subtype.val hv) ▸ v.2

omit [Algebra ℝ M] [IsScalarTower ℝ ℂ M] in
theorem Specializes.direction (h : w.Specializes j) (hc : AlgebraicIndependent ℂ c)
    (hn : 1 ≤ n) :
    ∃ s : LocalField M, s^2 = j (1 + ∑ k : Fin n, sectionCoords c (.inl k)^2) := by
  let p := 1 + ∑ k : Fin n, (perturb w.params i (.inl k))^2
  let d := line c i w.T (c (.inl i))
  have hp : PowerSeries.constantCoeff p ≠ 0 := by
    have he : PowerSeries.constantCoeff p = 1 + ∑ k : Fin n, (d (.inl k))^2 := by
      rw [show p = _ from rfl,map_add,map_one,map_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [map_pow]; simp [perturb,d,params,line]
    rw [he]
    exact fun he' => line_nonsquare hn (w.generic_slope hc) (z := 0) (IntermediateField.zero_mem _)
      ((zero_pow (by decide : 2 ≠ 0)).trans he'.symm)
  obtain ⟨t,ht⟩ := unit_series_square hp
  refine ⟨algebraMap (PowerSeries M) (LocalField M) t,?_⟩
  rw [← map_pow,ht]
  unfold p
  simp only [map_add,map_one,map_sum,map_pow,h _]

end Ivrii.Formal.TangentSlice
