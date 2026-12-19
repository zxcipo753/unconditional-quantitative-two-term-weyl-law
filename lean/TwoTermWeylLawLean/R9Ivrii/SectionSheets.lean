module
public import TwoTermWeylLawLean.R9Ivrii.SheetAction

/-! # Numbering a generic section with a specified first sheet -/

public section
noncomputable section
namespace Ivrii.Formal
open Polynomial Equiv

variable {M : Type} [Field M] {K : Subfield M} {N : IntermediateField K M}
    {m n : ℕ}

theorem roots_numbered {f : K[X]} [IsSplittingField K N f] (hf : f.Separable)
    (hm : f.natDegree = m) (i : Fin m) {y : M} (hy : aeval y f = 0) :
    ∃ x : Fin m → N, Function.Injective x ∧ (x i).val = y ∧
      (∀ z : N, aeval z f = 0 ↔ z ∈ Set.range x) ∧
      Algebra.adjoin K (Set.range x) = ⊤ := by
  classical
  have ha : y ∈ N := by
    rw [(IntermediateField.isSplittingField_iff.mp (inferInstance : IsSplittingField K N f)).2]
    exact IntermediateField.subset_adjoin _ _ ((mem_rootSet_of_ne hf.ne_zero).mpr hy)
  let a : N := ⟨y,ha⟩
  have hr : a ∈ f.rootSet N := by
    rw [mem_rootSet_of_ne hf.ne_zero]
    apply (show Function.Injective (N.val : N →ₐ[K] M) from N.val.injective)
    rw [← aeval_algHom_apply,map_zero]
    exact hy
  let e := Fintype.equivFinOfCardEq
    ((card_rootSet_eq_natDegree hf (IsSplittingField.splits N f)).trans hm)
  let t := (swap i (e ⟨a,hr⟩)).trans e.symm
  let x : Fin m → N := fun j => (t j).val
  have he : Set.range x = f.rootSet N := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact (t j).property
    · intro hz
      obtain ⟨j,hj⟩ := t.surjective ⟨z,hz⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  refine ⟨x,Subtype.val_injective.comp t.injective,?_,?_,?_⟩
  · simp only [x,t,Equiv.trans_apply,swap_apply_left,Equiv.symm_apply_apply]; rfl
  · rw [he]
    exact fun z => (mem_rootSet_of_ne hf.ne_zero).symm
  · rw [he]
    exact IsSplittingField.adjoin_rootSet _ _

variable [Algebra ℂ M] {c : Vars n → M} {F : MvPolynomial (Axis n) ℂ}

theorem section_pair_in_field (e : Axes n) (hc : AlgebraicIndependent ℂ c)
    (hF : Irreducible F) (hd : 2 ≤ F.totalDegree)
    (N : IntermediateField (sectionBase c) M) [Normal (sectionBase c) N]
    (a b x y : N)
    (ha : aeval a (lineSectionPolyC e (sectionCoords c) F) = 0)
    (hb : aeval b (lineSectionPolyC e (sectionCoords c) F) = 0)
    (hx : aeval x (lineSectionPolyC e (sectionCoords c) F) = 0)
    (hy : aeval y (lineSectionPolyC e (sectionCoords c) F) = 0)
    (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ σ : N ≃ₐ[sectionBase c] N, σ a = x ∧ σ b = y := by
  let K := sectionBase c
  let v : Vars n → N := algebraMap K N ∘ sectionCoords c
  have hv : AlgebraicIndependent ℂ v :=
    .of_comp (N.val.restrictScalars ℂ) hc
  have hin (u : K) : algebraMap K N u ∈ sectionBase v := by
    obtain ⟨u,hu⟩ := u
    change u ∈ IntermediateField.adjoin ℂ (Set.range c) at hu
    induction hu using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := v) i)
    | algebraMap z => exact (sectionBase v).algebraMap_mem z
    | add z w _ _ hz hw => exact (sectionBase v).add_mem hz hw
    | inv z _ hz => exact (sectionBase v).inv_mem hz
    | mul z w _ _ hz hw => exact (sectionBase v).mul_mem hz hw
  let hKN := (algebraMap K N).codRestrict (sectionBase v) hin
  let _ : Algebra K (sectionBase v) := hKN.toAlgebra
  let _ : IsScalarTower K (sectionBase v) N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Normal (sectionBase v) N := Normal.tower_top_of_normal K _ _
  have root (z : N) (hz : aeval z (lineSectionPolyC e (sectionCoords c) F) = 0) :
      (lineSectionPolyC e v F).eval z = 0 := by
    rw [aeval_def, ← eval_map] at hz
    rw [show lineSectionPolyC e v F =
        (lineSectionPolyC e (sectionCoords c) F).map (algebraMap K N) from
      (lineSectionPolyC_map (IsScalarTower.toAlgHom ℂ K N) e (sectionCoords c) F).symm]
    exact hz
  obtain ⟨σ,hs,ht⟩ := section_two_transitive e hv hF hd (root _ ha) (root _ hb)
    (root _ hx) (root _ hy) hab hxy
  exact ⟨σ.restrictScalars K,hs,ht⟩

end Ivrii.Formal
