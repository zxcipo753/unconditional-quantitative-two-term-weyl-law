module

public import TwoTermWeylLawLean.R9Ivrii.LineSectionIrred
public import TwoTermWeylLawLean.R9Ivrii.LineSectionHensel
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! # The Galois action of a generic line section

The residual polynomial controls the stabilizer of a single intersection.
An ordinary tangent specialization then supplies a transposition. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Polynomial Equiv

variable {n : ℕ} {M : Type} [Field M] [Algebra ℂ M]

abbrev sectionBase (c : Vars n → M) := IntermediateField.adjoin ℂ (Set.range c)

def sectionCoords (c : Vars n → M) (i : Vars n) : sectionBase c :=
  ⟨c i, IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩

theorem section_aeval (e : Axes n) (c : Vars n → M) (F : MvPolynomial (Axis n) ℂ)
    (x : M) :
    aeval x (lineSectionPolyC e (sectionCoords c) F) = (lineSectionPolyC e c F).eval x := by
  rw [aeval_def, ← eval_map]
  exact congrArg (eval x) (lineSectionPolyC_map (sectionBase c).val e (sectionCoords c) F)

omit [Algebra ℂ M] in
private theorem move_root {K : Type} [Field K] [Algebra K M] [Normal K M]
    {f : K[X]} (hf : Irreducible f) {x y : M} (hx : aeval x f = 0) (hy : aeval y f = 0) :
    ∃ σ : M ≃ₐ[K] M, σ x = y := by
  have h : IsConjRoot K y x := (minpoly.eq_of_irreducible hf hy).symm.trans
    (minpoly.eq_of_irreducible hf hx)
  exact h.exists_algEquiv

variable {c : Vars n → M} {F : MvPolynomial (Axis n) ℂ}

theorem section_stabilizer_transitive (e : Axes n) (hc : AlgebraicIndependent ℂ c)
    (hF : Irreducible F) (hd : 2 ≤ F.totalDegree) [Normal (sectionBase c) M]
    {a x y : M} (ha : (lineSectionPolyC e c F).eval a = 0)
    (hx : (lineSectionPolyC e c F).eval x = 0) (hy : (lineSectionPolyC e c F).eval y = 0)
    (hxa : x ≠ a) (hya : y ≠ a) :
    ∃ σ : M ≃ₐ[sectionBase c] M, σ a = a ∧ σ x = y := by
  let L := IntermediateField.adjoin ℂ (insert a (Set.range c))
  have hle : sectionBase c ≤ L := IntermediateField.adjoin.mono ℂ _ _ (Set.subset_insert _ _)
  let _ : Algebra (sectionBase c) L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let _ : IsScalarTower (sectionBase c) L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Normal L M := Normal.tower_top_of_normal (sectionBase c) L M
  let b : L := ⟨a, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)⟩
  let v : Vars n → L := fun i => ⟨c i, IntermediateField.subset_adjoin ℂ _
    (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩
  let f := lineSectionPolyC e v F
  let r := f /ₘ (X - C b)
  have hr : Irreducible r ∧ r.natDegree = F.totalDegree - 1 ∧ f = (X - C b) * r :=
    lineSectionPolyC_residual_irreducible e hc hF hd ha
  have root (t : M) (ht : (lineSectionPolyC e c F).eval t = 0) (hne : t ≠ a) :
      aeval t r = 0 := by
    have ht' : aeval t f = 0 := by
      rw [aeval_def, ← eval_map]
      exact (congrArg (eval t) (lineSectionPolyC_map L.val e v F)).trans ht
    rw [hr.2.2, map_mul, map_sub, aeval_X, aeval_C] at ht'
    exact (mul_eq_zero.mp ht').resolve_left (sub_ne_zero.mpr hne)
  obtain ⟨σ, hσ⟩ := move_root hr.1 (root x hx hxa) (root y hy hya)
  exact ⟨σ.restrictScalars (sectionBase c), σ.commutes b, hσ⟩

theorem section_two_transitive (e : Axes n) (hc : AlgebraicIndependent ℂ c)
    (hF : Irreducible F) (hd : 2 ≤ F.totalDegree) [Normal (sectionBase c) M]
    {a b x y : M} (ha : (lineSectionPolyC e c F).eval a = 0)
    (hb : (lineSectionPolyC e c F).eval b = 0)
    (hx : (lineSectionPolyC e c F).eval x = 0) (hy : (lineSectionPolyC e c F).eval y = 0)
    (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ σ : M ≃ₐ[sectionBase c] M, σ a = x ∧ σ b = y := by
  have hf : Irreducible (lineSectionPolyC e (sectionCoords c) F) :=
    (lineSectionPolyC_irreducible e hc hF hd).1
  obtain ⟨σ, hσ⟩ := move_root hf ((section_aeval e c F a).trans ha)
    ((section_aeval e c F x).trans hx)
  have hσb : (lineSectionPolyC e c F).eval (σ b) = 0 := by
    rw [← section_aeval, aeval_algHom_apply, section_aeval, hb, map_zero]
  obtain ⟨τ, hτ, hτb⟩ := section_stabilizer_transitive e hc hF hd hx hσb hy
    (by rw [← hσ]; exact σ.injective.ne hab.symm) hxy.symm
  exact ⟨σ.trans τ, (congrArg τ hσ).trans hτ, hτb⟩

omit [Algebra ℂ M] in
/-- Identify the automorphism group by its faithful action on generating roots. -/
theorem symmetric_of_root_action {K : Type} [Field K] [Algebra K M] {m : ℕ} {x : Fin m → M}
    (hx : Function.Injective x) (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    (hstable : ∀ (σ : M ≃ₐ[K] M) i, σ (x i) ∈ Set.range x)
    (hpair : ∀ i j k l, i ≠ j → k ≠ l → ∃ σ : M ≃ₐ[K] M, σ (x i) = x k ∧ σ (x j) = x l)
    (hswap : ∃ (σ : M ≃ₐ[K] M) (i j : Fin m), i ≠ j ∧ σ (x i) = x j ∧ σ (x j) = x i ∧
      ∀ k, k ≠ i → k ≠ j → σ (x k) = x k) :
    ∃ ρ : (M ≃ₐ[K] M) ≃* Perm (Fin m), ∀ σ i, σ (x i) = x (ρ σ i) := by
  classical
  choose f hf using hstable
  have hinj (σ : M ≃ₐ[K] M) : Function.Injective (f σ) := by
    intro i j hij
    apply hx
    apply σ.injective
    rw [← hf, ← hf, hij]
  let ρ : (M ≃ₐ[K] M) →* Perm (Fin m) :=
    { toFun := fun σ => Equiv.ofBijective (f σ) (Finite.injective_iff_bijective.mp (hinj σ))
      map_one' := by
        apply Equiv.ext; intro i
        exact hx (hf 1 i)
      map_mul' := by
        intro σ τ
        apply Equiv.ext; intro i
        apply hx
        change x (f (σ * τ) i) = x (f σ (f τ i))
        rw [hf, hf, hf]
        rfl }
  have hρ (σ : M ≃ₐ[K] M) (i : Fin m) : σ (x i) = x (ρ σ i) := (hf σ i).symm
  have hfaith : Function.Injective ρ := by
    intro σ τ h
    have he : σ.toAlgHom = τ.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      rintro _ ⟨i, rfl⟩
      exact (hρ σ i).trans (by rw [h]; exact (hρ τ i).symm)
    exact AlgEquiv.ext fun z => DFunLike.congr_fun he z
  have htop : ρ.range = ⊤ := by
    apply perm_eq_top_of_two_transitive_swap
    · intro i j k l hij hkl
      obtain ⟨σ, hσ, hτ⟩ := hpair i j k l hij hkl
      exact ⟨ρ σ, ⟨σ, rfl⟩, hx ((hρ σ i).symm.trans hσ), hx ((hρ σ j).symm.trans hτ)⟩
    · obtain ⟨σ, i, j, hij, hi, hj, hfix⟩ := hswap
      refine ⟨i, j, hij, σ, ?_⟩
      apply Equiv.ext; intro k
      apply hx
      rw [← hρ]
      by_cases hki : k = i
      · subst k; rw [swap_apply_left, hi]
      by_cases hkj : k = j
      · subst k; rw [swap_apply_right, hj]
      rw [swap_apply_of_ne_of_ne hki hkj, hfix k hki hkj]
  exact ⟨MulEquiv.ofBijective ρ ⟨hfaith, MonoidHom.range_eq_top.mp htop⟩, hρ⟩

/-- The generic line-section splitting field has the full symmetric group
whenever an ordinary tangent specialization of its monic normalization is given. -/
theorem section_galois_of_ordinary_tangent (e : Axes n) (hc : AlgebraicIndependent ℂ c)
    (hF : Irreducible F) (hd : 2 ≤ F.totalDegree)
    {E : Type} [Field E] [CharZero E] {x : Fin F.totalDegree → M}
    (hx : Function.Injective x) (hgen : Algebra.adjoin (sectionBase c) (Set.range x) = ⊤)
    (emb : sectionBase c →+* FractionRing (PowerSeries E))
    {p : Polynomial (PowerSeries E)} (hp : p.Monic)
    {t₀ : E} {ts : List E} (hnd : ts.Nodup) (ht₀ : t₀ ∉ ts)
    (hred : p.map PowerSeries.constantCoeff =
      (X - C t₀) ^ 2 * (ts.map (fun t => X - C t)).prod)
    (hord : PowerSeries.coeff 1 (p.eval (PowerSeries.C t₀)) ≠ 0) :
    let f := lineSectionPolyC e (sectionCoords c) F
    f.map (algebraMap (sectionBase c) M) = C (algebraMap (sectionBase c) M f.leadingCoeff) *
      ∏ i, (X - C (x i)) →
    f.map emb = C (emb f.leadingCoeff) *
      p.map (algebraMap (PowerSeries E) (FractionRing (PowerSeries E))) →
    ∃ ρ : (M ≃ₐ[sectionBase c] M) ≃* Perm (Fin F.totalDegree), ∀ σ i, σ (x i) = x (ρ σ i) := by
  intro f hsplit hpull
  have hf : Irreducible f := (lineSectionPolyC_irreducible e hc hF hd).1
  have hlc : algebraMap (sectionBase c) M f.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have roots (y : M) : aeval y f = 0 ↔ y ∈ Set.range x := by
    rw [aeval_def, ← eval_map, hsplit, eval_mul, eval_C, eval_prod]
    simp only [mul_eq_zero, hlc, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  have hs : IsSplittingField (sectionBase c) M f := by
    constructor
    · rw [hsplit]
      exact (Splits.C _).mul (Splits.prod fun i _ => Splits.X_sub_C _)
    · have he : f.rootSet M = Set.range x := by
        ext y
        rw [mem_rootSet_of_ne hf.ne_zero]
        exact roots y
      rwa [he]
  have : Normal (sectionBase c) M := Normal.of_isSplittingField f
  have hr (i) := (roots (x i)).mpr (Set.mem_range_self i)
  have hr' (i) : (lineSectionPolyC e c F).eval (x i) = 0 :=
    (section_aeval e c F (x i)).symm.trans (hr i)
  apply symmetric_of_root_action hx hgen
  · intro σ i
    rw [← roots, aeval_algHom_apply, hr, map_zero]
  · intro i j k l hij hkl
    exact section_two_transitive e hc hF hd (hr' i) (hr' j) (hr' k) (hr' l) (hx.ne hij) (hx.ne hkl)
  · exact galois_has_transposition_of_ordinary_tangent hd hf.ne_zero hx hsplit hgen emb hp
      hnd ht₀ hred hord hpull

end Ivrii.Formal
