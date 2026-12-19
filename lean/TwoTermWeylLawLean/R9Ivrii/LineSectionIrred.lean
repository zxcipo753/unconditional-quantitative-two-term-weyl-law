module
public import TwoTermWeylLawLean.R9Ivrii.MirrorLabel
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! ## Generic line-section irreducibility and double transitivity (§5.1, §9.1)

Proves:
1. `perm_eq_top_of_two_transitive_swap`: Jordan's lemma (a 2-transitive subgroup of `S_m`
   containing a transposition equals `⊤`);
2. `abs_irred_base_change`: an irreducible polynomial over `ℂ` stays irreducible over any
   field extension `E / ℂ` (via Zariski's Lemma `finite_of_finite_type_of_isJacobsonRing`);
3. `lineSectionPolyC_natDegree_eq`: generic line section of `F` has degree `F.totalDegree`;
4. `lineSectionPolyC_irreducible`: generic line section of irreducible `F` (`deg ≥ 2`) is
   irreducible over the complex line field `K = ℂ(a, b)` (via invertible affine shear + Gauss);
5. `lineSectionPolyC_residual_irreducible`: after adjoining one root `t₀`, the residual
   quotient `f_K(t) / (t - t₀)` is irreducible of degree `e - 1` over `K(t₀)` (double transitivity,
   via the chord isomorphism `E(s)[a] ≃ₐ E(s)[y]`). -/

@[expose] public section
noncomputable section

open Equiv Polynomial

namespace Ivrii.Formal

section CoordinateRules
variable {σ R : Type*} [DecidableEq σ] [CommRing R]

private theorem section_mono (a d : σ →₀ ℕ) (r : R) :
    (MvPolynomial.monomial a r).coeff d = if a = d then r else 0 := by
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> first | rfl | solve_by_elim [Eq.symm]

private theorem section_X (d : σ →₀ ℕ) (j : σ) :
    (MvPolynomial.X j : MvPolynomial σ R).coeff d =
      if Finsupp.single j 1 = d then 1 else 0 := section_mono _ _ _

private theorem section_C (d : σ →₀ ℕ) (r : R) :
    (MvPolynomial.C r).coeff d = if 0 = d then r else 0 := by
  rw [MvPolynomial.coeff_C]
  split_ifs <;> first | rfl | solve_by_elim [Eq.symm]

private theorem section_single (a b : σ) (r : ℕ) :
    Finsupp.single a r b = if a = b then r else 0 := by
  rw [Finsupp.single_apply]
  split_ifs <;> first | rfl | solve_by_elim [Eq.symm]

end CoordinateRules

section GeneralHelpers

/-- Transporting a ring equivalence to univariate polynomial rings. -/
def polyMapRingEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Polynomial R ≃+* Polynomial S where
  toFun := Polynomial.map e.toRingHom
  invFun := Polynomial.map e.symm.toRingHom
  left_inv p := by
    rw [Polynomial.map_map]
    have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext x; exact e.symm_apply_apply x
    rw [hc, Polynomial.map_id]
  right_inv p := by
    rw [Polynomial.map_map]
    have hc : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by ext x; exact e.apply_symm_apply x
    rw [hc, Polynomial.map_id]
  map_mul' := fun _ _ => Polynomial.map_mul _
  map_add' := fun _ _ => Polynomial.map_add _

/-- Composition of an `R`-algebra homomorphism with `MvPolynomial.aeval`. -/
theorem algHom_aeval_eq {R A B σ : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (P : MvPolynomial σ R) :
    f (MvPolynomial.aeval x P) = MvPolynomial.aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp]; simp

/-- Clearing denominators for a univariate polynomial over `FractionRing R`. -/
theorem poly_clear_denom {R : Type*} [CommRing R] [IsDomain R] (w : Polynomial (FractionRing R)) :
    ∃ d : R, d ≠ 0 ∧ ∃ W : Polynomial R,
      Polynomial.C (algebraMap R (FractionRing R) d) * w = W.map (algebraMap R (FractionRing R)) := by
  classical
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hex : ∀ k ∈ w.support, ∃ p q : R, q ≠ 0 ∧ ι q * w.coeff k = ι p := fun k _ => by
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hval⟩ := IsLocalization.surj (nonZeroDivisors R) (w.coeff k)
    exact ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, by simpa [mul_comm, ι] using hval⟩
  choose num den hden hmul using hex
  let d : R := ∏ k ∈ w.support, if h : k ∈ w.support then den k h else 1
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk => by simp [hk, hden k hk]
  let W : Polynomial R :=
    ∑ k ∈ w.support, if h : k ∈ w.support then
      Polynomial.monomial k ((∏ k' ∈ w.support.erase k,
        if h' : k' ∈ w.support then den k' h' else 1) * num k h) else 0
  refine ⟨d, hd0, W, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases hk : k ∈ w.support
  · have hWk : W.coeff k = (∏ k' ∈ w.support.erase k,
        if h' : k' ∈ w.support then den k' h' else 1) * num k hk := by
      dsimp only [W]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp only [hk, ↓reduceDIte, Polynomial.coeff_monomial, Finsupp.single_eq_same]
      · intro k' _ hne
        split_ifs
        · rw [Polynomial.coeff_monomial]; simp [hne]
      · intro hnot; exact absurd hk hnot
    rw [hWk, map_mul, ← hmul k hk]
    have hd_split : d = (∏ k' ∈ w.support.erase k, if h' : k' ∈ w.support then den k' h' else 1) * den k hk := by
      dsimp only [d]
      rw [← Finset.mul_prod_erase w.support _ hk, mul_comm]
      simp only [hk, ↓reduceDIte]
    change ι d * w.coeff k = _
    rw [hd_split, map_mul]; ring
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
    have h0 : W.coeff k = 0 := by
      dsimp only [W]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k' hk' => ?_
      simp only [hk', ↓reduceDIte, Polynomial.coeff_monomial]
      have hne : k' ≠ k := fun he => hk (he ▸ hk')
      simp [hne]
    rw [h0, map_zero]

/-- Clearing denominators for a multivariate polynomial over `FractionRing R`. -/
theorem mvPoly_clear_denom {σ R : Type*} [CommRing R] [IsDomain R]
    (U : MvPolynomial σ (FractionRing R)) :
    ∃ d : R, d ≠ 0 ∧ ∃ U₀ : MvPolynomial σ R,
      MvPolynomial.C (algebraMap R (FractionRing R) d) * U = MvPolynomial.map (algebraMap R (FractionRing R)) U₀ := by
  classical
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hex : ∀ m ∈ U.support, ∃ p q : R, q ≠ 0 ∧ ι q * U.coeff m = ι p := fun m _ => by
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hval⟩ := IsLocalization.surj (nonZeroDivisors R) (U.coeff m)
    exact ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, by simpa [mul_comm, ι] using hval⟩
  choose num den hden hmul using hex
  let d : R := ∏ m ∈ U.support, if h : m ∈ U.support then den m h else 1
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => by simp [hm, hden m hm]
  let U₀ : MvPolynomial σ R :=
    ∑ m ∈ U.support, if h : m ∈ U.support then
      MvPolynomial.monomial m ((∏ m' ∈ U.support.erase m,
        if h' : m' ∈ U.support then den m' h' else 1) * num m h) else 0
  refine ⟨d, hd0, U₀, ?_⟩
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  by_cases hm : m ∈ U.support
  · have hU0m : U₀.coeff m = (∏ m' ∈ U.support.erase m,
        if h' : m' ∈ U.support then den m' h' else 1) * num m hm := by
      dsimp only [U₀]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · simp only [hm, ↓reduceDIte, section_mono, ↓reduceIte]
      · intro m' _ hne
        split_ifs
        · rw [section_mono]; simp [hne]
      · intro hnot; exact absurd hm hnot
    rw [hU0m, map_mul, ← hmul m hm]
    have hd_split : d = (∏ m' ∈ U.support.erase m, if h' : m' ∈ U.support then den m' h' else 1) * den m hm := by
      dsimp only [d]
      rw [← Finset.mul_prod_erase U.support _ hm, mul_comm]
      simp only [hm, ↓reduceDIte]
    change ι d * U.coeff m = _
    rw [hd_split, map_mul]; ring
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
    have h0 : U₀.coeff m = 0 := by
      dsimp only [U₀]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m' hm' => ?_
      simp only [hm', ↓reduceDIte, section_mono]
      have hne : m' ≠ m := fun he => hm (he ▸ hm')
      simp [hne]
    rw [h0, map_zero]

end GeneralHelpers

section PermJordan

/-- Jordan's transposition lemma: a doubly transitive subgroup of `Perm (Fin m)` containing
a transposition equals the entire symmetric group `⊤`. -/
theorem perm_eq_top_of_two_transitive_swap {m : ℕ} (G : Subgroup (Perm (Fin m)))
    (h2t : ∀ i₁ j₁ i₂ j₂ : Fin m, i₁ ≠ j₁ → i₂ ≠ j₂ → ∃ g ∈ G, g i₁ = i₂ ∧ g j₁ = j₂)
    (hsw : ∃ i j : Fin m, i ≠ j ∧ swap i j ∈ G) : G = ⊤ := by
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  intro σ hσ
  obtain ⟨a, b, hab, rfl⟩ := hσ
  obtain ⟨i, j, hij, hmem⟩ := hsw
  obtain ⟨g, hg, hgi, hgj⟩ := h2t i j a b hij hab
  have hconj : g * swap i j * g⁻¹ = swap a b := by
    ext k
    simp only [Perm.coe_mul, Function.comp_apply, Perm.inv_def]
    by_cases hka : k = a
    · subst hka; rw [← hgi, g.symm_apply_apply, swap_apply_left, hgj, swap_apply_left]
    · by_cases hkb : k = b
      · subst hkb; rw [← hgj, g.symm_apply_apply, swap_apply_right, hgi, swap_apply_right]
      · have h1 : g.symm k ≠ i := fun h => hka (by rw [← hgi, ← h, g.apply_symm_apply])
        have h2 : g.symm k ≠ j := fun h => hkb (by rw [← hgj, ← h, g.apply_symm_apply])
        rw [swap_apply_of_ne_of_ne h1 h2, g.apply_symm_apply, swap_apply_of_ne_of_ne hka hkb]
  rw [← hconj]
  exact G.mul_mem (G.mul_mem hg hmem) (G.inv_mem hg)

end PermJordan

section AbsIrredBaseChange

/-- Over any field, a unit in `MvPolynomial σ K` has `totalDegree = 0` (is constant). -/
theorem mvPoly_isUnit_iff_totalDegree_zero {σ K : Type*} [Field K] (p : MvPolynomial σ K) :
    IsUnit p ↔ p ≠ 0 ∧ p.totalDegree = 0 := by
  constructor
  · intro hu
    refine ⟨hu.ne_zero, ?_⟩
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact zero_ne_one hq
    have hd := congrArg MvPolynomial.totalDegree hq
    rw [MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero hq0, MvPolynomial.totalDegree_one] at hd
    omega
  · rintro ⟨hp0, hd0⟩
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0]
    have hc0 : p.coeff 0 ≠ 0 := fun hc => hp0 (by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0, hc, map_zero])
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- An irreducible polynomial over `ℂ` remains irreducible over ANY field extension `E / ℂ`
(proof via Zariski's Lemma `finite_of_finite_type_of_isJacobsonRing`). -/
theorem abs_irred_base_change {σ : Type*} [Fintype σ] {E : Type*} [Field E] [Algebra ℂ E]
    {F : MvPolynomial σ ℂ} (hF : Irreducible F) :
    Irreducible (MvPolynomial.map (algebraMap ℂ E) F) := by
  let FE : MvPolynomial σ E := MvPolynomial.map (algebraMap ℂ E) F
  have hFE_not_unit : ¬ IsUnit FE := by
    intro hu
    rw [mvPoly_isUnit_iff_totalDegree_zero] at hu
    have hdeg_eq : FE.totalDegree = F.totalDegree := by
      apply le_antisymm
      · refine Finset.sup_le fun d hd => ?_
        have hne : F.coeff d ≠ 0 := fun h0 =>
          MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_map, h0, map_zero])
        exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      · refine Finset.sup_le fun d hd => ?_
        have hne : FE.coeff d ≠ 0 := by
          rw [MvPolynomial.coeff_map]
          exact fun h0 => (MvPolynomial.mem_support_iff.mp hd) ((algebraMap ℂ E).injective (by simpa using h0))
        exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    exact hF.not_isUnit ((mvPoly_isUnit_iff_totalDegree_zero F).mpr ⟨hF.ne_zero, hdeg_eq.symm.trans hu.2⟩)
  refine ⟨hFE_not_unit, ?_⟩
  intro G H hGH
  by_contra hnot; push Not at hnot
  obtain ⟨hG_nu, hH_nu⟩ := hnot
  have hG0 : G ≠ 0 := fun h => by
    rw [h, zero_mul] at hGH
    exact hF.ne_zero (MvPolynomial.map_injective (algebraMap ℂ E) (algebraMap ℂ E).injective (by simpa [FE] using hGH))
  have hH0 : H ≠ 0 := fun h => by
    rw [h, mul_zero] at hGH
    exact hF.ne_zero (MvPolynomial.map_injective (algebraMap ℂ E) (algebraMap ℂ E).injective (by simpa [FE] using hGH))
  have hG_deg : 0 < G.totalDegree := Nat.pos_of_ne_zero fun h0 =>
    hG_nu ((mvPoly_isUnit_iff_totalDegree_zero G).mpr ⟨hG0, h0⟩)
  have hH_deg : 0 < H.totalDegree := Nat.pos_of_ne_zero fun h0 =>
    hH_nu ((mvPoly_isUnit_iff_totalDegree_zero H).mpr ⟨hH0, h0⟩)
  have hexG : ∃ dG ∈ G.support, dG ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : G.totalDegree = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => by rw [hall d hd]; simp)
    omega
  have hexH : ∃ dH ∈ H.support, dH ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : H.totalDegree = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => by rw [hall d hd]; simp)
    omega
  obtain ⟨dG, hdG_mem, hdG_ne⟩ := hexG
  obtain ⟨dH, hdH_mem, hdH_ne⟩ := hexH
  let cG : E := G.coeff dG
  let cH : E := H.coeff dH
  have hcG : cG ≠ 0 := MvPolynomial.mem_support_iff.mp hdG_mem
  have hcH : cH ≠ 0 := MvPolynomial.mem_support_iff.mp hdH_mem
  let s₀ : E := (cG * cH)⁻¹
  classical
  let S : Finset E := insert s₀ (G.support.image (fun d => G.coeff d) ∪ H.support.image (fun d => H.coeff d))
  let A : Subalgebra ℂ E := Algebra.adjoin ℂ (S : Set E)
  have _ : Algebra.FiniteType ℂ A := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  have hG_coeff_A : ∀ d, G.coeff d ∈ A := fun d => by
    by_cases hd : d ∈ G.support
    · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩))))
    · rw [MvPolynomial.notMem_support_iff.mp hd]; exact A.zero_mem
  have hH_coeff_A : ∀ d, H.coeff d ∈ A := fun d => by
    by_cases hd : d ∈ H.support
    · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩))))
    · rw [MvPolynomial.notMem_support_iff.mp hd]; exact A.zero_mem
  have hs₀_A : s₀ ∈ A := Algebra.subset_adjoin (by simp [S])
  let GA : MvPolynomial σ A := ∑ d ∈ G.support, MvPolynomial.monomial d ⟨G.coeff d, hG_coeff_A d⟩
  let HA : MvPolynomial σ A := ∑ d ∈ H.support, MvPolynomial.monomial d ⟨H.coeff d, hH_coeff_A d⟩
  have hGA_map : MvPolynomial.map A.val.toRingHom GA = G := by
    simp only [GA, map_sum, MvPolynomial.map_monomial]; exact (MvPolynomial.as_sum G).symm
  have hHA_map : MvPolynomial.map A.val.toRingHom HA = H := by
    simp only [HA, map_sum, MvPolynomial.map_monomial]; exact (MvPolynomial.as_sum H).symm
  have hF_A : MvPolynomial.map (algebraMap ℂ A) F = GA * HA := by
    apply MvPolynomial.map_injective A.val.toRingHom Subtype.val_injective
    rw [map_mul, hGA_map, hHA_map, MvPolynomial.map_map]
    have hcomp : A.val.toRingHom.comp (algebraMap ℂ A) = algebraMap ℂ E := by ext z; exact A.val.commutes z
    rw [hcomp]; exact hGH
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : Algebra.FiniteType ℂ (A ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ 𝔪) Ideal.Quotient.mk_surjective
  have _ : Module.Finite ℂ (A ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ 𝔪)
  have hsurj_Q : Function.Surjective (algebraMap ℂ (A ⧸ 𝔪)) := by
    intro y
    have hint : IsIntegral ℂ y := Algebra.IsIntegral.isIntegral y
    have hmin_irred : Irreducible (minpoly ℂ y) := minpoly.irreducible hint
    have hdeg_pos : (minpoly ℂ y).degree ≠ 0 := by
      have h1 : 0 < (minpoly ℂ y).natDegree := minpoly.natDegree_pos hint
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
      exact_mod_cast (by omega : (minpoly ℂ y).natDegree ≠ 0)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (minpoly ℂ y) hdeg_pos
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hα
    have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C α) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [Polynomial.natDegree_X_sub_C] at this; omega
    have hqu : IsUnit q := (hmin_irred.isUnit_or_isUnit hq).resolve_left hlin_nu
    have hqC : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hqu)
    have hqC0 : q.coeff 0 ≠ 0 := fun h0 => hqu.ne_zero (by rw [hqC, h0, map_zero])
    have hev := minpoly.aeval ℂ y
    rw [hq, hqC, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] at hev
    have hsub0 : y - algebraMap ℂ (A ⧸ 𝔪) α = 0 :=
      (mul_eq_zero.mp hev).resolve_right (fun h => hqC0 ((algebraMap ℂ (A ⧸ 𝔪)).injective (h.trans (map_zero _).symm)))
    exact ⟨α, (sub_eq_zero.mp hsub0).symm⟩
  let eQ : ℂ ≃ₐ[ℂ] (A ⧸ 𝔪) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ 𝔪)) ⟨(algebraMap ℂ (A ⧸ 𝔪)).injective, hsurj_Q⟩
  let φ : A →ₐ[ℂ] ℂ := eQ.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ 𝔪)
  let Gℂ : MvPolynomial σ ℂ := MvPolynomial.map φ.toRingHom GA
  let Hℂ : MvPolynomial σ ℂ := MvPolynomial.map φ.toRingHom HA
  have hF_fac : F = Gℂ * Hℂ := by
    have h1 := congrArg (MvPolynomial.map φ.toRingHom) hF_A
    rw [map_mul, MvPolynomial.map_map] at h1
    have hcomp : φ.toRingHom.comp (algebraMap ℂ A) = RingHom.id ℂ := by ext z; exact φ.commutes z
    rw [hcomp, MvPolynomial.map_id] at h1; exact h1
  have hprod1 : (⟨cG, hG_coeff_A dG⟩ : A) * ⟨cH, hH_coeff_A dH⟩ * ⟨s₀, hs₀_A⟩ = 1 :=
    Subtype.ext (by change cG * cH * (cG * cH)⁻¹ = 1; exact mul_inv_cancel₀ (mul_ne_zero hcG hcH))
  have hφ_prod1 := congrArg φ hprod1
  rw [map_mul, map_mul, map_one] at hφ_prod1
  have hφ_cG : φ ⟨cG, hG_coeff_A dG⟩ ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hφ_prod1; exact zero_ne_one hφ_prod1
  have hφ_cH : φ ⟨cH, hH_coeff_A dH⟩ ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hφ_prod1; exact zero_ne_one hφ_prod1
  have hGℂ_coeff : Gℂ.coeff dG = φ ⟨cG, hG_coeff_A dG⟩ := by
    change φ (GA.coeff dG) = φ ⟨cG, hG_coeff_A dG⟩
    congr 1; apply Subtype.ext
    have h1 := congrArg (fun p : MvPolynomial σ E => p.coeff dG) hGA_map
    rwa [MvPolynomial.coeff_map] at h1
  have hHℂ_coeff : Hℂ.coeff dH = φ ⟨cH, hH_coeff_A dH⟩ := by
    change φ (HA.coeff dH) = φ ⟨cH, hH_coeff_A dH⟩
    congr 1; apply Subtype.ext
    have h1 := congrArg (fun p : MvPolynomial σ E => p.coeff dH) hHA_map
    rwa [MvPolynomial.coeff_map] at h1
  have hGℂ_nu : ¬ IsUnit Gℂ := by
    intro hu
    have hd0 := (mvPoly_isUnit_iff_totalDegree_zero Gℂ).mp hu
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hGℂ_coeff.symm ▸ hφ_cG))
    rw [hd0.2] at hle
    have hpos : 0 < dG.sum (fun _ e => e) := by
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hdG_ne
      simp only [FunLike.coe_zero, Pi.zero_apply] at hj
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))
    omega
  have hHℂ_nu : ¬ IsUnit Hℂ := by
    intro hu
    have hd0 := (mvPoly_isUnit_iff_totalDegree_zero Hℂ).mp hu
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hHℂ_coeff.symm ▸ hφ_cH))
    rw [hd0.2] at hle
    have hpos : 0 < dH.sum (fun _ e => e) := by
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hdH_ne
      simp only [FunLike.coe_zero, Pi.zero_apply] at hj
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))
    omega
  rcases hF.isUnit_or_isUnit hF_fac with hu | hu
  · exact hGℂ_nu hu
  · exact hHℂ_nu hu

/-- Total degree of `p.aeval (X j)` equals `p.natDegree` over a field. -/
theorem totalDegree_aeval_X {σ K : Type*} [Field K] (j : σ) (p : Polynomial K) :
    (p.aeval (MvPolynomial.X j : MvPolynomial σ K)).totalDegree = p.natDegree := by
  apply le_antisymm
  · rw [Polynomial.aeval_eq_sum_range]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro k hk
    rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simp only [MvPolynomial.totalDegree_X, mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · by_cases hp0 : p = 0
    · simp [hp0]
    · classical
      have hc : (p.aeval (MvPolynomial.X j : MvPolynomial σ K)).coeff
          (Finsupp.single j p.natDegree) = p.leadingCoeff := by
        rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single p.natDegree]
        · rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul,
            MvPolynomial.X_pow_eq_monomial, section_mono]
          simp only [↓reduceIte, mul_one, Polynomial.coeff_natDegree]
        · intro k _ hkn
          rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul,
            MvPolynomial.X_pow_eq_monomial, section_mono]
          have hne : Finsupp.single j k ≠ Finsupp.single j p.natDegree := fun h =>
            hkn (by simpa using congrArg (fun f : σ →₀ ℕ => f j) h)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      have hmem : Finsupp.single j p.natDegree ∈
          (p.aeval (MvPolynomial.X j : MvPolynomial σ K)).support :=
        MvPolynomial.mem_support_iff.mpr (hc.symm ▸ Polynomial.leadingCoeff_ne_zero.mpr hp0)
      simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem

/-- An irreducible polynomial `F : MvPolynomial (Axis n) ℂ` of `totalDegree ≥ 2` cannot be a
univariate polynomial in `X (e none)` alone. -/
theorem abs_irred_not_only_axis_none {n : ℕ} {e : Axes n} {F : MvPolynomial (Axis n) ℂ}
    (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree) :
    ∀ p : Polynomial ℂ, F ≠ p.aeval (MvPolynomial.X (e none)) := by
  intro p hFp
  have hp_deg : p.natDegree = F.totalDegree := by rw [hFp, totalDegree_aeval_X]
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_deg_ne0 : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp_ne]
    exact_mod_cast (by omega : p.natDegree ≠ 0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hp_deg_ne0
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hα
  have hF_fac : F = (MvPolynomial.X (e none) - MvPolynomial.C α) *
      q.aeval (MvPolynomial.X (e none)) := by
    rw [hFp, hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.C_eq_algebraMap]
  have hlin_nu : ¬ IsUnit (MvPolynomial.X (e none) - MvPolynomial.C α : MvPolynomial (Axis n) ℂ) := by
    intro hu
    have hd0 := ((mvPoly_isUnit_iff_totalDegree_zero _).mp hu).2
    have hc1 : (MvPolynomial.X (e none) - MvPolynomial.C α : MvPolynomial (Axis n) ℂ).coeff
        (Finsupp.single (e none) 1) = 1 := by
      have h0ne : (0 : Axis n →₀ ℕ) ≠ Finsupp.single (e none) 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      rw [AddMonoidAlgebra.coeff_sub, _root_.sub_apply, section_X, section_C]
      simp [h0ne]
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hc1.symm ▸ one_ne_zero))
    rw [hd0, Finsupp.sum_single_index rfl] at hle; omega
  have hq0 : q ≠ 0 := fun h => by
    rw [h, mul_zero] at hq; exact hF.ne_zero (by rw [hFp, hq, map_zero])
  have hq_deg : 1 ≤ q.natDegree := by
    have hd := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hq0, Polynomial.natDegree_X_sub_C] at hd
    omega
  have hq_nu : ¬ IsUnit (q.aeval (MvPolynomial.X (e none) : MvPolynomial (Axis n) ℂ)) := fun hu => by
    have hd0 := ((mvPoly_isUnit_iff_totalDegree_zero _).mp hu).2
    rw [totalDegree_aeval_X] at hd0; omega
  rcases hF.isUnit_or_isUnit hF_fac with hu | hu
  · exact hlin_nu hu
  · exact hq_nu hu

end AbsIrredBaseChange

section LineSectionPolyC

/-- Complex line-section polynomial of `F : MvPolynomial (Axis n) ℂ` in chart `(e, c)`. -/
def lineSectionPolyC {n : ℕ} {L : Type*} [CommRing L] [Algebra ℂ L]
    (e : Axes n) (c : Vars n → L) (F : MvPolynomial (Axis n) ℂ) : Polynomial L :=
  MvPolynomial.aeval (fun j =>
    match e.symm j with
    | none => Polynomial.X
    | some i => Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X) F

/-- Compatibility of `lineSectionPolyC` with `lineSectionPoly` on complexified real polynomials. -/
theorem lineSectionPolyC_complexify {n : ℕ} {L : Type*} [CommRing L] [Algebra ℝ L]
    [Algebra ℂ L] [IsScalarTower ℝ ℂ L]
    (e : Axes n) (c : Vars n → L) (F : MvPolynomial (Axis n) ℝ) :
    lineSectionPolyC e c (complexifyPoly (Axis n) F) = lineSectionPoly e c F := by
  unfold lineSectionPolyC lineSectionPoly complexifyPoly
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
    rw [IsScalarTower.algebraMap_apply ℝ ℂ L[X]]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, hp]
    congr 1; obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp

/-- Functoriality of `lineSectionPolyC` under a `ℂ`-algebra homomorphism. -/
theorem lineSectionPolyC_map {n : ℕ} {L₁ L₂ : Type*} [CommRing L₁] [Algebra ℂ L₁]
    [CommRing L₂] [Algebra ℂ L₂] (φ : L₁ →ₐ[ℂ] L₂)
    (e : Axes n) (c : Vars n → L₁) (F : MvPolynomial (Axis n) ℂ) :
    (lineSectionPolyC e c F).map φ.toRingHom = lineSectionPolyC e (φ ∘ c) F := by
  unfold lineSectionPolyC
  induction F using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ L₁ L₁[X],
      IsScalarTower.algebraMap_apply ℂ L₂ L₂[X], Polynomial.algebraMap_eq,
      Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ.commutes]
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.map_mul, map_mul, hp]
    congr 1
    obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp

/-- Leading-degree exactness: when `c : Vars n → L` is algebraically independent over `ℂ`,
`lineSectionPolyC e c F` has `natDegree = F.totalDegree`. -/
theorem lineSectionPolyC_natDegree_eq {n : ℕ} {L : Type*} [CommRing L] [IsDomain L] [Algebra ℂ L]
    (e : Axes n) {c : Vars n → L} (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℂ} (hF0 : F ≠ 0) :
    (lineSectionPolyC e c F).natDegree = F.totalDegree := by
  let monVal : (Axis n →₀ ℕ) → Polynomial L := fun d =>
    ∏ j ∈ d.support,
      (match e.symm j with
        | none => Polynomial.X
        | some i => Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X) ^ (d j)
  have hdeg_base : ∀ j : Axis n,
      (match e.symm j with
        | none => (Polynomial.X : Polynomial L)
        | some i => Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X).natDegree ≤ 1 := fun j => by
    obtain ⟨(_ | i), rfl⟩ := e.surjective j
    · simp
    · simp only [Equiv.symm_apply_apply]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp)))
  have hdeg_mon : ∀ d : Axis n →₀ ℕ, (monVal d).natDegree ≤ d.sum (fun _ k => k) := fun d => by
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d j) (hdeg_base j))
  have hcoeff_mon : ∀ (d : Axis n →₀ ℕ) (k : ℕ), d.sum (fun _ m => m) ≤ k →
      (monVal d).coeff k = if d.sum (fun _ m => m) = k then
        ∏ i : Fin n, c (.inl i) ^ (d (e (some i))) else 0 := by
    intro d k hk
    by_cases heq : d.sum (fun _ m => m) = k
    · simp only [heq, ↓reduceIte]
      rw [← heq]
      have hgen : ∀ (S : Finset (Axis n)) (f : Axis n → ℕ),
          (∏ j ∈ S, (match e.symm j with
            | none => (Polynomial.X : Polynomial L)
            | some i => Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X) ^ (f j)).coeff
              (∑ j ∈ S, f j) =
          ∏ j ∈ S, (match e.symm j with | none => (1 : L) | some i => c (.inl i)) ^ (f j) := by
        intro S f; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
          let p1 : Polynomial L := (match e.symm a with
            | none => Polynomial.X
            | some i => Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X) ^ (f a)
          let p2 : Polynomial L := ∏ j ∈ s, (match e.symm j with
            | none => Polynomial.X
            | some i => Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X) ^ (f j)
          have hp1_deg : p1.natDegree ≤ f a :=
            Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (f a) (hdeg_base a))
          have hp2_deg : p2.natDegree ≤ ∑ j ∈ s, f j :=
            (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ =>
              Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (f j) (hdeg_base j)))
          have hcoeff_mul : (p1 * p2).coeff (f a + ∑ j ∈ s, f j) = p1.coeff (f a) * p2.coeff (∑ j ∈ s, f j) := by
            rw [Polynomial.coeff_mul, Finset.sum_eq_single (f a, ∑ j ∈ s, f j)]
            · intro uv huv hne
              have hsum := Finset.mem_antidiagonal.mp huv
              by_cases hu : f a < uv.1
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp1_deg hu), zero_mul]
              · have hv : ∑ j ∈ s, f j < uv.2 := by
                  rcases uv with ⟨u, v⟩
                  have hne' : ¬ (u = f a ∧ v = ∑ j ∈ s, f j) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
                  dsimp only at hsum hu ⊢; omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp2_deg hv), mul_zero]
            · intro hnot; exact absurd ((Finset.mem_antidiagonal (a := (f a, ∑ j ∈ s, f j))).mpr rfl) hnot
          have hp1_c : p1.coeff (f a) = (match e.symm a with | none => (1 : L) | some i => c (.inl i)) ^ (f a) := by
            obtain ⟨(_ | i), rfl⟩ := e.surjective a
            · simp [p1]
            · simp only [p1, Equiv.symm_apply_apply]
              generalize f (e (some i)) = m
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [pow_succ, pow_succ, Polynomial.coeff_mul]
                let q : Polynomial L := (Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X) ^ m
                have hl_deg : (Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X).natDegree ≤ 1 :=
                  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
                    ((Polynomial.natDegree_mul_le).trans (by simp)))
                have hq_deg : q.natDegree ≤ m :=
                  Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m hl_deg)
                rw [Finset.sum_eq_single (m, 1)]
                · rw [ihm]; simp [Polynomial.coeff_C]
                · intro uv huv hne
                  have hsum := Finset.mem_antidiagonal.mp huv
                  by_cases hu : m < uv.1
                  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg hu), zero_mul]
                  · have hv : 1 < uv.2 := by
                      rcases uv with ⟨u, v⟩
                      have hne' : ¬ (u = m ∧ v = 1) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
                      dsimp only at hsum hu ⊢; omega
                    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl_deg hv), mul_zero]
                · intro hnot; exact absurd ((Finset.mem_antidiagonal (a := (m, 1))).mpr rfl) hnot
          rw [hcoeff_mul, hp1_c, ih]
      rw [Finsupp.sum, hgen d.support (fun j => d j)]
      have hall : (∏ j ∈ d.support, (match e.symm j with | none => (1 : L) | some i => c (.inl i)) ^ d j) =
          ∏ j : Axis n, (match e.symm j with | none => (1 : L) | some i => c (.inl i)) ^ d j := by
        apply Finset.prod_subset (Finset.subset_univ d.support)
        intro j _ hj; rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
      rw [hall, ← Equiv.prod_comp e]; simp [Fintype.prod_option]
    · simp only [heq, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_mon d) (lt_of_le_of_ne hk heq))
  have hlin_sum : lineSectionPolyC e c F =
      ∑ d ∈ F.support, Polynomial.C (algebraMap ℂ L (F.coeff d)) * monVal d := by
    conv_lhs => rw [MvPolynomial.as_sum F]
    unfold lineSectionPolyC; rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod,
      IsScalarTower.algebraMap_apply ℂ L L[X], Polynomial.algebraMap_eq]
    congr 1; refine Finset.prod_congr rfl fun j _ => by simp
  apply le_antisymm
  · rw [hlin_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (hdeg_mon d).trans (MvPolynomial.le_totalDegree hd)
  · let D := F.totalDegree
    have hcoeff_D : (lineSectionPolyC e c F).coeff D =
        ∑ d ∈ F.support, if d.sum (fun _ m => m) = D then
          algebraMap ℂ L (F.coeff d) * ∏ i : Fin n, c (.inl i) ^ (d (e (some i))) else 0 := by
      rw [hlin_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Polynomial.coeff_C_mul, hcoeff_mon d D (MvPolynomial.le_totalDegree hd)]
      split_ifs <;> simp
    let proj : (Axis n →₀ ℕ) → (Vars n →₀ ℕ) := fun d =>
      ∑ i : Fin n, Finsupp.single (Sum.inl i) (d (e (some i)))
    let H_top : MvPolynomial (Vars n) ℂ :=
      ∑ d ∈ F.support, if d.sum (fun _ m => m) = D then MvPolynomial.monomial (proj d) (F.coeff d) else 0
    have hH_eval : MvPolynomial.aeval c H_top = (lineSectionPolyC e c F).coeff D := by
      rw [hcoeff_D]; simp only [H_top, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rw [MvPolynomial.aeval_monomial]; congr 1
        have hprod : ∀ S : Finset (Fin n),
            (∑ i ∈ S, Finsupp.single (Sum.inl i : Vars n) (d (e (some i)))).prod (fun v k => c v ^ k) =
            ∏ i ∈ S, c (.inl i) ^ d (e (some i)) := by
          intro S; classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finset.prod_insert ha, ih]
            congr 1
            exact Finsupp.prod_single_index (pow_zero (c (.inl a)))
        exact hprod Finset.univ
      · rw [map_zero]
    have hexD : ∃ d₀ ∈ F.support, d₀.sum (fun _ m => m) = D := by
      obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image F.support (fun d => d.sum (fun _ m => m))
        (MvPolynomial.support_nonempty.mpr hF0)
      exact ⟨d₀, hd₀, le_antisymm (MvPolynomial.le_totalDegree hd₀) (Finset.sup_le hmax)⟩
    obtain ⟨d₀, hd₀_mem, hd₀_sum⟩ := hexD
    have hproj_inj : ∀ d₁ d₂ : Axis n →₀ ℕ,
        d₁.sum (fun _ m => m) = D → d₂.sum (fun _ m => m) = D → proj d₁ = proj d₂ → d₁ = d₂ := by
      intro d₁ d₂ h1 h2 hp
      have hsome : ∀ i : Fin n, d₁ (e (some i)) = d₂ (e (some i)) := fun i => by
        have h := congrArg (fun f : Vars n →₀ ℕ => f (.inl i)) hp
        simp only [proj, _root_.sum_apply, section_single] at h
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp),
          Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)] at h
        simpa using h
      have hsum_all : ∀ d : Axis n →₀ ℕ, d.sum (fun _ m => m) = d (e none) + ∑ i : Fin n, d (e (some i)) := fun d => by
        have h1' : d.sum (fun _ m => m) = ∑ j : Axis n, d j := by
          rw [Finsupp.sum]
          exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => Finsupp.notMem_support_iff.mp hj
        rw [h1', ← Equiv.sum_comp e, Fintype.sum_option]
      have hnone : d₁ (e none) = d₂ (e none) := by
        have hs1 := hsum_all d₁; have hs2 := hsum_all d₂
        have heq_s : ∑ i : Fin n, d₁ (e (some i)) = ∑ i : Fin n, d₂ (e (some i)) :=
          Finset.sum_congr rfl fun i _ => hsome i
        omega
      ext j; obtain ⟨(_ | i), rfl⟩ := e.surjective j
      · exact hnone
      · exact hsome i
    have hH_ne : H_top ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : MvPolynomial (Vars n) ℂ => p.coeff (proj d₀)) h0
      rw [AddMonoidAlgebra.coeff_zero] at hc0
      simp only [H_top, MvPolynomial.coeff_sum] at hc0
      rw [Finset.sum_eq_single d₀] at hc0
      · simp only [hd₀_sum, ↓reduceIte, section_mono] at hc0
        exact MvPolynomial.mem_support_iff.mp hd₀_mem hc0
      · intro d _ hdd₀
        split_ifs with hdD
        · rw [section_mono]
          have hne : proj d ≠ proj d₀ := fun hp => hdd₀ (hproj_inj d d₀ hdD hd₀_sum hp)
          simp [hne]
        · simp
      · intro hnot; exact absurd hd₀_mem hnot
    exact Polynomial.le_natDegree_of_ne_zero (by rw [← hH_eval]; exact fun h0 => hH_ne (algebraicIndependent_iff.mp hc H_top h0))

/-- Polynomial-ring version of the generic line section: lives in `(MvPolynomial (Vars n) ℂ)[X]`. -/
def lineSectionPolyUniv {n : ℕ} (e : Axes n) (F : MvPolynomial (Axis n) ℂ) :
    Polynomial (MvPolynomial (Vars n) ℂ) :=
  lineSectionPolyC e (fun v => MvPolynomial.X v) F

/-- The invertible affine shear `ℂ[a_1..a_n, X_0..X_n] ≃ₐ[ℂ] ℂ[a_1..a_n, b_1..b_n, t]`. -/
def lineShearEquiv {n : ℕ} (e : Axes n) :
    MvPolynomial (Fin n ⊕ Axis n) ℂ ≃ₐ[ℂ] MvPolynomial (Vars n ⊕ Unit) ℂ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun
      | .inl i => MvPolynomial.X (.inl (.inl i))
      | .inr j => match e.symm j with
        | none => MvPolynomial.X (.inr ())
        | some i => MvPolynomial.X (.inl (.inr i)) + MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr ()))
    (MvPolynomial.aeval fun
      | .inl (.inl i) => MvPolynomial.X (.inl i)
      | .inl (.inr i) => MvPolynomial.X (.inr (e (some i))) - MvPolynomial.X (.inl i) * MvPolynomial.X (.inr (e none))
      | .inr () => MvPolynomial.X (.inr (e none)))
    (by ext v; rcases v with (i | i) | ⟨⟩ <;> simp)
    (by
      ext v; rcases v with i | j
      · simp
      · obtain ⟨(_ | i), rfl⟩ := e.surjective j
        · simp
        · simp [sub_add_cancel])

/-- Equivalence `MvPolynomial (Vars n ⊕ Unit) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Vars n) ℂ)` separating `t`. -/
def varsUnitToPolyEquiv (n : ℕ) :
    MvPolynomial (Vars n ⊕ Unit) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Vars n) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.optionEquivSumPUnit (Vars n)).symm).trans
    (MvPolynomial.optionEquivLeft ℂ (Vars n))

@[simp] theorem varsUnitToPolyEquiv_X_inl {n : ℕ} (v : Vars n) :
    varsUnitToPolyEquiv n (MvPolynomial.X (.inl v)) = Polynomial.C (MvPolynomial.X v) := by
  simp [varsUnitToPolyEquiv]

@[simp] theorem varsUnitToPolyEquiv_X_inr {n : ℕ} :
    varsUnitToPolyEquiv n (MvPolynomial.X (.inr ())) = Polynomial.X := by
  simp [varsUnitToPolyEquiv]

/-- `varsUnitToPolyEquiv` applied to `lineShearEquiv (rename Sum.inr F)` equals `lineSectionPolyUniv e F`! -/
theorem varsUnitToPolyEquiv_lineShear {n : ℕ} (e : Axes n) (F : MvPolynomial (Axis n) ℂ) :
    varsUnitToPolyEquiv n (lineShearEquiv e (MvPolynomial.rename Sum.inr F)) =
      lineSectionPolyUniv e F := by
  unfold lineSectionPolyUniv lineSectionPolyC
  induction F using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.rename_C, MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes,
      MvPolynomial.aeval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1; obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp [lineShearEquiv]

/-- Action of `sumAlgEquiv` on `rename Sum.inr P`. -/
theorem sumAlgEquiv_rename_inr {n : ℕ} (P : MvPolynomial (Axis n) ℂ) :
    MvPolynomial.sumAlgEquiv ℂ (Fin n) (Axis n) (MvPolynomial.rename Sum.inr P) = MvPolynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.rename_C, MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, hp]; simp

/-- Lifting an irreducible polynomial `F : MvPolynomial (Axis n) ℂ` by adjoining extra independent
variables `Fin n` preserves irreducibility! -/
theorem irreducible_rename_inr {n : ℕ} {F : MvPolynomial (Axis n) ℂ} (hF : Irreducible F) :
    Irreducible (MvPolynomial.rename (Sum.inr : Axis n → Fin n ⊕ Axis n) F) := by
  let eSum := MvPolynomial.sumAlgEquiv ℂ (Fin n) (Axis n)
  rw [← MulEquiv.irreducible_iff eSum.toRingEquiv.toMulEquiv]
  change Irreducible (eSum (MvPolynomial.rename Sum.inr F))
  rw [sumAlgEquiv_rename_inr F]
  have hprime_F : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  let D := MvPolynomial (Axis n) ℂ
  have _ : Ideal.IsPrime (Ideal.span ({F} : Set D)) :=
    (Ideal.span_singleton_prime hF.ne_zero).mpr hprime_F
  let qMap : MvPolynomial (Fin n) D →+* MvPolynomial (Fin n) (D ⧸ Ideal.span ({F} : Set D)) :=
    MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({F} : Set D)))
  have hker : ∀ P : MvPolynomial (Fin n) D, qMap P = 0 ↔ MvPolynomial.C F ∣ P := fun P => by
    constructor
    · intro h0
      have hcoeff : ∀ d, F ∣ P.coeff d := fun d => by
        have hd := congrArg (fun Q : MvPolynomial (Fin n) (D ⧸ Ideal.span ({F} : Set D)) => Q.coeff d) h0
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hd
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hd)
      choose g hg using hcoeff
      refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d (g d), ?_⟩
      ext d
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      by_cases hd : d ∈ P.support
      · rw [Finset.sum_eq_single d]
        · rw [section_mono]; simp [hg d]
        · intro d' _ hne; rw [section_mono]; simp [hne]
        · intro hnot; exact absurd hd hnot
      · have hP0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
        rw [hP0, Finset.sum_eq_zero, mul_zero]
        intro d' hd'
        have hne : d' ≠ d := fun he => hd (he ▸ hd')
        rw [section_mono]; simp [hne]
    · rintro ⟨Q, rfl⟩
      rw [map_mul]
      have hCF0 : qMap (MvPolynomial.C F) = 0 := by
        rw [MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)), map_zero]
      rw [hCF0, zero_mul]
  have hprime_C : Prime (MvPolynomial.C F : MvPolynomial (Fin n) D) := by
    refine ⟨fun h0 => hF.ne_zero (by rw [← map_zero MvPolynomial.C] at h0; exact MvPolynomial.C_injective _ _ h0),
      fun hu => hF.not_isUnit (by
        obtain ⟨Q, hQ⟩ := hu.exists_right_inv
        have hc := congrArg MvPolynomial.constantCoeff hQ
        rw [map_mul, MvPolynomial.constantCoeff_C, map_one] at hc
        exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.constantCoeff Q, hc⟩),
      fun a b hab => ?_⟩
    have h0 : qMap (a * b) = 0 := (hker (a * b)).mpr hab
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with ha | hb
    · left; exact (hker a).mp ha
    · right; exact (hker b).mp hb
  exact hprime_C.irreducible

/-- `lineSectionPolyUniv e F` is irreducible in `(MvPolynomial (Vars n) ℂ)[X]` and primitive! -/
theorem lineSectionPolyUniv_irreducible {n : ℕ} (e : Axes n) {F : MvPolynomial (Axis n) ℂ}
    (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree) :
    Irreducible (lineSectionPolyUniv e F) ∧ (lineSectionPolyUniv e F).IsPrimitive := by
  have hirr : Irreducible (lineSectionPolyUniv e F) := by
    rw [← varsUnitToPolyEquiv_lineShear e F]
    have h1 := irreducible_rename_inr hF
    have h2 := (MulEquiv.irreducible_iff (lineShearEquiv e).toRingEquiv.toMulEquiv).mpr h1
    exact (MulEquiv.irreducible_iff (varsUnitToPolyEquiv n).toRingEquiv.toMulEquiv).mpr h2
  refine ⟨hirr, ?_⟩
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr; obtain ⟨q, hq⟩ := hr
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact Polynomial.isUnit_C.mp hu
  · have hdeg_u : (lineSectionPolyUniv e F).natDegree = F.totalDegree :=
      lineSectionPolyC_natDegree_eq e (MvPolynomial.algebraicIndependent_X (Vars n) ℂ) hF.ne_zero
    have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hr0 : r ≠ 0 := fun h => by rw [h, map_zero, zero_mul] at hq; exact hirr.ne_zero hq
    have hd := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hr0) hu.ne_zero, Polynomial.natDegree_C, hq_deg] at hd
    omega

/-- **Main Irreducibility Theorem (§5.1)**: For any irreducible `F : MvPolynomial (Axis n) ℂ` of
degree `e ≥ 2` and algebraically independent line parameters `c : Vars n → M` over `ℂ`,
the line-section polynomial `f_K ∈ ↥K[X]` over `K = ℂ(c)` is irreducible of degree `e`! -/
theorem lineSectionPolyC_irreducible {n : ℕ} {M : Type*} [Field M] [Algebra ℂ M]
    (e : Axes n) {c : Vars n → M} (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℂ} (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree) :
    let K : Subfield M := (IntermediateField.adjoin ℂ (Set.range c)).toSubfield
    let cK : Vars n → ↥K := fun v => ⟨c v, IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self v)⟩
    let _ : Algebra ℂ ↥K := (IntermediateField.adjoin ℂ (Set.range c)).algebra
    Irreducible (lineSectionPolyC e cK F) ∧ (lineSectionPolyC e cK F).natDegree = F.totalDegree := by
  intro K cK _
  have _ : IsScalarTower ℂ ↥K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcK : AlgebraicIndependent ℂ cK := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply algebraicIndependent_iff.mp hc p
    have h1 := congrArg (IntermediateField.adjoin ℂ (Set.range c)).val hp
    rwa [algHom_aeval_eq, map_zero] at h1
  refine ⟨?_, lineSectionPolyC_natDegree_eq e hcK hF.ne_zero⟩
  let φ_poly : MvPolynomial (Vars n) ℂ →ₐ[ℂ] ↥K := MvPolynomial.aeval cK
  have hinj : Function.Injective φ_poly :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.ext fun p => by
      simp only [RingHom.mem_ker, Ideal.mem_bot]
      exact ⟨algebraicIndependent_iff.mp hcK p, fun h => by rw [h, map_zero]⟩)
  let φ_frac : FractionRing (MvPolynomial (Vars n) ℂ) →ₐ[ℂ] ↥K :=
    IsFractionRing.liftAlgHom (g := φ_poly) hinj
  have hsurj : Function.Surjective φ_frac := by
    let S : IntermediateField ℂ M :=
      (φ_frac.fieldRange).map (IntermediateField.adjoin ℂ (Set.range c)).val
    have hle : IntermediateField.adjoin ℂ (Set.range c) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨v, rfl⟩
      refine ⟨cK v, ⟨algebraMap (MvPolynomial (Vars n) ℂ) (FractionRing (MvPolynomial (Vars n) ℂ)) (MvPolynomial.X v), ?_⟩, rfl⟩
      change φ_frac (algebraMap _ _ (MvPolynomial.X v)) = cK v
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp [φ_poly]
    intro ⟨y, hy⟩
    obtain ⟨z, ⟨x, hx⟩, hzy⟩ := hle hy
    exact ⟨x, Subtype.ext (hx.symm ▸ hzy)⟩
  let eFrac : FractionRing (MvPolynomial (Vars n) ℂ) ≃ₐ[ℂ] ↥K :=
    AlgEquiv.ofBijective φ_frac ⟨φ_frac.injective, hsurj⟩
  obtain ⟨hirr_u, hprim_u⟩ := lineSectionPolyUniv_irreducible e hF hdeg
  have hirr_frac : Irreducible ((lineSectionPolyUniv e F).map
      (algebraMap (MvPolynomial (Vars n) ℂ) (FractionRing (MvPolynomial (Vars n) ℂ)))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim_u).mp hirr_u
  have hmap_eq : ((lineSectionPolyUniv e F).map
      (algebraMap (MvPolynomial (Vars n) ℂ) (FractionRing (MvPolynomial (Vars n) ℂ)))).map eFrac.toRingHom =
      lineSectionPolyC e cK F := by
    rw [Polynomial.map_map]
    have hcomp : eFrac.toRingHom.comp (algebraMap (MvPolynomial (Vars n) ℂ)
        (FractionRing (MvPolynomial (Vars n) ℂ))) = φ_poly.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro z
        change φ_frac (algebraMap _ _ (MvPolynomial.C z)) = φ_poly (MvPolynomial.C z)
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
      · intro v
        change φ_frac (algebraMap _ _ (MvPolynomial.X v)) = φ_poly (MvPolynomial.X v)
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
    rw [hcomp]
    simpa [lineSectionPolyUniv, φ_poly, Function.comp_def] using
      lineSectionPolyC_map φ_poly e (fun v => MvPolynomial.X v) F
  rw [← hmap_eq]
  exact (MulEquiv.irreducible_iff (polyMapRingEquiv eFrac.toRingEquiv).toMulEquiv).mpr hirr_frac

end LineSectionPolyC

section DoubleTransitivity

/-- Helper: if `F : MvPolynomial (Axis n) ℂ` is irreducible of degree `≥ 2`, and `E / ℂ` is a field
extension with a point `x : Axis n → E`, then in `(FractionRing E[s])[a]`,
`F(x₀ + s, x₁ + a₁ s, ..., xₙ + aₙ s)` is irreducible! -/
theorem chord_poly_irreducible_over_ratFunc {n : ℕ} {E : Type*} [Field E] [Algebra ℂ E]
    (e : Axes n) {F : MvPolynomial (Axis n) ℂ} (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    (x : Axis n → E) :
    let Es := FractionRing (Polynomial E)
    let s : Es := algebraMap (Polynomial E) Es Polynomial.X
    let Q_a : MvPolynomial (Fin n) Es :=
      MvPolynomial.aeval (fun j =>
        match e.symm j with
        | none => MvPolynomial.C (algebraMap E Es (x j) + s)
        | some i => MvPolynomial.C (algebraMap E Es (x j)) + MvPolynomial.C s * MvPolynomial.X i)
        (MvPolynomial.map (algebraMap ℂ E) F)
    Irreducible Q_a := by
  intro Es s Q_a
  have hFE : Irreducible (MvPolynomial.map (algebraMap ℂ E) F) := abs_irred_base_change hF
  let FE_s : MvPolynomial (Axis n) E :=
    MvPolynomial.aeval (fun j =>
      match e.symm j with
      | none => MvPolynomial.X j + MvPolynomial.C (x j)
      | some _ => MvPolynomial.X j) (MvPolynomial.map (algebraMap ℂ E) F)
  let eShift : MvPolynomial (Axis n) E ≃ₐ[E] MvPolynomial (Axis n) E :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun j => match e.symm j with
        | none => MvPolynomial.X j + MvPolynomial.C (x j)
        | some _ => MvPolynomial.X j)
      (MvPolynomial.aeval fun j => match e.symm j with
        | none => MvPolynomial.X j - MvPolynomial.C (x j)
        | some _ => MvPolynomial.X j)
      (by ext j; obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp)
      (by ext j; obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp)
  have hFE_s : Irreducible FE_s := (MulEquiv.irreducible_iff eShift.toRingEquiv.toMulEquiv).mpr hFE
  let eSplit' : MvPolynomial (Axis n) E ≃ₐ[E] MvPolynomial (Fin n) (Polynomial E) :=
    (MvPolynomial.renameEquiv E e.symm).trans (MvPolynomial.optionEquivRight E (Fin n))
  let P_poly : MvPolynomial (Fin n) (Polynomial E) := eSplit' FE_s
  have hP_poly_irred : Irreducible P_poly :=
    (MulEquiv.irreducible_iff eSplit'.toRingEquiv.toMulEquiv).mpr hFE_s
  have hP_poly_prime : Prime P_poly :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_poly_irred
  have hP_not_C : ∀ p : Polynomial E, P_poly ≠ MvPolynomial.C p := by
    intro p hp
    have hFE_only : MvPolynomial.map (algebraMap ℂ E) F =
        (p.comp (Polynomial.X - Polynomial.C (x (e none)))).aeval (MvPolynomial.X (e none)) := by
      have h1 : FE_s = p.aeval (MvPolynomial.X (e none)) := by
        apply eSplit'.injective
        change P_poly = _; rw [hp]
        clear hp P_poly hP_poly_irred hP_poly_prime FE_s hFE_s
        induction p using Polynomial.induction_on' with
        | add q₁ q₂ hq₁ hq₂ => rw [map_add, map_add, map_add, hq₁, hq₂]
        | monomial k a =>
          rw [Polynomial.aeval_monomial, map_mul, map_pow, ← MvPolynomial.C_eq_algebraMap,
            ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          simp [eSplit']
      have h2 := congrArg eShift.symm h1
      change eShift.symm (eShift (MvPolynomial.map (algebraMap ℂ E) F)) = _ at h2
      rw [eShift.symm_apply_apply] at h2; rw [h2]
      clear h1 h2 hp P_poly hP_poly_irred hP_poly_prime FE_s hFE_s
      induction p using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => rw [Polynomial.add_comp, map_add, map_add, map_add, hq₁, hq₂]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp, map_mul, map_pow,
          eShift, AlgEquiv.ofAlgHom_symm_apply, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Equiv.symm_apply_apply, Polynomial.aeval_C, Polynomial.aeval_X, map_sub,
          ← MvPolynomial.C_eq_algebraMap]
    have hF_supp : ∀ d ∈ F.support, ∀ i : Fin n, d (e (some i)) = 0 := by
      intro d hd i
      have hne : (MvPolynomial.map (algebraMap ℂ E) F).coeff d ≠ 0 := by
        rw [MvPolynomial.coeff_map]
        exact fun h0 => MvPolynomial.mem_support_iff.mp hd ((algebraMap ℂ E).injective (by simpa using h0))
      rw [hFE_only, Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum] at hne
      by_contra hi0; apply hne
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul,
        MvPolynomial.X_pow_eq_monomial, section_mono]
      have hne_d : Finsupp.single (e none) k ≠ d := fun h => by
        have := congrArg (fun f : Axis n →₀ ℕ => f (e (some i))) h
        simp at this; exact hi0 this.symm
      simp [hne_d]
    let pℂ : Polynomial ℂ := ∑ k ∈ Finset.range (F.totalDegree + 1),
      Polynomial.monomial k (F.coeff (Finsupp.single (e none) k))
    have hF_eq : F = pℂ.aeval (MvPolynomial.X (e none)) := by
      ext d
      rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
      by_cases hother : ∀ i : Fin n, d (e (some i)) = 0
      · have hd_eq : d = Finsupp.single (e none) (d (e none)) := by
          ext j; obtain ⟨(_ | i), rfl⟩ := e.surjective j
          · simp
          · rw [hother i]; simp
        by_cases hle : d (e none) ≤ F.totalDegree
        · by_cases hmem_r : d (e none) ∈ Finset.range (pℂ.natDegree + 1)
          · rw [Finset.sum_eq_single (d (e none))]
            · rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul,
                MvPolynomial.X_pow_eq_monomial, section_mono]
              simp only [hd_eq.symm, ↓reduceIte, mul_one]
              dsimp only [pℂ]
              rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (d (e none))]
              · rw [Polynomial.coeff_monomial]; simp [← hd_eq]
              · intro k _ hkn; rw [Polynomial.coeff_monomial]; simp [hkn]
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
            · intro k _ hkn
              rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul,
                MvPolynomial.X_pow_eq_monomial, section_mono]
              have hne_d : Finsupp.single (e none) k ≠ d := fun h => by
                have := congrArg (fun f : Axis n →₀ ℕ => f (e none)) h; simp at this; exact hkn this
              simp [hne_d]
            · intro hnot; exact absurd hmem_r hnot
          · have hp0 : pℂ.coeff (d (e none)) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by have := Finset.mem_range.not.mp hmem_r; omega)
            have hc : pℂ.coeff (d (e none)) = F.coeff (Finsupp.single (e none) (d (e none))) := by
              dsimp only [pℂ]
              rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (d (e none))]
              · rw [Polynomial.coeff_monomial]; simp
              · intro k _ hkn; rw [Polynomial.coeff_monomial]; simp [hkn]
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
            rw [hd_eq, ← hc, hp0, Finset.sum_eq_zero]
            intro k hk
            rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul,
              MvPolynomial.X_pow_eq_monomial, section_mono]
            have hne_d : Finsupp.single (e none) k ≠ Finsupp.single (e none) (d (e none)) := fun h => by
              have hkn : k = d (e none) := by simpa using congrArg (fun f : Axis n →₀ ℕ => f (e none)) h
              exact hmem_r (hkn ▸ hk)
            simp [hne_d]
        · have hF0' : F.coeff d = 0 := by
            by_contra hne
            have hdeg_le := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            rw [hd_eq, Finsupp.sum_single_index rfl] at hdeg_le; omega
          rw [hF0', Finset.sum_eq_zero]
          intro k hk
          rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul,
            MvPolynomial.X_pow_eq_monomial, section_mono]
          have hpdeg : pℂ.natDegree ≤ F.totalDegree := by
            refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
            exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
          have hlt : k < d (e none) := by have := Finset.mem_range.mp hk; omega
          have hne_d : Finsupp.single (e none) k ≠ d := fun h => by
            have := congrArg (fun f : Axis n →₀ ℕ => f (e none)) h; simp at this; omega
          simp [hne_d]
      · push Not at hother; obtain ⟨i, hi⟩ := hother
        have hF0' : F.coeff d = 0 := by
          by_contra hne; exact hi (hF_supp d (MvPolynomial.mem_support_iff.mpr hne) i)
        rw [hF0', Finset.sum_eq_zero]
        intro k _
        rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul,
          MvPolynomial.X_pow_eq_monomial, section_mono]
        have hne_d : Finsupp.single (e none) k ≠ d := fun h => by
          have := congrArg (fun f : Axis n →₀ ℕ => f (e (some i))) h; simp at this; exact hi this.symm
        simp [hne_d]
    exact abs_irred_not_only_axis_none hF hdeg pℂ hF_eq
  let ι : Polynomial E →+* Es := algebraMap (Polynomial E) Es
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial E) Es
  let P_y : MvPolynomial (Fin n) Es := MvPolynomial.map ι P_poly
  have hPy_irred : Irreducible P_y := by
    have hPy_nu : ¬ IsUnit P_y := by
      intro hu
      obtain ⟨_, hd0⟩ := (mvPoly_isUnit_iff_totalDegree_zero P_y).mp hu
      have hP0_deg : P_poly.totalDegree = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [← hd0]
        refine Finset.sup_le fun d hd => ?_
        have hne : P_y.coeff d ≠ 0 := by
          rw [MvPolynomial.coeff_map]
          exact fun h0 => MvPolynomial.mem_support_iff.mp hd (hι_inj (by simpa using h0))
        exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      exact hP_not_C (P_poly.coeff 0) (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hP0_deg)
    refine ⟨hPy_nu, fun A B hAB => ?_⟩
    obtain ⟨dA, hdA0, A₀, hA₀⟩ := mvPoly_clear_denom A
    obtain ⟨dB, hdB0, B₀, hB₀⟩ := mvPoly_clear_denom B
    have hprod_eq : MvPolynomial.C (dA * dB) * P_poly = A₀ * B₀ := by
      apply MvPolynomial.map_injective ι hι_inj
      rw [map_mul (MvPolynomial.map ι), MvPolynomial.map_C, map_mul ι, map_mul MvPolynomial.C,
        map_mul (MvPolynomial.map ι),
        show MvPolynomial.map ι A₀ = MvPolynomial.C (ι dA) * A from hA₀.symm,
        show MvPolynomial.map ι B₀ = MvPolynomial.C (ι dB) * B from hB₀.symm,
        show MvPolynomial.map ι P_poly = A * B from hAB]; ring
    have hne_dAB : ι (dA * dB) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero (fun h => hdA0 (hι_inj (by simpa using h))) (fun h => hdB0 (hι_inj (by simpa using h)))
    have hdvd_AB : P_poly ∣ A₀ * B₀ := ⟨MvPolynomial.C (dA * dB), by rw [← hprod_eq, mul_comm]⟩
    rcases hP_poly_prime.dvd_or_dvd hdvd_AB with ⟨Q, hQ⟩ | ⟨Q, hQ⟩
    · right
      have hcancel : MvPolynomial.C (dA * dB) = Q * B₀ :=
        mul_left_cancel₀ hP_poly_irred.ne_zero (by rw [mul_comm P_poly, hprod_eq, hQ, mul_assoc])
      have hB_unit : IsUnit (MvPolynomial.C (ι dB) * B) := by
        rw [hB₀]
        have h2 := congrArg (MvPolynomial.map ι) hcancel
        rw [MvPolynomial.map_C, map_mul (MvPolynomial.map ι)] at h2
        have huC : IsUnit (MvPolynomial.C (ι (dA * dB)) : MvPolynomial (Fin n) Es) :=
          (isUnit_iff_ne_zero.mpr hne_dAB).map MvPolynomial.C
        rw [h2] at huC; exact isUnit_of_mul_isUnit_right huC
      exact isUnit_of_mul_isUnit_right hB_unit
    · left
      have hcancel : MvPolynomial.C (dA * dB) = A₀ * Q :=
        mul_left_cancel₀ hP_poly_irred.ne_zero (by rw [mul_comm P_poly, hprod_eq, hQ]; ring)
      have hA_unit : IsUnit (MvPolynomial.C (ι dA) * A) := by
        rw [hA₀]
        have h2 := congrArg (MvPolynomial.map ι) hcancel
        rw [MvPolynomial.map_C, map_mul (MvPolynomial.map ι)] at h2
        have huC : IsUnit (MvPolynomial.C (ι (dA * dB)) : MvPolynomial (Fin n) Es) :=
          (isUnit_iff_ne_zero.mpr hne_dAB).map MvPolynomial.C
        rw [h2] at huC; exact isUnit_of_mul_isUnit_left huC
      exact isUnit_of_mul_isUnit_right hA_unit
  have hs0 : s ≠ 0 := fun h => Polynomial.X_ne_zero (hι_inj (by rw [map_zero]; exact h))
  let eLin : MvPolynomial (Fin n) Es ≃ₐ[Es] MvPolynomial (Fin n) Es :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun i => MvPolynomial.C (algebraMap E Es (x (e (some i)))) + MvPolynomial.C s * MvPolynomial.X i)
      (MvPolynomial.aeval fun i => MvPolynomial.C s⁻¹ * (MvPolynomial.X i - MvPolynomial.C (algebraMap E Es (x (e (some i))))))
      (by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, map_sub,
          MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap]
        have hC_inv : MvPolynomial.C s⁻¹ * MvPolynomial.C s = (1 : MvPolynomial (Fin n) Es) := by
          rw [← map_mul, inv_mul_cancel₀ hs0, map_one]
        calc MvPolynomial.C s⁻¹ * (MvPolynomial.C (algebraMap E Es (x (e (some i)))) +
              MvPolynomial.C s * MvPolynomial.X i - MvPolynomial.C (algebraMap E Es (x (e (some i)))))
            = (MvPolynomial.C s⁻¹ * MvPolynomial.C s) * MvPolynomial.X i := by ring
          _ = MvPolynomial.X i := by rw [hC_inv, one_mul])
      (by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add, map_mul,
          MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap]
        have hC_inv : MvPolynomial.C s * MvPolynomial.C s⁻¹ = (1 : MvPolynomial (Fin n) Es) := by
          rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
        calc MvPolynomial.C (algebraMap E Es (x (e (some i)))) +
              MvPolynomial.C s * (MvPolynomial.C s⁻¹ * (MvPolynomial.X i -
                MvPolynomial.C (algebraMap E Es (x (e (some i))))))
            = MvPolynomial.C (algebraMap E Es (x (e (some i)))) +
              (MvPolynomial.C s * MvPolynomial.C s⁻¹) * (MvPolynomial.X i -
                MvPolynomial.C (algebraMap E Es (x (e (some i))))) := by ring
          _ = MvPolynomial.X i := by rw [hC_inv, one_mul]; ring)
  have heLin_eq : eLin P_y = Q_a := by
    dsimp only [P_y, P_poly, FE_s, Q_a]
    generalize MvPolynomial.map (algebraMap ℂ E) F = G
    induction G using MvPolynomial.induction_on with
    | C r =>
      simp only [eSplit', eLin, AlgEquiv.ofAlgHom_apply, AlgEquiv.trans_apply,
        MvPolynomial.aeval_C, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
        MvPolynomial.optionEquivRight_C, MvPolynomial.map_C, ← MvPolynomial.C_eq_algebraMap]
      rfl
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp]; congr 1
      obtain ⟨(_ | i), rfl⟩ := e.surjective j
      · simp only [eSplit', eLin, AlgEquiv.ofAlgHom_apply, AlgEquiv.trans_apply,
          MvPolynomial.aeval_X, Equiv.symm_apply_apply, map_add, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, MvPolynomial.rename_C, MvPolynomial.optionEquivRight_X_none,
          MvPolynomial.optionEquivRight_C, MvPolynomial.map_C, MvPolynomial.aeval_C,
          ← MvPolynomial.C_eq_algebraMap]
        rw [add_comm]; rfl
      · simp only [eSplit', eLin, AlgEquiv.ofAlgHom_apply, AlgEquiv.trans_apply,
          MvPolynomial.aeval_X, Equiv.symm_apply_apply, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, MvPolynomial.optionEquivRight_X_some, MvPolynomial.map_X]
  rw [← heLin_eq]
  exact (MulEquiv.irreducible_iff eLin.toRingEquiv.toMulEquiv).mpr hPy_irred

/-- Irreducibility for chords from a point on or off the hypersurface. -/
theorem chord_restriction_irreducible {n : ℕ} (e : Axes n) {F : MvPolynomial (Axis n) ℂ}
    (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    {E : Type*} [Field E] [Algebra ℂ E] (xE : Axis n → E)
    :
    let F_as : Polynomial (MvPolynomial (Fin n) E) :=
      MvPolynomial.aeval (fun j =>
        match e.symm j with
        | none => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.X
        | some i => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X)
        (MvPolynomial.map (algebraMap ℂ E) F)
    ∀ g_poly : Polynomial (MvPolynomial (Fin n) E), 1 ≤ g_poly.natDegree →
      ((F_as = Polynomial.X * g_poly ∧
        ∀ P : MvPolynomial (Axis n) ℂ, MvPolynomial.aeval xE P = 0 → F ∣ P) ∨
        (F_as = g_poly ∧ g_poly.eval 0 ≠ 0)) →
      Irreducible (g_poly.map (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)))) := by
  intro F_as g_poly hFas_deg hfactor
  let Ea := FractionRing (MvPolynomial (Fin n) E)
  let ιEa : MvPolynomial (Fin n) E →+* Ea := algebraMap (MvPolynomial (Fin n) E) Ea
  let Es := FractionRing (Polynomial E)
  let ιEs : Polynomial E →+* Es := algebraMap (Polynomial E) Es
  let s : Es := ιEs Polynomial.X
  have hs0 : s ≠ 0 := fun h => Polynomial.X_ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  let ePolyMv : Polynomial (MvPolynomial (Fin n) E) ≃ₐ[E] MvPolynomial (Fin n) (Polynomial E) :=
    (MvPolynomial.optionEquivLeft E (Fin n)).symm.trans (MvPolynomial.optionEquivRight E (Fin n))
  have hePolyMv_X : ePolyMv Polynomial.X = MvPolynomial.C Polynomial.X := by
    change MvPolynomial.optionEquivRight E (Fin n) ((MvPolynomial.optionEquivLeft E (Fin n)).symm Polynomial.X) = _
    have h1 : (MvPolynomial.optionEquivLeft E (Fin n)).symm Polynomial.X = MvPolynomial.X none :=
      (MvPolynomial.optionEquivLeft E (Fin n)).injective (by simp)
    rw [h1]; simp
  have hePolyMv_C_X : ∀ i : Fin n, ePolyMv (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i := fun i => by
    change MvPolynomial.optionEquivRight E (Fin n) ((MvPolynomial.optionEquivLeft E (Fin n)).symm (Polynomial.C (MvPolynomial.X i))) = _
    have h1 : (MvPolynomial.optionEquivLeft E (Fin n)).symm (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X (some i) :=
      (MvPolynomial.optionEquivLeft E (Fin n)).injective (by simp)
    rw [h1]; simp
  have hePolyMv_C_C : ∀ r : E, ePolyMv (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C (Polynomial.C r) := fun r => by
    change ePolyMv (algebraMap E _ r) = _
    rw [ePolyMv.commutes]; rfl
  let toEs : Polynomial (MvPolynomial (Fin n) E) →+* MvPolynomial (Fin n) Es :=
    (MvPolynomial.map ιEs).comp ePolyMv.toRingHom
  have htoEs_inj : Function.Injective toEs :=
    (MvPolynomial.map_injective ιEs (IsFractionRing.injective _ _)).comp ePolyMv.injective
  have htoEs_Fas : toEs F_as =
      MvPolynomial.aeval (fun j =>
        match e.symm j with
        | none => MvPolynomial.C (algebraMap E Es (xE j) + s)
        | some i => MvPolynomial.C (algebraMap E Es (xE j)) + MvPolynomial.C s * MvPolynomial.X i)
        (MvPolynomial.map (algebraMap ℂ E) F) := by
    dsimp only [F_as]
    generalize MvPolynomial.map (algebraMap ℂ E) F = G
    induction G using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change MvPolynomial.map ιEs (ePolyMv (Polynomial.C (MvPolynomial.C r))) = _
      rw [hePolyMv_C_C, MvPolynomial.map_C]; rfl
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]; congr 1
      obtain ⟨(_ | i), rfl⟩ := e.surjective j
      · simp only [MvPolynomial.aeval_X, Equiv.symm_apply_apply, map_add]
        change MvPolynomial.map ιEs (ePolyMv (Polynomial.C (MvPolynomial.C (xE (e none))))) +
          MvPolynomial.map ιEs (ePolyMv Polynomial.X) = _
        rw [hePolyMv_C_C, hePolyMv_X, MvPolynomial.map_C, MvPolynomial.map_C]; rfl
      · simp only [MvPolynomial.aeval_X, Equiv.symm_apply_apply, map_add, map_mul]
        change MvPolynomial.map ιEs (ePolyMv (Polynomial.C (MvPolynomial.C (xE (e (some i)))))) +
          MvPolynomial.map ιEs (ePolyMv (Polynomial.C (MvPolynomial.X i))) *
          MvPolynomial.map ιEs (ePolyMv Polynomial.X) = _
        rw [hePolyMv_C_C, hePolyMv_C_X, hePolyMv_X, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X, mul_comm]; rfl
  have hQa_irred : Irreducible (toEs F_as) := by
    rw [htoEs_Fas]; exact chord_poly_irreducible_over_ratFunc e hF hdeg xE
  have htoEs_X : toEs Polynomial.X = MvPolynomial.C s := by
    change MvPolynomial.map ιEs (ePolyMv Polynomial.X) = MvPolynomial.C s
    rw [hePolyMv_X, MvPolynomial.map_C]
  have hg_Es_irred : Irreducible (toEs g_poly) := by
    rcases hfactor with ⟨hFas_eq,_⟩|⟨he,_⟩
    case inr => rwa [← he]
    have h1 : toEs F_as = MvPolynomial.C s * toEs g_poly := by rw [hFas_eq, map_mul, htoEs_X]
    obtain ⟨u, hu⟩ := (isUnit_iff_ne_zero.mpr hs0).map (MvPolynomial.C (σ := Fin n))
    rw [h1, ← hu] at hQa_irred
    exact (irreducible_units_mul u).mp hQa_irred
  have hg_Es_prime : Prime (toEs g_poly) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_Es_irred
  have hgEa_deg : 1 ≤ (g_poly.map ιEa).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
  have hgEa_nu : ¬ IsUnit (g_poly.map ιEa) := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hgEa_nu, fun u v huv => ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨hu_nu, hv_nu⟩ := hnot
  have hu0 : u ≠ 0 := fun h => by
    rw [h, zero_mul] at huv; rw [huv, Polynomial.natDegree_zero] at hgEa_deg; omega
  have hv0 : v ≠ 0 := fun h => by
    rw [h, mul_zero] at huv; rw [huv, Polynomial.natDegree_zero] at hgEa_deg; omega
  have hu_deg : 1 ≤ u.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    hu_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hu0, h0]; rfl))
  have hv_deg : 1 ≤ v.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    hv_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hv0, h0]; rfl))
  obtain ⟨cu, hcu0, U, hU⟩ := poly_clear_denom u
  obtain ⟨cv, hcv0, V, hV⟩ := poly_clear_denom v
  have hprod_UV : Polynomial.C (cu * cv) * g_poly = U * V := by
    apply Polynomial.map_injective ιEa (IsFractionRing.injective _ _)
    rw [Polynomial.map_mul, Polynomial.map_C, map_mul ιEa, Polynomial.map_mul,
      show Polynomial.C (ιEa cu * ιEa cv) = Polynomial.C (ιEa cu) * Polynomial.C (ιEa cv) from map_mul _ _ _,
      ← hU, ← hV, huv]; ring
  -- Core contradiction: if a positive-degree factor `V_fac ∣ C(cu*cv) * g_poly` also divides `C(cu*cv)` in `Es[a]`,
  -- then some constant `r ∈ AlgebraicClosure E` is a root of `g_poly` identically in `a`!
  have hcontra_of_dvd_const : ∀ (V_fac : Polynomial (MvPolynomial (Fin n) E)),
      1 ≤ V_fac.natDegree →
      V_fac ∣ Polynomial.C (cu * cv) * g_poly →
      toEs V_fac ∣ toEs (Polynomial.C (cu * cv)) → False := by
    intro V_fac hVdeg hVdvd_g ⟨W_Es, hWEs⟩
    obtain ⟨d₀, hd0_ne, W_mv, hW_mv⟩ := mvPoly_clear_denom W_Es
    let W₀ : Polynomial (MvPolynomial (Fin n) E) := ePolyMv.symm W_mv
    have hW₀ : MvPolynomial.C (ιEs d₀) * W_Es = toEs W₀ := by
      change MvPolynomial.C (ιEs d₀) * W_Es = MvPolynomial.map ιEs (ePolyMv (ePolyMv.symm W_mv))
      rw [ePolyMv.apply_symm_apply]; exact hW_mv
    have htoEs_d0 : toEs (d₀.map MvPolynomial.C) = MvPolynomial.C (ιEs d₀) := by
      clear hW₀ hW_mv W₀ W_mv hd0_ne hWEs
      induction d₀ using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
      | monomial k a =>
        rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
        simp [toEs, ePolyMv]
    have hV_dvd_d0 : V_fac ∣ d₀.map MvPolynomial.C * Polynomial.C (cu * cv) := by
      refine ⟨W₀, ?_⟩
      apply htoEs_inj
      rw [map_mul (f := toEs) (d₀.map MvPolynomial.C), map_mul (f := toEs) V_fac, htoEs_d0, ← hW₀, hWEs]; ring
    let Ω := AlgebraicClosure E
    let embMv : MvPolynomial (Fin n) E →+* MvPolynomial (Fin n) Ω := MvPolynomial.map (algebraMap E Ω)
    let Ωa := FractionRing (MvPolynomial (Fin n) Ω)
    let embPoly : Polynomial (MvPolynomial (Fin n) E) →+* Polynomial Ωa :=
      Polynomial.mapRingHom ((algebraMap (MvPolynomial (Fin n) Ω) Ωa).comp embMv)
    have hemb_inj : Function.Injective ((algebraMap (MvPolynomial (Fin n) Ω) Ωa).comp embMv) :=
      (IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ (algebraMap E Ω).injective)
    have hVΩ_deg : 1 ≤ (embPoly V_fac).natDegree := by
      rwa [show embPoly V_fac = V_fac.map _ from rfl, Polynomial.natDegree_map_eq_of_injective hemb_inj]
    have hc_unit : IsUnit (embPoly (Polynomial.C (cu * cv))) := by
      rw [show embPoly (Polynomial.C (cu * cv)) = Polynomial.C (((algebraMap (MvPolynomial (Fin n) Ω) Ωa).comp embMv) (cu * cv)) from Polynomial.map_C _]
      exact (isUnit_iff_ne_zero.mpr fun h0 => mul_ne_zero hcu0 hcv0 (hemb_inj (h0.trans (map_zero _).symm))).map Polynomial.C
    have hVΩ_dvd_g : embPoly V_fac ∣ embPoly g_poly := by
      obtain ⟨q, hq⟩ := hVdvd_g
      have h1 := congrArg embPoly hq
      rw [map_mul embPoly (Polynomial.C (cu * cv)), map_mul embPoly V_fac] at h1
      obtain ⟨uC, huC⟩ := hc_unit
      have hinv : (↑uC⁻¹ : Polynomial Ωa) * (uC : Polynomial Ωa) = 1 := Units.inv_mul uC
      exact ⟨(↑uC⁻¹ : Polynomial Ωa) * embPoly q, by
        calc embPoly g_poly = (↑uC⁻¹ : Polynomial Ωa) * ((uC : Polynomial Ωa) * embPoly g_poly) := by
              rw [← mul_assoc, hinv, one_mul]
          _ = (↑uC⁻¹ : Polynomial Ωa) * (embPoly V_fac * embPoly q) := by rw [huC, h1]
          _ = embPoly V_fac * ((↑uC⁻¹ : Polynomial Ωa) * embPoly q) := by ring⟩
    let ιΩa : Ω →+* Ωa := (algebraMap (MvPolynomial (Fin n) Ω) Ωa).comp MvPolynomial.C
    have hVΩ_dvd_d0 : embPoly V_fac ∣ (d₀.map (algebraMap E Ω)).map ιΩa := by
      obtain ⟨q, hq⟩ := hV_dvd_d0
      have h1 := congrArg embPoly hq
      rw [map_mul embPoly (d₀.map MvPolynomial.C), map_mul embPoly V_fac] at h1
      have hd_eq : embPoly (d₀.map MvPolynomial.C) = (d₀.map (algebraMap E Ω)).map ιΩa := by
        change (d₀.map MvPolynomial.C).map _ = _
        rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext r; simp [embMv, ιΩa]
      rw [hd_eq] at h1
      obtain ⟨uC, huC⟩ := hc_unit
      have hinv : (↑uC⁻¹ : Polynomial Ωa) * (uC : Polynomial Ωa) = 1 := Units.inv_mul uC
      exact ⟨(↑uC⁻¹ : Polynomial Ωa) * embPoly q, by
        calc (d₀.map (algebraMap E Ω)).map ιΩa = (↑uC⁻¹ : Polynomial Ωa) * ((d₀.map (algebraMap E Ω)).map ιΩa * (uC : Polynomial Ωa)) := by
              rw [mul_comm _ (uC : Polynomial Ωa), ← mul_assoc, hinv, one_mul]
          _ = (↑uC⁻¹ : Polynomial Ωa) * (embPoly V_fac * embPoly q) := by rw [huC, h1]
          _ = embPoly V_fac * ((↑uC⁻¹ : Polynomial Ωa) * embPoly q) := by ring⟩
    have hex_root : ∃ r : Ω, (g_poly.map embMv).eval (MvPolynomial.C r) = 0 := by
      have hVΩ_nu : ¬ IsUnit (embPoly V_fac) := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      have hVΩ_ne : embPoly V_fac ≠ 0 := fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hVΩ_deg; omega
      obtain ⟨p_ir, hp_ir, hp_dvd_V⟩ := WfDvdMonoid.exists_irreducible_factor hVΩ_nu hVΩ_ne
      have hp_dvd_d0 : p_ir ∣ (d₀.map (algebraMap E Ω)).map ιΩa := hp_dvd_V.trans hVΩ_dvd_d0
      have hp_dvd_g : p_ir ∣ embPoly g_poly := hp_dvd_V.trans hVΩ_dvd_g
      have hsplits : (d₀.map (algebraMap E Ω)).Splits := IsAlgClosed.splits _
      rw [hsplits.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod] at hp_dvd_d0
      have hp_prime : Prime p_ir := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_ir
      have hlc_ne : (d₀.map (algebraMap E Ω)).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr ((Polynomial.map_ne_zero_iff (algebraMap E Ω).injective).mpr hd0_ne)
      have hp_not_dvd_C : ¬ p_ir ∣ Polynomial.C (ιΩa (d₀.map (algebraMap E Ω)).leadingCoeff) := fun hd =>
        hp_ir.not_isUnit (isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr fun h0 => hlc_ne
          (((IsFractionRing.injective (MvPolynomial (Fin n) Ω) Ωa).comp (MvPolynomial.C_injective (Fin n) Ω))
            (h0.trans (map_zero ιΩa).symm))).map Polynomial.C))
      have hp_dvd_prod := (hp_prime.dvd_or_dvd hp_dvd_d0).resolve_left hp_not_dvd_C
      have hdvd_ms : ∀ ms : Multiset (Polynomial Ωa), p_ir ∣ ms.prod → ∃ q ∈ ms, p_ir ∣ q := by
        intro ms
        refine Multiset.induction_on ms (fun h1 => absurd (isUnit_of_dvd_one h1) hp_ir.not_isUnit) ?_
        intro a t ih hd
        rw [Multiset.prod_cons] at hd
        rcases hp_prime.dvd_or_dvd hd with ha | ht
        · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
        · obtain ⟨q, hq, hqd⟩ := ih ht
          exact ⟨q, Multiset.mem_cons_of_mem hq, hqd⟩
      obtain ⟨q_lin, hq_mem, hp_dvd_lin⟩ := hdvd_ms _ hp_dvd_prod
      obtain ⟨q_lin0, hq0, rfl⟩ := Multiset.mem_map.mp hq_mem
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq0
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hp_dvd_lin
      have hlin_irred : Irreducible (Polynomial.X - Polynomial.C (ιΩa r)) := Polynomial.irreducible_X_sub_C _
      have hlin_dvd_p : Polynomial.X - Polynomial.C (ιΩa r) ∣ p_ir := by
        obtain ⟨w, hw⟩ := hp_dvd_lin
        rcases hlin_irred.isUnit_or_isUnit hw with hpu | hwu
        · exact absurd hpu hp_ir.not_isUnit
        · obtain ⟨w', hw'⟩ := hwu.exists_right_inv
          exact ⟨w', by rw [hw, mul_assoc, hw', mul_one]⟩
      have heval_Ωa : (embPoly g_poly).eval (ιΩa r) = 0 :=
        Polynomial.dvd_iff_isRoot.mp (hlin_dvd_p.trans hp_dvd_g)
      refine ⟨r, ?_⟩
      apply IsFractionRing.injective (MvPolynomial (Fin n) Ω) Ωa
      rw [map_zero, ← heval_Ωa]
      rw [show embPoly g_poly = (g_poly.map embMv).map (algebraMap (MvPolynomial (Fin n) Ω) Ωa) from
          (Polynomial.map_map _ _ _).symm]
      change algebraMap (MvPolynomial (Fin n) Ω) Ωa ((g_poly.map embMv).eval (MvPolynomial.C r)) =
        ((g_poly.map embMv).map (algebraMap (MvPolynomial (Fin n) Ω) Ωa)).eval
          (algebraMap (MvPolynomial (Fin n) Ω) Ωa (MvPolynomial.C r))
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.map_map, Polynomial.eval_map]
    obtain ⟨r, hr_zero⟩ := hex_root
    by_cases hr0 : r = 0
    · subst hr0; rw [map_zero] at hr_zero
      rcases hfactor with ⟨hFas_eq,hxE_ker⟩|⟨_,hne⟩
      case inr =>
        apply hne
        apply hemb_inj
        rw [RingHom.comp_apply,map_zero]
        have he : embMv (g_poly.eval 0) = (g_poly.map embMv).eval 0 := by
          rw [← Polynomial.eval_map_apply, map_zero]
        rw [he,hr_zero,map_zero]
      have hcoeff1 : (F_as.map embMv).coeff 1 = 0 := by
        rw [hFas_eq, Polynomial.map_mul, Polynomial.map_X, Polynomial.coeff_X_mul,
          Polynomial.coeff_zero_eq_eval_zero, hr_zero]
      let linTerm : Axis n → MvPolynomial (Fin n) Ω := fun j =>
        match e.symm j with | none => 1 | some i => MvPolynomial.X i
      have hF_lin_coeff : ∀ P : MvPolynomial (Axis n) E,
          ((MvPolynomial.aeval (fun j =>
            match e.symm j with
            | none => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.X
            | some i => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X) P).map embMv).coeff 1 =
          ∑ j : Axis n, MvPolynomial.C (algebraMap E Ω (MvPolynomial.aeval xE (MvPolynomial.pderiv j P))) * linTerm j := by
        intro P
        have hconst : ∀ Q : MvPolynomial (Axis n) E,
            ((MvPolynomial.aeval (fun k =>
              match e.symm k with
              | none => Polynomial.C (MvPolynomial.C (xE k)) + Polynomial.X
              | some i => Polynomial.C (MvPolynomial.C (xE k)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X) Q).map embMv).coeff 0 =
            MvPolynomial.C (algebraMap E Ω (MvPolynomial.aeval xE Q)) := fun Q => by
          induction Q using MvPolynomial.induction_on with
          | C a =>
            simp only [MvPolynomial.aeval_C,
              IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n) E) (Polynomial (MvPolynomial (Fin n) E)),
              Polynomial.algebraMap_eq, Polynomial.map_C, Polynomial.coeff_C_zero, ← MvPolynomial.C_eq_algebraMap]
            simp [embMv]
          | add a b ha hb => rw [map_add, Polynomial.map_add, Polynomial.coeff_add, ha, hb, map_add, map_add, map_add]
          | mul_X a k ha =>
            rw [map_mul, Polynomial.map_mul, Polynomial.mul_coeff_zero, ha, map_mul, map_mul, map_mul]; congr 1
            obtain ⟨(_ | i), rfl⟩ := e.surjective k <;> simp [embMv]
        induction P using MvPolynomial.induction_on with
        | C a =>
          simp only [MvPolynomial.aeval_C,
            IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n) E) (Polynomial (MvPolynomial (Fin n) E)),
            Polynomial.algebraMap_eq, Polynomial.map_C, Polynomial.coeff_C, one_ne_zero, ↓reduceIte,
            MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
        | add p q hp hq =>
          rw [map_add, Polynomial.map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by simp [map_add, add_mul]
        | mul_X p j hp =>
          rw [map_mul, Polynomial.map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
            Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hconst p, hp]
          have hXj0 : ((MvPolynomial.aeval (fun k =>
              match e.symm k with
              | none => Polynomial.C (MvPolynomial.C (xE k)) + Polynomial.X
              | some i => Polynomial.C (MvPolynomial.C (xE k)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X)
              (MvPolynomial.X j : MvPolynomial (Axis n) E)).map embMv).coeff 0 = MvPolynomial.C (algebraMap E Ω (xE j)) := by
            obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp [embMv]
          have hXj1 : ((MvPolynomial.aeval (fun k =>
              match e.symm k with
              | none => Polynomial.C (MvPolynomial.C (xE k)) + Polynomial.X
              | some i => Polynomial.C (MvPolynomial.C (xE k)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X)
              (MvPolynomial.X j : MvPolynomial (Axis n) E)).map embMv).coeff 1 = linTerm j := by
            obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp [embMv, linTerm]
          rw [hXj0, hXj1]
          have hleib : (∑ k : Axis n, MvPolynomial.C (algebraMap E Ω (MvPolynomial.aeval xE
              (MvPolynomial.pderiv k (p * MvPolynomial.X j)))) * linTerm k) =
              (∑ k : Axis n, MvPolynomial.C (algebraMap E Ω (MvPolynomial.aeval xE (MvPolynomial.pderiv k p))) *
                linTerm k) * MvPolynomial.C (algebraMap E Ω (xE j)) +
              MvPolynomial.C (algebraMap E Ω (MvPolynomial.aeval xE p)) * linTerm j := by
            simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X,
              add_mul, Finset.sum_add_distrib, Finset.sum_mul]
            rw [add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun k _ => by ring
            · rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hkj)]
              · simp
          rw [hleib]; ring
      rw [show F_as = _ from rfl, hF_lin_coeff] at hcoeff1
      have hall_pderiv0 : ∀ j : Axis n, MvPolynomial.aeval xE (MvPolynomial.pderiv j F) = 0 := by
        intro j
        obtain ⟨(_ | i), rfl⟩ := e.surjective j
        · have hc0 := congrArg (fun q : MvPolynomial (Fin n) Ω => q.coeff 0) hcoeff1
          rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, ← Equiv.sum_comp e, Fintype.sum_option] at hc0
          have hrest : (∑ i : Fin n, (MvPolynomial.C (algebraMap E Ω (MvPolynomial.aeval xE
              (MvPolynomial.pderiv (e (some i)) (MvPolynomial.map (algebraMap ℂ E) F)))) *
              linTerm (e (some i))).coeff 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              simp only [linTerm, Equiv.symm_apply_apply, MvPolynomial.coeff_C_mul, section_X,
                Finsupp.single_ne_zero.mpr one_ne_zero, ↓reduceIte, mul_zero]
          rw [hrest, add_zero] at hc0
          simp only [linTerm, Equiv.symm_apply_apply, mul_one, section_C, ↓reduceIte] at hc0
          have h0E : MvPolynomial.aeval xE (MvPolynomial.pderiv (e none) (MvPolynomial.map (algebraMap ℂ E) F)) = 0 :=
            (algebraMap E Ω).injective (hc0.trans (map_zero _).symm)
          rwa [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] at h0E
        · have hci := congrArg (fun q : MvPolynomial (Fin n) Ω => q.coeff (Finsupp.single i 1)) hcoeff1
          rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, ← Equiv.sum_comp e, Fintype.sum_option] at hci
          have hnone0 : (MvPolynomial.C (algebraMap E Ω (MvPolynomial.aeval xE
              (MvPolynomial.pderiv (e none) (MvPolynomial.map (algebraMap ℂ E) F)))) *
              linTerm (e none)).coeff (Finsupp.single i 1) = 0 := by
            simp only [linTerm, Equiv.symm_apply_apply, mul_one, section_C,
              (Finsupp.single_ne_zero.mpr one_ne_zero).symm, ↓reduceIte]
          rw [hnone0, zero_add, Finset.sum_eq_single i] at hci
          · simp only [linTerm, Equiv.symm_apply_apply, MvPolynomial.coeff_C_mul, section_X,
              ↓reduceIte, mul_one] at hci
            have h0E : MvPolynomial.aeval xE (MvPolynomial.pderiv (e (some i)) (MvPolynomial.map (algebraMap ℂ E) F)) = 0 :=
              (algebraMap E Ω).injective (hci.trans (map_zero _).symm)
            rwa [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] at h0E
          · intro i' _ hii'
            simp only [linTerm, Equiv.symm_apply_apply, MvPolynomial.coeff_C_mul, section_X]
            have hne : Finsupp.single i' 1 ≠ Finsupp.single i 1 := fun h => by
              have h1 := congrArg (fun f : Fin n →₀ ℕ => f i') h
              simp only [section_single, ↓reduceIte, Ne.symm hii'] at h1
              exact one_ne_zero h1
            simp [hne]
          · simp
      have hpderiv_zero : ∀ j : Axis n, MvPolynomial.pderiv j F = 0 := fun j => by
        obtain ⟨q, hq⟩ := hxE_ker (MvPolynomial.pderiv j F) (hall_pderiv0 j)
        by_contra hne
        have hq0 : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
        have hdeg_eq := congrArg MvPolynomial.totalDegree hq
        rw [MvPolynomial.totalDegree_mul_of_isDomain hF.ne_zero hq0] at hdeg_eq
        have hdeg_lt : (MvPolynomial.pderiv j F).totalDegree < F.totalDegree := by
          have hFpos : (⊥ : ℕ) < F.totalDegree := by change 0 < F.totalDegree; omega
          rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hFpos]
          intro d hd
          have hcoef : (MvPolynomial.pderiv j F).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
          rw [MvPolynomial.coeff_pderiv] at hcoef
          have hFcoef : F.coeff (d + Finsupp.single j 1) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hcoef; exact hcoef rfl
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hFcoef)
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index (rfl : (0 : ℕ) = 0)] at hle
          have h1 : d.sum (fun _ m => m) + 1 ≤ F.totalDegree := hle
          omega
        omega
      obtain ⟨d₀, hd₀_mem, hmax⟩ := Finset.exists_max_image F.support (fun d => d.sum (fun _ m => m))
        (MvPolynomial.support_nonempty.mpr hF.ne_zero)
      have hd₀_sum : d₀.sum (fun _ m => m) = F.totalDegree :=
        le_antisymm (MvPolynomial.le_totalDegree hd₀_mem) (Finset.sup_le hmax)
      have hexj : ∃ j : Axis n, d₀ j ≠ 0 := by
        by_contra hall; push Not at hall
        have hd0 : d₀ = 0 := Finsupp.ext hall
        rw [hd0, Finsupp.sum_zero_index] at hd₀_sum; omega
      obtain ⟨j, hj⟩ := hexj
      have hsub : (d₀ - Finsupp.single j 1) + Finsupp.single j 1 = d₀ := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp only [_root_.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hkj]
      have hpd_ne : (MvPolynomial.pderiv j F).coeff (d₀ - Finsupp.single j 1) ≠ 0 := by
        rw [MvPolynomial.coeff_pderiv, hsub]
        have hnat (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd₀_mem) (hnat _)
      rw [hpderiv_zero j, AddMonoidAlgebra.coeff_zero] at hpd_ne; exact hpd_ne rfl
    · have hFas_r0 : (F_as.map embMv).eval (MvPolynomial.C r) = 0 := by
        rcases hfactor with ⟨hFas_eq,_⟩|⟨he,_⟩
        · rw [hFas_eq, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, hr_zero, mul_zero]
        · rwa [he]
      let FΩ : MvPolynomial (Axis n) Ω := MvPolynomial.map (algebraMap ℂ Ω) F
      have hFΩ_irred : Irreducible FΩ := abs_irred_base_change hF
      have hsplit_root : Polynomial.IsRoot (splitAxes Ω e FΩ) (MvPolynomial.C (algebraMap E Ω (xE (e none)) + r)) := by
        let subBack : MvPolynomial (Fin n) Ω →ₐ[Ω] MvPolynomial (Fin n) Ω :=
          MvPolynomial.aeval fun i => MvPolynomial.C r⁻¹ * (MvPolynomial.X i - MvPolynomial.C (algebraMap E Ω (xE (e (some i)))))
        have hval : Polynomial.eval (MvPolynomial.C (algebraMap E Ω (xE (e none)) + r)) (splitAxes Ω e FΩ) =
            subBack ((F_as.map embMv).eval (MvPolynomial.C r)) := by
          have hFΩ_eq : FΩ = MvPolynomial.map (algebraMap E Ω) (MvPolynomial.map (algebraMap ℂ E) F) := by
            rw [MvPolynomial.map_map]; rfl
          rw [hFΩ_eq]; dsimp only [F_as]
          generalize MvPolynomial.map (algebraMap ℂ E) F = G
          induction G using MvPolynomial.induction_on with
          | C a =>
            simp only [MvPolynomial.map_C, splitAxes_C, Polynomial.eval_C, MvPolynomial.aeval_C,
              IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n) E) (Polynomial (MvPolynomial (Fin n) E)),
              Polynomial.algebraMap_eq, Polynomial.map_C, ← MvPolynomial.C_eq_algebraMap]
            simp [embMv, subBack]
          | add p q hp hq =>
            rw [map_add (MvPolynomial.map _), map_add (splitAxes Ω e), Polynomial.eval_add,
              map_add (MvPolynomial.aeval _), Polynomial.map_add, Polynomial.eval_add, map_add subBack, hp, hq]
          | mul_X p j hp =>
            rw [map_mul, map_mul, Polynomial.eval_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
            congr 1
            obtain ⟨(_ | i), rfl⟩ := e.surjective j
            · simp only [MvPolynomial.map_X, splitAxes_X_none, Polynomial.eval_X,
                MvPolynomial.aeval_X, Equiv.symm_apply_apply, Polynomial.map_add, Polynomial.map_C,
                Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, map_add]
              simp [embMv, subBack]
            · simp only [MvPolynomial.map_X, splitAxes_X_some, Polynomial.eval_C,
                MvPolynomial.aeval_X, Equiv.symm_apply_apply, Polynomial.map_add, Polynomial.map_mul,
                Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, embMv, MvPolynomial.map_C,
                MvPolynomial.map_X, subBack, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ← MvPolynomial.C_eq_algebraMap]
              have hrr : MvPolynomial.C r⁻¹ * MvPolynomial.C r = (1 : MvPolynomial (Fin n) Ω) := by
                rw [← map_mul, inv_mul_cancel₀ hr0, map_one]
              calc MvPolynomial.X i
                  = MvPolynomial.C (algebraMap E Ω (xE (e (some i)))) +
                      (MvPolynomial.C r⁻¹ * MvPolynomial.C r) *
                        (MvPolynomial.X i - MvPolynomial.C (algebraMap E Ω (xE (e (some i))))) := by
                    rw [hrr, one_mul]; ring
                _ = _ := by ring
        exact hval.trans (by rw [hFas_r0, map_zero])
      obtain ⟨Q_s, hQs⟩ := Polynomial.dvd_iff_isRoot.mpr hsplit_root
      have hFΩ_fac : FΩ = (MvPolynomial.X (e none) - MvPolynomial.C (algebraMap E Ω (xE (e none)) + r)) *
          (splitAxes Ω e).symm Q_s := by
        apply (splitAxes Ω e).injective
        rw [map_mul, map_sub, splitAxes_X_none, splitAxes_C, (splitAxes Ω e).apply_symm_apply]; exact hQs
      rcases hFΩ_irred.isUnit_or_isUnit hFΩ_fac with huL | huQ
      · have hd0 := ((mvPoly_isUnit_iff_totalDegree_zero _).mp huL).2
        have hc1 : (MvPolynomial.X (e none) - MvPolynomial.C (algebraMap E Ω (xE (e none)) + r) :
            MvPolynomial (Axis n) Ω).coeff (Finsupp.single (e none) 1) = 1 := by
          have h0ne : (0 : Axis n →₀ ℕ) ≠ Finsupp.single (e none) 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          rw [AddMonoidAlgebra.coeff_sub, _root_.sub_apply, section_X, section_C]
          simp [h0ne]
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hc1.symm ▸ one_ne_zero))
        rw [hd0, Finsupp.sum_single_index rfl] at hle; omega
      · have hQ_deg0 := ((mvPoly_isUnit_iff_totalDegree_zero _).mp huQ).2
        have hFΩ_deg : FΩ.totalDegree = F.totalDegree := by
          apply le_antisymm
          · refine Finset.sup_le fun d hd => ?_
            have hne : F.coeff d ≠ 0 := fun h0 =>
              MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_map, h0, map_zero])
            exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          · refine Finset.sup_le fun d hd => ?_
            have hne : FΩ.coeff d ≠ 0 := by
              rw [MvPolynomial.coeff_map]
              exact fun h0 => MvPolynomial.mem_support_iff.mp hd ((algebraMap ℂ Ω).injective (by simpa using h0))
            exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have hFΩ_le1 : FΩ.totalDegree ≤ 1 := by
          rw [hFΩ_fac]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [hQ_deg0, add_zero]
          exact (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by simp) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
        omega
  have hprod_Es : toEs (Polynomial.C (cu * cv)) * toEs g_poly = toEs U * toEs V := by
    rw [← map_mul, hprod_UV, map_mul]
  have hdvd_Es : toEs g_poly ∣ toEs U * toEs V :=
    ⟨toEs (Polynomial.C (cu * cv)), by rw [← hprod_Es, mul_comm]⟩
  rcases hg_Es_prime.dvd_or_dvd hdvd_Es with ⟨W_Es, hWEs⟩ | ⟨W_Es, hWEs⟩
  · have hV_dvd_c : toEs V ∣ toEs (Polynomial.C (cu * cv)) := by
      refine ⟨W_Es, mul_left_cancel₀ hg_Es_irred.ne_zero ?_⟩
      calc toEs g_poly * toEs (Polynomial.C (cu * cv)) = toEs (Polynomial.C (cu * cv)) * toEs g_poly := mul_comm _ _
        _ = toEs U * toEs V := hprod_Es
        _ = (toEs g_poly * W_Es) * toEs V := by rw [hWEs]
        _ = toEs g_poly * (toEs V * W_Es) := by ring
    have hV_deg : 1 ≤ V.natDegree := by
      have h1 := congrArg Polynomial.natDegree hV
      rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
        Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr fun h0 => hcv0 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))) hv0,
        Polynomial.natDegree_C, zero_add] at h1
      omega
    exact hcontra_of_dvd_const V hV_deg ⟨U, by rw [mul_comm V U]; exact hprod_UV⟩ hV_dvd_c
  · have hU_dvd_c : toEs U ∣ toEs (Polynomial.C (cu * cv)) := by
      refine ⟨W_Es, mul_left_cancel₀ hg_Es_irred.ne_zero ?_⟩
      calc toEs g_poly * toEs (Polynomial.C (cu * cv)) = toEs (Polynomial.C (cu * cv)) * toEs g_poly := mul_comm _ _
        _ = toEs U * toEs V := hprod_Es
        _ = toEs U * (toEs g_poly * W_Es) := by rw [hWEs]
        _ = toEs g_poly * (toEs U * W_Es) := by ring
    have hU_deg : 1 ≤ U.natDegree := by
      have h1 := congrArg Polynomial.natDegree hU
      rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
        Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr fun h0 => hcu0 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))) hu0,
        Polynomial.natDegree_C, zero_add] at h1
      omega
    exact hcontra_of_dvd_const U hU_deg ⟨V, hprod_UV⟩ hU_dvd_c

/-- Modular core of double transitivity: over `E = Frac(ℂ[X]/(F))`, the shifted chord quotient
`F(x₀ + s, x₁ + a₁ s, ...) / s` is irreducible over `FractionRing (MvPolynomial (Fin n) E)`! -/
theorem chord_quotient_irreducible {n : ℕ} (e : Axes n) {F : MvPolynomial (Axis n) ℂ}
    (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    {E : Type*} [Field E] [Algebra ℂ E] (xE : Axis n → E)
    (hxE_zero : MvPolynomial.aeval xE F = 0)
    (hxE_ker : ∀ P : MvPolynomial (Axis n) ℂ, MvPolynomial.aeval xE P = 0 → F ∣ P)
    (hFas_deg : 1 ≤ ((MvPolynomial.aeval (fun j =>
        match e.symm j with
        | none => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.X
        | some i => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X)
        (MvPolynomial.map (algebraMap ℂ E) F)) /ₘ Polynomial.X).natDegree) :
    let F_as : Polynomial (MvPolynomial (Fin n) E) :=
      MvPolynomial.aeval (fun j =>
        match e.symm j with
        | none => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.X
        | some i => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X)
        (MvPolynomial.map (algebraMap ℂ E) F)
    let g_poly : Polynomial (MvPolynomial (Fin n) E) := F_as /ₘ Polynomial.X
    Irreducible (g_poly.map (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)))) ∧
      F_as = Polynomial.X * g_poly := by
  intro F_as g_poly
  have hFas_eval0 : F_as.eval 0 = 0 := by
    have hev : ∀ P : MvPolynomial (Axis n) E,
        (MvPolynomial.aeval (fun j =>
          match e.symm j with
          | none => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.X
          | some i => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X) P).eval 0 =
        MvPolynomial.C (MvPolynomial.aeval xE P) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n) E) (Polynomial (MvPolynomial (Fin n) E)),
          Polynomial.algebraMap_eq, Polynomial.eval_C, ← MvPolynomial.C_eq_algebraMap]
        rfl
      | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, Polynomial.eval_mul, map_mul, map_mul, hp]; congr 1
        obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp
    rw [hev, MvPolynomial.aeval_map_algebraMap, hxE_zero, map_zero]
  have hFas_eq : F_as = Polynomial.X * g_poly := by
    have hmod := Polynomial.modByMonic_add_div F_as Polynomial.X
    have hrem : F_as %ₘ Polynomial.X = 0 := by
      have : Polynomial.X = Polynomial.X - Polynomial.C (0 : MvPolynomial (Fin n) E) := by simp
      rw [this, Polynomial.modByMonic_X_sub_C_eq_C_eval, hFas_eval0, map_zero]
    rw [hrem, zero_add] at hmod; exact hmod.symm
  refine ⟨?_, hFas_eq⟩
  exact chord_restriction_irreducible e hF hdeg xE g_poly hFas_deg (.inl ⟨hFas_eq,hxE_ker⟩)

/-- **Double Transitivity Theorem (§5.1, §9.1)**: For any irreducible `F : MvPolynomial (Axis n) ℂ`
of degree `e ≥ 2`, algebraically independent `c : Vars n → M` over `ℂ`, and ANY root `t₀ ∈ M`
of `lineSectionPolyC e c F = 0`, the residual polynomial `f(t) / (t - t₀)` over `K(t₀)` is
**irreducible** of degree `e - 1`! -/
theorem lineSectionPolyC_marked_irreducible {n : ℕ} {M : Type*} [Field M] [Algebra ℂ M]
    (e : Axes n) {c : Vars n → M} (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℂ} (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    {t₀ : M} (ht₀ : (lineSectionPolyC e c F).eval t₀ = 0) :
    let K₁ : Subfield M := (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).toSubfield
    let c₁ : Vars n → ↥K₁ := fun v => ⟨c v, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_range_self v))⟩
    let t₀₁ : ↥K₁ := ⟨t₀, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)⟩
    let _ : Algebra ℂ ↥K₁ := (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).algebra
    let g_res : Polynomial ↥K₁ := (lineSectionPolyC e c₁ F) /ₘ (Polynomial.X - Polynomial.C t₀₁)
    (Irreducible g_res ∧ g_res.natDegree = F.totalDegree - 1 ∧
      lineSectionPolyC e c₁ F = (Polynomial.X - Polynomial.C t₀₁) * g_res) ∧
      ∀ G : MvPolynomial (Axis n) ℂ, Irreducible G → 2 ≤ G.totalDegree → ¬ F ∣ G →
        Irreducible (lineSectionPolyC e c₁ G) := by
  intro K₁ c₁ t₀₁ _ g_res
  have _ : IsScalarTower ℂ ↥K₁ M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hroot₁ : (lineSectionPolyC e c₁ F).eval t₀₁ = 0 := by
    apply Subtype.ext
    change (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).val ((lineSectionPolyC e c₁ F).eval t₀₁) = 0
    have hmap := lineSectionPolyC_map (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).val e c₁ F
    have h1 : (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).val ((lineSectionPolyC e c₁ F).eval t₀₁) =
        ((lineSectionPolyC e c₁ F).map (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).val.toRingHom).eval t₀ :=
      (Polynomial.eval_map_apply _ _).symm
    rw [h1, hmap]; exact ht₀
  have hfac_res : lineSectionPolyC e c₁ F = (Polynomial.X - Polynomial.C t₀₁) * g_res := by
    have hmod := Polynomial.modByMonic_add_div (lineSectionPolyC e c₁ F) (Polynomial.X - Polynomial.C t₀₁)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hroot₁, map_zero, zero_add] at hmod
    exact hmod.symm
  have hc₁ : AlgebraicIndependent ℂ c₁ := by
    rw [algebraicIndependent_iff]; intro p hp
    apply algebraicIndependent_iff.mp hc p
    have h1 := congrArg (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).val hp
    rwa [algHom_aeval_eq, map_zero] at h1
  have hdeg_f : (lineSectionPolyC e c₁ F).natDegree = F.totalDegree :=
    lineSectionPolyC_natDegree_eq e hc₁ hF.ne_zero
  have hg_ne : g_res ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hfac_res
    have := congrArg Polynomial.natDegree hfac_res; rw [hdeg_f, Polynomial.natDegree_zero] at this; omega
  have hg_deg : g_res.natDegree = F.totalDegree - 1 := by
    have hd := congrArg Polynomial.natDegree hfac_res
    rw [hdeg_f, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t₀₁) hg_ne, Polynomial.natDegree_X_sub_C] at hd
    omega
  -- Build birational model `E(a) ≃ₐ[ℂ] K₁` where `E = Frac(ℂ[X]/(F))`
  let D := MvPolynomial (Axis n) ℂ ⧸ Ideal.span ({F} : Set (MvPolynomial (Axis n) ℂ))
  have _ : Ideal.IsPrime (Ideal.span ({F} : Set (MvPolynomial (Axis n) ℂ))) :=
    (Ideal.span_singleton_prime hF.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF)
  let E := FractionRing D
  let xE : Axis n → E := fun j =>
    algebraMap D E (Ideal.Quotient.mk (Ideal.span ({F} : Set (MvPolynomial (Axis n) ℂ))) (MvPolynomial.X j))
  have hxE_eval : ∀ P : MvPolynomial (Axis n) ℂ,
      MvPolynomial.aeval xE P = algebraMap D E (Ideal.Quotient.mk (Ideal.span ({F} : Set _)) P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C z =>
      rw [MvPolynomial.aeval_C, MvPolynomial.C_eq_algebraMap]
      change (algebraMap ℂ E) z = (algebraMap D E) (Ideal.Quotient.mkₐ ℂ (Ideal.span ({F} : Set _)) (algebraMap ℂ _ z))
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply ℂ D E]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X]
  have hxE_zero : MvPolynomial.aeval xE F = 0 := by
    rw [hxE_eval F, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)), map_zero]
  have hxE_ker : ∀ P : MvPolynomial (Axis n) ℂ, MvPolynomial.aeval xE P = 0 → F ∣ P := fun P hP => by
    rw [hxE_eval P] at hP
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective D E (hP.trans (map_zero _).symm)))
  -- Subfield `K = ℂ(c) ≤ K₁` and isomorphism `eFrac : Frac(ℂ[Vars]) ≃ₐ[ℂ] ↥K`
  let K : Subfield M := (IntermediateField.adjoin ℂ (Set.range c)).toSubfield
  let cK : Vars n → ↥K := fun v => ⟨c v, IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self v)⟩
  let _ : Algebra ℂ ↥K := (IntermediateField.adjoin ℂ (Set.range c)).algebra
  have _ : IsScalarTower ℂ ↥K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hKK₁ : K ≤ K₁ := by
    change IntermediateField.adjoin ℂ (Set.range c) ≤ IntermediateField.adjoin ℂ (insert t₀ (Set.range c))
    rw [IntermediateField.adjoin_le_iff]
    exact fun x hx => IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ hx)
  let inc : ↥K →ₐ[ℂ] ↥K₁ := { toRingHom := Subfield.inclusion hKK₁, commutes' := fun _ => rfl }
  have hcK : AlgebraicIndependent ℂ cK := by
    rw [algebraicIndependent_iff]; intro p hp
    apply algebraicIndependent_iff.mp hc p
    have h1 := congrArg (IntermediateField.adjoin ℂ (Set.range c)).val hp
    rwa [algHom_aeval_eq, map_zero] at h1
  let φ_poly : MvPolynomial (Vars n) ℂ →ₐ[ℂ] ↥K := MvPolynomial.aeval cK
  have hinj_φ : Function.Injective φ_poly :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.ext fun p => by
      simp only [RingHom.mem_ker, Ideal.mem_bot]
      exact ⟨algebraicIndependent_iff.mp hcK p, fun h => by rw [h, map_zero]⟩)
  let φ_frac : FractionRing (MvPolynomial (Vars n) ℂ) →ₐ[ℂ] ↥K := IsFractionRing.liftAlgHom (g := φ_poly) hinj_φ
  have hsurj_φ : Function.Surjective φ_frac := by
    let S : IntermediateField ℂ M := (φ_frac.fieldRange).map (IntermediateField.adjoin ℂ (Set.range c)).val
    have hle : IntermediateField.adjoin ℂ (Set.range c) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨v, rfl⟩
      refine ⟨cK v, ⟨algebraMap (MvPolynomial (Vars n) ℂ) (FractionRing (MvPolynomial (Vars n) ℂ)) (MvPolynomial.X v), ?_⟩, rfl⟩
      change φ_frac (algebraMap _ _ (MvPolynomial.X v)) = cK v
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp [φ_poly]
    intro ⟨y, hy⟩; obtain ⟨z, ⟨x, hx⟩, hzy⟩ := hle hy; exact ⟨x, Subtype.ext (hx.symm ▸ hzy)⟩
  let eFrac : FractionRing (MvPolynomial (Vars n) ℂ) ≃ₐ[ℂ] ↥K :=
    AlgEquiv.ofBijective φ_frac ⟨φ_frac.injective, hsurj_φ⟩
  have hfK_irred : Irreducible (lineSectionPolyC e cK F) := (lineSectionPolyC_irreducible e hc hF hdeg).1
  have hdvd_univ_of_eval_zero : ∀ Q : Polynomial (MvPolynomial (Vars n) ℂ),
      (Q.map (inc.comp φ_poly).toRingHom).eval t₀₁ = 0 → lineSectionPolyUniv e F ∣ Q := by
    intro Q hQ0
    let Q_K : Polynomial ↥K := Q.map φ_poly.toRingHom
    have hQK_eval : (Q_K.map inc.toRingHom).eval t₀₁ = 0 := by rwa [Polynomial.map_map]
    have hfK_eval : ((lineSectionPolyC e cK F).map inc.toRingHom).eval t₀₁ = 0 := by
      rw [lineSectionPolyC_map inc e cK F]; exact hroot₁
    have hdvd_K : lineSectionPolyC e cK F ∣ Q_K := by
      by_contra hnd
      obtain ⟨u, v, huv⟩ := hfK_irred.coprime_iff_not_dvd.mpr hnd
      have h1 := congrArg (fun p : Polynomial ↥K => (p.map inc.toRingHom).eval t₀₁) huv
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one,
        hfK_eval, hQK_eval, mul_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    let ιV : MvPolynomial (Vars n) ℂ →+* FractionRing (MvPolynomial (Vars n) ℂ) := algebraMap _ _
    have hcomp_eF : eFrac.toRingHom.comp ιV = φ_poly.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro z; change φ_frac (algebraMap _ _ (MvPolynomial.C z)) = φ_poly (MvPolynomial.C z)
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
      · intro v; change φ_frac (algebraMap _ _ (MvPolynomial.X v)) = φ_poly (MvPolynomial.X v)
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
    have hfK_univ : (lineSectionPolyUniv e F).map φ_poly.toRingHom = lineSectionPolyC e cK F := by
      simpa [lineSectionPolyUniv, φ_poly, Function.comp_def] using
        lineSectionPolyC_map φ_poly e (fun v => MvPolynomial.X v) F
    obtain ⟨W_K, hWK⟩ := hdvd_K
    let W_frac : Polynomial (FractionRing (MvPolynomial (Vars n) ℂ)) := W_K.map eFrac.symm.toRingHom
    have hdiv_frac : Q.map ιV = (lineSectionPolyUniv e F).map ιV * W_frac := by
      apply Polynomial.map_injective eFrac.toRingHom eFrac.injective
      rw [Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, hcomp_eF, hfK_univ]
      have hW : W_frac.map eFrac.toRingHom = W_K := (polyMapRingEquiv eFrac.toRingEquiv).apply_symm_apply W_K
      rw [hW]; exact hWK
    obtain ⟨d, hd0, W₀, hW₀⟩ := poly_clear_denom W_frac
    have hprod_R : Polynomial.C d * Q = lineSectionPolyUniv e F * W₀ := by
      apply Polynomial.map_injective ιV (IsFractionRing.injective _ _)
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, ← hW₀, hdiv_frac]; ring
    have hprime_u : Prime (lineSectionPolyUniv e F) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (lineSectionPolyUniv_irreducible e hF hdeg).1
    rcases hprime_u.dvd_or_dvd ⟨W₀, hprod_R⟩ with ⟨r, hr⟩ | hdvd_Q
    · exfalso
      have hr0 : r ≠ 0 := fun h => by rw [h, mul_zero] at hr; exact Polynomial.C_ne_zero.mpr hd0 hr
      have hdeg_u : (lineSectionPolyUniv e F).natDegree = F.totalDegree :=
        lineSectionPolyC_natDegree_eq e (MvPolynomial.algebraicIndependent_X (Vars n) ℂ) hF.ne_zero
      have hdeg_eq := congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul
        (lineSectionPolyUniv_irreducible e hF hdeg).1.ne_zero hr0, hdeg_u] at hdeg_eq
      omega
    · exact hdvd_Q
  -- Define point `p₁ : Axis n → ↥K₁` and build `eModel : Frac(E[a]) ≃ₐ[ℂ] ↥K₁`
  let p₁ : Axis n → ↥K₁ := fun j =>
    match e.symm j with | none => t₀₁ | some i => c₁ (.inr i) + c₁ (.inl i) * t₀₁
  let evP₁ : MvPolynomial (Axis n) ℂ →ₐ[ℂ] ↥K₁ := MvPolynomial.aeval p₁
  have hevP₁_line : ∀ R : MvPolynomial (Axis n) ℂ, (lineSectionPolyC e c₁ R).eval t₀₁ = evP₁ R := fun R => by
    unfold lineSectionPolyC
    induction R using MvPolynomial.induction_on with
    | C z =>
      simp only [evP₁, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply ℂ (↥K₁) (Polynomial ↥K₁), Polynomial.algebraMap_eq, Polynomial.eval_C]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hp]; congr 1
      obtain ⟨(_ | i), rfl⟩ := e.surjective j <;> simp [p₁, evP₁]
  have hp₁_zero : evP₁ F = 0 := (hevP₁_line F).symm.trans hroot₁
  have hker_evP₁ : ∀ P : MvPolynomial (Axis n) ℂ, evP₁ P = 0 → F ∣ P := fun P hP0 => by
    have hQ0 : ((lineSectionPolyUniv e P).map (inc.comp φ_poly).toRingHom).eval t₀₁ = 0 := by
      have h1 : (lineSectionPolyUniv e P).map (inc.comp φ_poly).toRingHom = lineSectionPolyC e c₁ P := by
        have hcomp_c : ((inc.comp φ_poly) ∘ fun v => MvPolynomial.X v) = c₁ := by
          funext v; apply Subtype.ext
          change (Subfield.inclusion hKK₁ (MvPolynomial.aeval cK (MvPolynomial.X v)) : M) = c v
          rw [MvPolynomial.aeval_X]; rfl
        rw [lineSectionPolyUniv, lineSectionPolyC_map, hcomp_c]
      rw [h1, hevP₁_line P, hP0]
    obtain ⟨W, hW⟩ := hdvd_univ_of_eval_zero (lineSectionPolyUniv e P) hQ0
    rw [← varsUnitToPolyEquiv_lineShear e P, ← varsUnitToPolyEquiv_lineShear e F] at hW
    have hW' : MvPolynomial.rename (Sum.inr : Axis n → Fin n ⊕ Axis n) F ∣
        MvPolynomial.rename (Sum.inr : Axis n → Fin n ⊕ Axis n) P := by
      refine ⟨(lineShearEquiv e).symm ((varsUnitToPolyEquiv n).symm W), ?_⟩
      apply (lineShearEquiv e).injective; apply (varsUnitToPolyEquiv n).injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hW]
    obtain ⟨Q', hQ'⟩ := hW'
    let evalZero : MvPolynomial (Fin n ⊕ Axis n) ℂ →ₐ[ℂ] MvPolynomial (Axis n) ℂ :=
      MvPolynomial.aeval fun | .inl _ => 0 | .inr j => MvPolynomial.X j
    have hev_inr : ∀ R : MvPolynomial (Axis n) ℂ, evalZero (MvPolynomial.rename Sum.inr R) = R := fun R => by
      induction R using MvPolynomial.induction_on with
      | C z => simp [evalZero]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p j hp => rw [map_mul, map_mul, MvPolynomial.rename_X, hp]; simp [evalZero]
    refine ⟨evalZero Q', ?_⟩
    have h1 := congrArg evalZero hQ'; rwa [map_mul, hev_inr P, hev_inr F] at h1
  let ψ_D : D →ₐ[ℂ] ↥K₁ := Ideal.Quotient.liftₐ (Ideal.span ({F} : Set _)) evP₁ fun P hP => by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP; rw [map_mul, hp₁_zero, zero_mul]
  have hψD_inj : Function.Injective ψ_D := by
    rw [injective_iff_map_eq_zero]; intro y hy
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hker_evP₁ P hy))
  let ψ_E : E →ₐ[ℂ] ↥K₁ := IsFractionRing.liftAlgHom (g := ψ_D) hψD_inj
  have hψE_xE : ∀ j : Axis n, ψ_E (xE j) = p₁ j := fun j => by
    change ψ_E (algebraMap D E (Ideal.Quotient.mk _ (MvPolynomial.X j))) = p₁ j
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    change Ideal.Quotient.lift _ evP₁.toRingHom _ (Ideal.Quotient.mk _ (MvPolynomial.X j)) = p₁ j
    rw [Ideal.Quotient.lift_mk]; simp [evP₁]
  let ψ_Ea_hom : MvPolynomial (Fin n) E →ₐ[ℂ] ↥K₁ :=
    { toRingHom := MvPolynomial.eval₂Hom ψ_E.toRingHom (fun i => c₁ (.inl i))
      commutes' := fun z => by
        change MvPolynomial.eval₂Hom ψ_E.toRingHom (fun i => c₁ (.inl i)) (MvPolynomial.C (algebraMap ℂ E z)) = _
        rw [MvPolynomial.eval₂Hom_C]; exact ψ_E.commutes z }
  have hψEa_C : ∀ r : E, ψ_Ea_hom (MvPolynomial.C r) = ψ_E r := fun r => MvPolynomial.eval₂Hom_C _ _ r
  have hψEa_X : ∀ i : Fin n, ψ_Ea_hom (MvPolynomial.X i) = c₁ (.inl i) := fun i => MvPolynomial.eval₂Hom_X' _ _ i
  have hψEa_inj : Function.Injective ψ_Ea_hom := by
    rw [injective_iff_map_eq_zero]; intro R hR0
    obtain ⟨dD, hdD0, RD, hRD_eq⟩ := mvPoly_clear_denom R
    let mkD : MvPolynomial (Axis n) ℂ →+* D := Ideal.Quotient.mk (Ideal.span ({F} : Set _))
    obtain ⟨Rlift, hRlift⟩ := MvPolynomial.map_surjective mkD Ideal.Quotient.mk_surjective RD
    let eSum := MvPolynomial.sumAlgEquiv ℂ (Fin n) (Axis n)
    let Rpoly : MvPolynomial (Fin n ⊕ Axis n) ℂ := eSum.symm Rlift
    let Q_t : Polynomial (MvPolynomial (Vars n) ℂ) := varsUnitToPolyEquiv n (lineShearEquiv e Rpoly)
    have hQt_eval : (Q_t.map (inc.comp φ_poly).toRingHom).eval t₀₁ = 0 := by
      have hcomm : ∀ P : MvPolynomial (Fin n ⊕ Axis n) ℂ,
          ((varsUnitToPolyEquiv n (lineShearEquiv e P)).map (inc.comp φ_poly).toRingHom).eval t₀₁ =
          ψ_Ea_hom (MvPolynomial.map ((algebraMap D E).comp mkD) (eSum P)) := fun P => by
        induction P using MvPolynomial.induction_on with
        | C z =>
          have h1 : varsUnitToPolyEquiv n (lineShearEquiv e (MvPolynomial.C z)) = Polynomial.C (MvPolynomial.C z) := by
            rw [MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes]; rfl
          have h2 : eSum (MvPolynomial.C z) = MvPolynomial.C (MvPolynomial.C z) := by
            rw [MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes]; rfl
          rw [h1, h2, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.map_C]
          change (inc.comp φ_poly) (algebraMap ℂ _ z) = ψ_Ea_hom (algebraMap ℂ _ z)
          rw [(inc.comp φ_poly).commutes z, ψ_Ea_hom.commutes z]
        | add p q hp hq =>
          rw [map_add, map_add, map_add, Polynomial.map_add, Polynomial.eval_add, map_add, map_add, hp, hq]
        | mul_X p v hp =>
          rw [map_mul, map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, map_mul, hp]; congr 1
          rcases v with i | j
          · simp only [lineShearEquiv, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
              varsUnitToPolyEquiv_X_inl, Polynomial.map_C, Polynomial.eval_C,
              eSum, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
            rw [hψEa_X]; apply Subtype.ext
            change (Subfield.inclusion hKK₁ (MvPolynomial.aeval cK (MvPolynomial.X (.inl i))) : M) = c (.inl i)
            rw [MvPolynomial.aeval_X]; rfl
          · obtain ⟨(_ | i), rfl⟩ := e.surjective j
            · simp only [lineShearEquiv, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
                Equiv.symm_apply_apply, varsUnitToPolyEquiv_X_inr, Polynomial.map_X, Polynomial.eval_X,
                eSum, MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C, RingHom.comp_apply]
              rw [hψEa_C, hψE_xE (e none)]; simp [p₁]
            · simp only [lineShearEquiv, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
                Equiv.symm_apply_apply, map_add, map_mul, varsUnitToPolyEquiv_X_inl,
                varsUnitToPolyEquiv_X_inr, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
                Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, eSum, MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C,
                RingHom.comp_apply]
              rw [hψEa_C, hψE_xE (e (some i))]
              apply Subtype.ext
              simp only [p₁, Equiv.symm_apply_apply, Subfield.coe_add, Subfield.coe_mul]
              change (Subfield.inclusion hKK₁ (MvPolynomial.aeval cK (MvPolynomial.X (.inr i) : MvPolynomial (Vars n) ℂ)) : M) +
                (Subfield.inclusion hKK₁ (MvPolynomial.aeval cK (MvPolynomial.X (.inl i) : MvPolynomial (Vars n) ℂ)) : M) * t₀ =
                c (.inr i) + c (.inl i) * t₀
              rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
      rw [show Q_t = varsUnitToPolyEquiv n (lineShearEquiv e Rpoly) from rfl, hcomm Rpoly]
      have hmap_R : MvPolynomial.map ((algebraMap D E).comp mkD) (eSum Rpoly) =
          MvPolynomial.C (algebraMap D E dD) * R := by
        rw [show eSum Rpoly = Rlift from eSum.apply_symm_apply Rlift, ← MvPolynomial.map_map, hRlift, hRD_eq]
      rw [hmap_R, map_mul, hR0, mul_zero]
    obtain ⟨W, hW⟩ := hdvd_univ_of_eval_zero Q_t hQt_eval
    have hdiv_Rpoly : MvPolynomial.rename (Sum.inr : Axis n → Fin n ⊕ Axis n) F ∣ Rpoly := by
      refine ⟨(lineShearEquiv e).symm ((varsUnitToPolyEquiv n).symm W), ?_⟩
      apply (lineShearEquiv e).injective; apply (varsUnitToPolyEquiv n).injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, varsUnitToPolyEquiv_lineShear]; exact hW
    obtain ⟨U, hU⟩ := hdiv_Rpoly
    have hRD0 : RD = 0 := by
      rw [← hRlift, show Rlift = eSum Rpoly from (eSum.apply_symm_apply Rlift).symm, hU, map_mul, map_mul,
        sumAlgEquiv_rename_inr F, MvPolynomial.map_C,
        show mkD F = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)), map_zero, zero_mul]
    rw [hRD0, map_zero] at hRD_eq
    have hdD_E0 : algebraMap D E dD ≠ 0 := fun h0 => hdD0 (IsFractionRing.injective D E (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hRD_eq).resolve_left (fun h => hdD_E0 (by rw [← map_zero MvPolynomial.C] at h; exact MvPolynomial.C_injective _ _ h))
  let Ea := FractionRing (MvPolynomial (Fin n) E)
  let ιEa : MvPolynomial (Fin n) E →+* Ea := algebraMap _ _
  let φ_Ea : Ea →ₐ[ℂ] ↥K₁ := IsFractionRing.liftAlgHom (g := ψ_Ea_hom) hψEa_inj
  have hφEa_surj : Function.Surjective φ_Ea := by
    let S : IntermediateField ℂ M := (φ_Ea.fieldRange).map (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).val
    have hle : IntermediateField.adjoin ℂ (insert t₀ (Set.range c)) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]; intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | ⟨v, rfl⟩
      · refine ⟨t₀₁, ⟨ιEa (MvPolynomial.C (xE (e none))), ?_⟩, rfl⟩
        change φ_Ea (algebraMap _ _ _) = t₀₁
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
        exact (hψEa_C (xE (e none))).trans ((hψE_xE (e none)).trans (by simp [p₁]))
      · rcases v with i | i
        · refine ⟨c₁ (.inl i), ⟨ιEa (MvPolynomial.X i), ?_⟩, rfl⟩
          change φ_Ea (algebraMap _ _ _) = c₁ (.inl i)
          rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
          exact hψEa_X i
        · refine ⟨c₁ (.inr i), ⟨ιEa (MvPolynomial.C (xE (e (some i))) - MvPolynomial.X i * MvPolynomial.C (xE (e none))), ?_⟩, rfl⟩
          change φ_Ea (algebraMap _ _ _) = c₁ (.inr i)
          rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
          change ψ_Ea_hom (MvPolynomial.C (xE (e (some i))) - MvPolynomial.X i * MvPolynomial.C (xE (e none))) = c₁ (.inr i)
          rw [map_sub, map_mul, hψEa_C, hψEa_C, hψEa_X, hψE_xE (e (some i)), hψE_xE (e none)]; simp [p₁]
    intro ⟨y, hy⟩; obtain ⟨z, ⟨x, hx⟩, hzy⟩ := hle hy; exact ⟨x, Subtype.ext (hx.symm ▸ hzy)⟩
  let eModel : Ea ≃ₐ[ℂ] ↥K₁ := AlgEquiv.ofBijective φ_Ea ⟨φ_Ea.injective, hφEa_surj⟩
  let shift (G : MvPolynomial (Axis n) ℂ) : Polynomial (MvPolynomial (Fin n) E) :=
    MvPolynomial.aeval (fun j =>
      match e.symm j with
      | none => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.X
      | some i => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X)
      (MvPolynomial.map (algebraMap ℂ E) G)
  have section_map (G : MvPolynomial (Axis n) ℂ) : ((shift G).map ιEa).map eModel.toRingHom =
      (lineSectionPolyC e c₁ G).comp (Polynomial.X + Polynomial.C t₀₁) := by
    rw [Polynomial.map_map]
    have hcomp : eModel.toRingHom.comp ιEa = ψ_Ea_hom.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; change φ_Ea (algebraMap _ _ (MvPolynomial.C r)) = ψ_Ea_hom (MvPolynomial.C r)
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
      · intro i; change φ_Ea (algebraMap _ _ (MvPolynomial.X i)) = ψ_Ea_hom (MvPolynomial.X i)
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
    rw [hcomp]
    have hgen : ∀ P : MvPolynomial (Axis n) ℂ,
        ((MvPolynomial.aeval (fun j =>
          match e.symm j with
          | none => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.X
          | some i => Polynomial.C (MvPolynomial.C (xE j)) + Polynomial.C (MvPolynomial.X i) * Polynomial.X)
          (MvPolynomial.map (algebraMap ℂ E) P)).map ψ_Ea_hom.toRingHom) =
        (lineSectionPolyC e c₁ P).comp (Polynomial.X + Polynomial.C t₀₁) := fun P => by
      unfold lineSectionPolyC
      rw [MvPolynomial.aeval_map_algebraMap]
      induction P using MvPolynomial.induction_on with
      | C z =>
        simp only [MvPolynomial.aeval_C,
          IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) E) (Polynomial (MvPolynomial (Fin n) E)),
          IsScalarTower.algebraMap_apply ℂ (↥K₁) (Polynomial ↥K₁), Polynomial.algebraMap_eq,
          Polynomial.map_C, Polynomial.C_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ_Ea_hom.commutes]
      | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, Polynomial.add_comp, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, Polynomial.map_mul, map_mul, Polynomial.mul_comp, hp]; congr 1
        obtain ⟨(_ | i), rfl⟩ := e.surjective j
        · simp only [Equiv.symm_apply_apply, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
            MvPolynomial.aeval_X, Polynomial.X_comp]
          change Polynomial.C (ψ_Ea_hom (MvPolynomial.C (xE (e none)))) + Polynomial.X = Polynomial.X + Polynomial.C t₀₁
          rw [hψEa_C, hψE_xE (e none), add_comm]; simp [p₁]
        · simp only [Equiv.symm_apply_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, MvPolynomial.aeval_X, Polynomial.add_comp,
            Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
          change Polynomial.C (ψ_Ea_hom (MvPolynomial.C (xE (e (some i))))) +
            Polynomial.C (ψ_Ea_hom (MvPolynomial.X i)) * Polynomial.X = _
          rw [hψEa_C, hψEa_X, hψE_xE (e (some i))]; simp only [p₁, Equiv.symm_apply_apply, map_add, map_mul]; ring
    exact hgen G
  have undo (q : Polynomial ↥K₁) (hq : Irreducible (q.comp (Polynomial.X + Polynomial.C t₀₁))) :
      Irreducible q := by
    let eTrans : Polynomial ↥K₁ ≃ₐ[↥K₁] Polynomial ↥K₁ :=
      AlgEquiv.ofAlgHom
        (Polynomial.aeval (Polynomial.X - Polynomial.C t₀₁))
        (Polynomial.aeval (Polynomial.X + Polynomial.C t₀₁))
        (by apply Polynomial.algHom_ext; simp)
        (by apply Polynomial.algHom_ext; simp)
    have heTrans_apply : eTrans (q.comp (Polynomial.X + Polynomial.C t₀₁)) = q := by
      have hcomp_eq : ∀ q : Polynomial ↥K₁,
          eTrans q = q.comp (Polynomial.X - Polynomial.C t₀₁) := fun q => by
        change q.aeval (Polynomial.X - Polynomial.C t₀₁) = q.comp (Polynomial.X - Polynomial.C t₀₁)
        rw [Polynomial.aeval_def, Polynomial.comp]; rfl
      rw [hcomp_eq, Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [← heTrans_apply]
    exact (MulEquiv.irreducible_iff eTrans.toRingEquiv.toMulEquiv).mpr hq
  refine ⟨⟨?_,hg_deg,hfac_res⟩,?_⟩
  case refine_2 =>
    intro G hG hdegG hdiff
    have hdG : 1 ≤ (shift G).natDegree := by
      have h1 := congrArg Polynomial.natDegree (section_map G)
      rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective eModel.toRingHom from eModel.injective),
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
        Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
        lineSectionPolyC_natDegree_eq e hc₁ hG.ne_zero] at h1
      omega
    have hne : (shift G).eval 0 ≠ 0 := by
      intro he
      apply hdiff
      apply hker_evP₁
      have h1 := congrArg (Polynomial.eval (0 : ↥K₁)) (section_map G)
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        zero_add, hevP₁_line] at h1
      rw [← h1, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_map,
        Polynomial.coeff_zero_eq_eval_zero, he, map_zero, map_zero]
    have hshift : Irreducible ((shift G).map ιEa) :=
      chord_restriction_irreducible e hG hdegG xE (shift G) hdG (.inr ⟨rfl,hne⟩)
    apply undo
    rw [← section_map]
    exact (MulEquiv.irreducible_iff (polyMapRingEquiv eModel.toRingEquiv).toMulEquiv).mpr hshift
  let F_as := shift F
  let g_poly : Polynomial (MvPolynomial (Fin n) E) := F_as /ₘ Polynomial.X
  have hFas_map : (F_as.map ιEa).map eModel.toRingHom =
      (lineSectionPolyC e c₁ F).comp (Polynomial.X + Polynomial.C t₀₁) := section_map F
  have hFas_eq_X : F_as = Polynomial.X * g_poly := by
    have hmod := Polynomial.modByMonic_add_div F_as Polynomial.X
    have hev0 : F_as.eval 0 = 0 := by
      have h1 : ((F_as.map ιEa).map eModel.toRingHom).eval 0 = 0 := by
        rw [hFas_map, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, hroot₁]
      apply IsFractionRing.injective (MvPolynomial (Fin n) E) Ea
      apply eModel.injective
      rw [map_zero, map_zero, ← h1]
      have h2 : eModel (ιEa (F_as.eval 0)) = ((F_as.map ιEa).map eModel.toRingHom).eval 0 := by
        rw [show (0 : ↥K₁) = eModel.toRingHom (ιEa 0) by simp,
          Polynomial.eval_map_apply, Polynomial.eval_map_apply]; rfl
      exact h2
    have hrem : F_as %ₘ Polynomial.X = 0 := by
      have : Polynomial.X = Polynomial.X - Polynomial.C (0 : MvPolynomial (Fin n) E) := by
        rw [map_zero]; exact (sub_zero (Polynomial.X : Polynomial (MvPolynomial (Fin n) E))).symm
      rw [this, Polynomial.modByMonic_X_sub_C_eq_C_eval, hev0, map_zero]
    rw [hrem, zero_add] at hmod; exact hmod.symm
  have hg_map : (g_poly.map ιEa).map eModel.toRingHom = g_res.comp (Polynomial.X + Polynomial.C t₀₁) := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    calc Polynomial.X * ((g_poly.map ιEa).map eModel.toRingHom)
        = ((Polynomial.X * g_poly).map ιEa).map eModel.toRingHom := by simp
      _ = (F_as.map ιEa).map eModel.toRingHom := by rw [← hFas_eq_X]
      _ = (lineSectionPolyC e c₁ F).comp (Polynomial.X + Polynomial.C t₀₁) := hFas_map
      _ = ((Polynomial.X - Polynomial.C t₀₁) * g_res).comp (Polynomial.X + Polynomial.C t₀₁) := by rw [hfac_res]
      _ = Polynomial.X * (g_res.comp (Polynomial.X + Polynomial.C t₀₁)) := by
        rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
  have hg_poly_deg : 1 ≤ g_poly.natDegree := by
    have h1 := congrArg Polynomial.natDegree hg_map
    rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective eModel.toRingHom from eModel.injective),
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
      Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hg_deg] at h1
    omega
  have hg_Ea_irred : Irreducible (g_poly.map ιEa) :=
    (chord_quotient_irreducible e hF hdeg xE hxE_zero hxE_ker hg_poly_deg).1
  have hg_shift_irred : Irreducible (g_res.comp (Polynomial.X + Polynomial.C t₀₁)) := by
    rw [← hg_map]
    exact (MulEquiv.irreducible_iff (polyMapRingEquiv eModel.toRingEquiv).toMulEquiv).mpr hg_Ea_irred
  exact undo _ hg_shift_irred

/-- **Double Transitivity Theorem (§5.1, §9.1)**: For any irreducible `F : MvPolynomial (Axis n) ℂ`
of degree `e ≥ 2`, algebraically independent `c : Vars n → M` over `ℂ`, and ANY root `t₀ ∈ M`
of `lineSectionPolyC e c F = 0`, the residual polynomial `f(t) / (t - t₀)` over `K(t₀)` is
**irreducible** of degree `e - 1`! -/
theorem lineSectionPolyC_residual_irreducible {n : ℕ} {M : Type*} [Field M] [Algebra ℂ M]
    (e : Axes n) {c : Vars n → M} (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℂ} (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    {t₀ : M} (ht₀ : (lineSectionPolyC e c F).eval t₀ = 0) :
    let K₁ : Subfield M := (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).toSubfield
    let c₁ : Vars n → ↥K₁ := fun v => ⟨c v, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_range_self v))⟩
    let t₀₁ : ↥K₁ := ⟨t₀, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)⟩
    let _ : Algebra ℂ ↥K₁ := (IntermediateField.adjoin ℂ (insert t₀ (Set.range c))).algebra
    let g_res : Polynomial ↥K₁ := (lineSectionPolyC e c₁ F) /ₘ (Polynomial.X - Polynomial.C t₀₁)
    Irreducible g_res ∧ g_res.natDegree = F.totalDegree - 1 ∧
      lineSectionPolyC e c₁ F = (Polynomial.X - Polynomial.C t₀₁) * g_res := by
  exact (lineSectionPolyC_marked_irreducible e hc hF hdeg ht₀).1

end DoubleTransitivity

end Ivrii.Formal
