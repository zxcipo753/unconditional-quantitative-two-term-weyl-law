module
public import TwoTermWeylLawLean.R9Ivrii.SymSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! ## Free (regular + linearly disjoint) extensions (`FreeOver`, §§13.1, 13.4, 18.1)

Provides the clean `Subfield`-level predicate `FreeOver K H E` (meaning `K ≤ H`, `K ≤ E`,
`H/K` is regular, and `H` is linearly disjoint from `E` over `K`) together with its core
structural properties used throughout the joint word induction:
- `FreeOver.preservesSquares`: `PreservesSquares E (H ⊔ E)`;
- `FreeOver.free_descent`: Lemma `lem:free` in `SqEq` form;
- `FreeOver.mono_right`: shrinking `E`;
- `FreeOver.regular_sup`: `(H ⊔ E) / E` is regular (`∀ z ∈ H ⊔ E, IsAlgebraic E z → z ∈ E`);
- `FreeOver.algebraic_ext`: base-extending `E` by ANY algebraic extension `E' / E` preserves
  `FreeOver K H E'`. -/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace Ivrii.Formal

section FreeOverHelpers

/-- Homogeneous evaluation of a product of linear factors `∏ (X - r)` over a field. -/
private theorem hom_eval_multiset_prod {C A : Type*} [Field C] [CommRing A] [Algebra C A]
    (S : Multiset C) (a b : A) :
    ∑ i ∈ Finset.range (S.card + 1),
        algebraMap C A ((S.map fun r => Polynomial.X - Polynomial.C r).prod.coeff i) *
          a ^ i * b ^ (S.card - i) =
      (S.map fun r => a - algebraMap C A r * b).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih =>
    let P : Polynomial C := (S.map fun s => Polynomial.X - Polynomial.C s).prod
    have hP_deg : P.natDegree ≤ S.card := by
      have hm : ∀ T : Multiset C, (T.map fun s => Polynomial.X - Polynomial.C s).prod.natDegree ≤ T.card := by
        intro T; induction T using Multiset.induction_on with
        | empty => simp
        | cons t T ihT =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          exact (Polynomial.natDegree_mul_le).trans (by
            have h1 : (Polynomial.X - Polynomial.C t).natDegree ≤ 1 := by
              rw [Polynomial.natDegree_X_sub_C]
            omega)
      exact hm S
    have hP_hi : P.coeff (S.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, ← ih]
    have hcoeff : ∀ i : ℕ, ((Polynomial.X - Polynomial.C r) * P).coeff i =
        (if i = 0 then 0 else P.coeff (i - 1)) - r * P.coeff i := by
      intro i
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases i with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    have hsum_split :
        ∑ i ∈ Finset.range (S.card + 1 + 1),
            algebraMap C A (((Polynomial.X - Polynomial.C r) * P).coeff i) *
              a ^ i * b ^ (S.card + 1 - i) =
        (∑ i ∈ Finset.range (S.card + 1 + 1),
            algebraMap C A (if i = 0 then 0 else P.coeff (i - 1)) * a ^ i * b ^ (S.card + 1 - i)) -
        (∑ i ∈ Finset.range (S.card + 1 + 1),
            algebraMap C A (r * P.coeff i) * a ^ i * b ^ (S.card + 1 - i)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hcoeff i, map_sub]; ring
    rw [hsum_split]
    have h1 : (∑ i ∈ Finset.range (S.card + 1 + 1),
        algebraMap C A (if i = 0 then 0 else P.coeff (i - 1)) * a ^ i * b ^ (S.card + 1 - i)) =
        a * ∑ j ∈ Finset.range (S.card + 1), algebraMap C A (P.coeff j) * a ^ j * b ^ (S.card - j) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [show S.card + 1 - (j + 1) = S.card - j by omega, pow_succ]; ring
    have h2 : (∑ i ∈ Finset.range (S.card + 1 + 1),
        algebraMap C A (r * P.coeff i) * a ^ i * b ^ (S.card + 1 - i)) =
        algebraMap C A r * b * ∑ j ∈ Finset.range (S.card + 1),
          algebraMap C A (P.coeff j) * a ^ j * b ^ (S.card - j) := by
      rw [Finset.sum_range_succ, hP_hi, mul_zero, map_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : S.card + 1 - j = (S.card - j) + 1 := by omega
      rw [hsub, pow_succ, map_mul]; ring
    rw [h1, h2]; ring

/-- If `A.LinearDisjoint B` over `K` inside `M`, any `K`-basis `BA` of `A` is `B`-linearly
independent in `M`. -/
private theorem linearDisjoint_basis_ind {K M ι : Type*} [Field K] [Field M] [Algebra K M]
    {A B : IntermediateField K M} (hld : A.LinearDisjoint B) (BA : Module.Basis ι K A)
    {s : Finset ι} {f : ι → B} (hsum : ∑ i ∈ s, (f i : M) * (BA i : M) = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  let mul : A ⊗[K] B →ₐ[K] M :=
    Algebra.TensorProduct.lift A.val B.val (fun _ _ => Commute.all _ _)
  have hmul_inj : Function.Injective mul := linearDisjoint_lift_injective hld
  have hten : ∑ i ∈ s, BA i ⊗ₜ[K] f i = 0 := by
    apply hmul_inj
    rw [map_sum, map_zero]
    rw [← hsum]
    apply Finset.sum_congr rfl; intro i _
    rw [Algebra.TensorProduct.lift_tmul, mul_comm]; rfl
  intro i hi
  have hc := congrArg (fun x => tensorCoordLeft BA x i) hten
  rw [map_sum, _root_.sum_apply, map_zero, FunLike.coe_zero, Pi.zero_apply] at hc
  simp only [tensorCoordLeft_tmul, Module.Basis.repr_self, Finsupp.single_apply] at hc
  have hite : ∀ j ∈ s, (if i = j then (1 : K) else 0) • f j = if i = j then f j else 0 := by
    intro j _; split_ifs <;> simp
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq s i] at hc
  simpa [hi] using hc

/-- Coordinate projection of `embedRegularTensor` along `rightTensorBasis`. -/
private theorem embedRegularTensor_coordLeft (K H E C C' : Type*) [Field K] [Field H] [Field E]
    [Field C] [Field C'] [Algebra K H] [Algebra K E] [Algebra K C] [Algebra K C']
    [Algebra E C'] [IsScalarTower K E C'] [Algebra C C'] [IsScalarTower K C C']
    (x : H ⊗[K] E) (i : Module.Basis.ofVectorSpaceIndex K H) :
    let _ : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
    tensorCoordLeft (rightTensorBasis K H C) (embedRegularTensor K H E C C' x) i =
      algebraMap E C' (tensorCoordLeft (Module.Basis.ofVectorSpace K H) x i) := by
  classical
  let _ : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
  let BH := Module.Basis.ofVectorSpace K H
  let BC := rightTensorBasis K H C
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [embedRegularTensor_tmul, tensorCoordLeft_tmul, tensorCoordLeft_tmul]
    have ha : a = ∑ j ∈ (BH.repr a).support, (BH.repr a j) • BH j := by
      have h1 := BH.linearCombination_repr a
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      exact h1.symm
    have haC : a ⊗ₜ[K] (1 : C) = ∑ j ∈ (BH.repr a).support, (algebraMap K C (BH.repr a j)) • BC j := by
      conv_lhs => rw [ha]
      rw [TensorProduct.sum_tmul]
      apply Finset.sum_congr rfl; intro j _
      rw [rightTensorBasis_apply, TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def]
      change (BH j) ⊗ₜ[K] (algebraMap K C (BH.repr a j) * 1) =
        ((1 : H) ⊗ₜ[K] algebraMap K C (BH.repr a j)) * (BH j ⊗ₜ[K] (1 : C))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have hrepr : BC.repr (a ⊗ₜ[K] (1 : C)) i = algebraMap K C (BH.repr a i) := by
      rw [haC, map_sum, _root_.sum_apply]
      simp only [map_smul, _root_.smul_apply, Module.Basis.repr_self, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hi : i ∈ (BH.repr a).support
      · rw [Finset.sum_ite_eq _ i]; simp [hi]
      · rw [Finset.sum_ite_eq _ i]; simp [hi, Finsupp.notMem_support_iff.mp hi]
    rw [hrepr, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply K C C', ← IsScalarTower.algebraMap_apply K E C']
  | add x y hx hy =>
    rw [map_add, map_add, map_add, _root_.add_apply, _root_.add_apply, map_add, hx, hy]

/-- If `(p, q)` in `H ⊗[K] E` (`q ≠ 0`) satisfies a monic homogeneous polynomial over `E`
and `H/K` is regular, then `p = (1 ⊗ₜ e₀) * q` for some `e₀ ∈ E`. -/
private theorem regular_sup_tensor_ratio {K H E : Type} [Field K] [CharZero K]
    [Field H] [Field E] [Algebra K H] [Algebra K E] [IsIntegrallyClosedIn K H]
    {p q : H ⊗[K] E} (hq : q ≠ 0) {mp : Polynomial E} (hmp_monic : mp.Monic)
    (hhom_zero : ∑ i ∈ Finset.range (mp.natDegree + 1),
      ((1 : H) ⊗ₜ[K] mp.coeff i) * p ^ i * q ^ (mp.natDegree - i) = 0) :
    ∃ e₀ : E, p = ((1 : H) ⊗ₜ[K] e₀) * q := by
  classical
  let d : ℕ := mp.natDegree
  let C := AlgebraicClosure K
  let C' := AlgebraicClosure E
  let embC : C →ₐ[K] C' := IsAlgClosed.lift
  let : Algebra C C' := embC.toRingHom.toAlgebra
  have : IsScalarTower K C C' := IsScalarTower.of_algebraMap_eq' embC.comp_algebraMap.symm
  have hHC_isField : IsField (H ⊗[K] C) := regular_tensor_algClosure_isField K H
  let : Field (H ⊗[K] C) := hHC_isField.toField
  let : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
  have hA_dom : IsDomain ((H ⊗[K] C) ⊗[C] C') :=
    tensor_fields_isDomain_of_isAlgClosed C (H ⊗[K] C) C'
  let ψ := embedRegularTensor K H E C C'
  have hψ_hom : ∑ i ∈ Finset.range (d + 1),
      ((1 : H ⊗[K] C) ⊗ₜ[C] algebraMap E C' (mp.coeff i)) *
        (ψ p) ^ i * (ψ q) ^ (d - i) = 0 := by
    have h1 := congrArg ψ hhom_zero
    rw [map_sum, map_zero] at h1
    rw [← h1]
    apply Finset.sum_congr rfl; intro i _
    rw [map_mul, map_mul, map_pow, map_pow, embedRegularTensor_tmul]
    rfl
  let mpC' : Polynomial C' := mp.map (algebraMap E C')
  have hmpC'_monic : mpC'.Monic := hmp_monic.map _
  have hmpC'_splits : mpC'.Splits := IsAlgClosed.splits mpC'
  obtain ⟨roots, hfac⟩ := Polynomial.splits_iff_exists_multiset.mp hmpC'_splits
  rw [hmpC'_monic.leadingCoeff, map_one, one_mul] at hfac
  have hroots_card : roots.card = d := by
    have h1 := congrArg Polynomial.natDegree hfac
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E C').injective] at h1
    have h2 : ∀ T : Multiset C', (T.map fun r => Polynomial.X - Polynomial.C r).prod.natDegree = T.card := by
      intro T; induction T using Multiset.induction_on with
      | empty => simp
      | cons r rs ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        have hmon : (rs.map fun s => Polynomial.X - Polynomial.C s).prod.Monic :=
          Polynomial.monic_multiset_prod_of_monic rs (fun s => Polynomial.X - Polynomial.C s)
            (fun s _ => Polynomial.monic_X_sub_C s)
        rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hmon.ne_zero,
          Polynomial.natDegree_X_sub_C, ih]; omega
    exact (h2 roots).symm.trans h1.symm
  let algC' : Algebra C' ((H ⊗[K] C) ⊗[C] C') :=
    RingHom.toAlgebra
      { toFun := fun r => (1 : H ⊗[K] C) ⊗ₜ[C] r
        map_one' := rfl
        map_mul' := fun x y => by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        map_zero' := TensorProduct.tmul_zero _ _
        map_add' := fun x y => TensorProduct.tmul_add _ _ _ }
  have hprod_zero : (roots.map fun r => ψ p - ((1 : H ⊗[K] C) ⊗ₜ[C] r) * ψ q).prod = 0 := by
    have hhe := @hom_eval_multiset_prod C' ((H ⊗[K] C) ⊗[C] C') _ _ algC' roots (ψ p) (ψ q)
    change ∑ i ∈ Finset.range (roots.card + 1),
        ((1 : H ⊗[K] C) ⊗ₜ[C] (roots.map fun r => Polynomial.X - Polynomial.C r).prod.coeff i) *
          (ψ p) ^ i * (ψ q) ^ (roots.card - i) =
        (roots.map fun r => ψ p - ((1 : H ⊗[K] C) ⊗ₜ[C] r) * ψ q).prod at hhe
    rw [← hhe, hroots_card, ← hψ_hom]
    apply Finset.sum_congr rfl; intro i _
    have hc : (roots.map fun r => Polynomial.X - Polynomial.C r).prod.coeff i =
        algebraMap E C' (mp.coeff i) := by
      rw [← hfac, Polynomial.coeff_map]
    rw [hc]
  obtain ⟨α, _, hα0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_zero)
  have hψ_rel : ψ p = ((1 : H ⊗[K] C) ⊗ₜ[C] α) * ψ q := sub_eq_zero.mp hα0
  let BH := Module.Basis.ofVectorSpace K H
  let BC := rightTensorBasis K H C
  have hcoord_mulα : ∀ (y : (H ⊗[K] C) ⊗[C] C') (i : Module.Basis.ofVectorSpaceIndex K H),
      tensorCoordLeft BC (((1 : H ⊗[K] C) ⊗ₜ[C] α) * y) i = α * tensorCoordLeft BC y i := by
    intro y i
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorCoordLeft_tmul, tensorCoordLeft_tmul,
        Algebra.smul_def, Algebra.smul_def]
      ring
    | add x y hx hy => rw [mul_add, map_add, map_add, _root_.add_apply, _root_.add_apply, hx, hy, mul_add]
  have hcoord_eq : ∀ i, algebraMap E C' (tensorCoordLeft BH p i) =
      α * algebraMap E C' (tensorCoordLeft BH q i) := by
    intro i
    have h1 := congrArg (fun y => tensorCoordLeft BC y i) hψ_rel
    rw [embedRegularTensor_coordLeft K H E C C' p i, hcoord_mulα (ψ q) i,
      embedRegularTensor_coordLeft K H E C C' q i] at h1
    exact h1
  have hq_coord_ne : tensorCoordLeft BH q ≠ 0 := fun h0 =>
    hq ((tensorCoordLeft BH).injective (h0.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hq_coord_ne
  let e₀ : E := tensorCoordLeft BH p i₀ / tensorCoordLeft BH q i₀
  have hα_eq : α = algebraMap E C' e₀ := by
    have h1 := hcoord_eq i₀
    have hq0C' : algebraMap E C' (tensorCoordLeft BH q i₀) ≠ 0 :=
      (map_ne_zero_iff (algebraMap E C') (algebraMap E C').injective).mpr hi₀
    rw [map_div₀]
    exact (eq_div_iff hq0C').mpr h1.symm
  refine ⟨e₀, ?_⟩
  apply (tensorCoordLeft BH).injective
  ext i
  have hci : tensorCoordLeft BH p i = e₀ * tensorCoordLeft BH q i := by
    apply (algebraMap E C').injective
    rw [map_mul, ← hα_eq, hcoord_eq i]
  have hmul_coord : ∀ y : H ⊗[K] E,
      tensorCoordLeft BH (((1 : H) ⊗ₜ[K] e₀) * y) i = e₀ * tensorCoordLeft BH y i := by
    intro y; induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorCoordLeft_tmul, tensorCoordLeft_tmul,
        Algebra.smul_def, Algebra.smul_def]; ring
    | add x y hx hy => rw [mul_add, map_add, map_add, _root_.add_apply, _root_.add_apply, hx, hy, mul_add]
  rw [hmul_coord q, hci]

/-- Abstract core of `FreeOver.regular_sup`: if `CharZero K`, `H/K` is regular, and `H` is
linearly disjoint from `E` over `K` inside `M`, then every `z ∈ H ⊔ E` algebraic over `E`
already lies in `E`. -/
private theorem regular_sup_abstract {K M : Type} [Field K] [CharZero K] [Field M] [Algebra K M]
    {H E : IntermediateField K M} [IsIntegrallyClosedIn K H] (hld : H.LinearDisjoint E)
    {z : M} (hz : z ∈ (H ⊔ E : IntermediateField K M)) (hz_alg : IsAlgebraic E z) :
    z ∈ E := by
  classical
  have hz_int : IsIntegral E z := hz_alg.isIntegral
  obtain ⟨p, q, hq, hz_eq⟩ := exists_tensor_div_of_mem_sup hld hz
  let mul : H ⊗[K] E →ₐ[K] M :=
    Algebra.TensorProduct.lift H.val E.val (fun _ _ => Commute.all _ _)
  have hmul_inj : Function.Injective mul := linearDisjoint_lift_injective hld
  have hmul_q : mul q ≠ 0 := fun h0 => hq (hmul_inj (h0.trans (map_zero mul).symm))
  change z = mul p / mul q at hz_eq
  let mp : Polynomial E := minpoly E z
  have hmp_monic : mp.Monic := minpoly.monic hz_int
  let d : ℕ := mp.natDegree
  have hhom_zero : ∑ i ∈ Finset.range (d + 1),
      ((1 : H) ⊗ₜ[K] mp.coeff i) * p ^ i * q ^ (d - i) = 0 := by
    apply hmul_inj
    rw [map_sum, map_zero]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        mul (((1 : H) ⊗ₜ[K] mp.coeff i) * p ^ i * q ^ (d - i)) =
        (mul q) ^ d * ((mp.coeff i : M) * z ^ i) := by
      intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      change mul.toRingHom (((1 : H) ⊗ₜ[K] mp.coeff i) * p ^ i * q ^ (d - i)) = _
      rw [map_mul, map_mul, map_pow, map_pow]
      change mul ((1 : H) ⊗ₜ[K] mp.coeff i) * (mul p) ^ i * (mul q) ^ (d - i) = _
      rw [Algebra.TensorProduct.lift_tmul]
      change (1 : M) * (mp.coeff i : M) * (mul p) ^ i * (mul q) ^ (d - i) =
        (mul q) ^ d * ((mp.coeff i : M) * z ^ i)
      rw [one_mul, hz_eq, div_pow]
      have hpow : (mul q) ^ d = (mul q) ^ i * (mul q) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [hpow]
      field_simp [hmul_q]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have heval : ∑ i ∈ Finset.range (d + 1), (mp.coeff i : M) * z ^ i = 0 := by
      have h1 : Polynomial.aeval z mp = 0 := minpoly.aeval E z
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h1
      exact h1
    rw [heval, mul_zero]
  obtain ⟨e₀, hp_eq_q⟩ := regular_sup_tensor_ratio hq hmp_monic hhom_zero
  have hz_e₀ : z = (e₀ : M) := by
    have h1 := congrArg mul hp_eq_q
    rw [map_mul, Algebra.TensorProduct.lift_tmul] at h1
    change mul p = (1 : M) * (e₀ : M) * mul q at h1
    rw [one_mul] at h1
    rw [hz_eq, h1, mul_div_cancel_right₀ _ hmul_q]
  rw [hz_e₀]
  exact e₀.2

end FreeOverHelpers

section FreeOverDefs

variable {M : Type} [Field M] [CharZero M]

private theorem subfieldCharZeroF (S : Subfield M) : CharZero ↥S :=
  ⟨fun _ _ h => by exact_mod_cast congrArg Subtype.val h⟩

/-- `H` is freely adjoined to `E` over `K` inside `M`: `K ≤ H`, `K ≤ E`, `H/K` is regular
(relatively algebraically closed), and `H` is linearly disjoint from `E` over `K`. -/
structure FreeOver (K H E : Subfield M) : Prop where
  hKH : K ≤ H
  hKE : K ≤ E
  hreg :
    let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
    ∀ x : M, x ∈ H → IsAlgebraic (↥K) x → x ∈ K
  hld :
    let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
    (subfieldToIF hKH).LinearDisjoint (subfieldToIF hKE)

omit [CharZero M] in
private theorem isIntegrallyClosedIn_of_reg {K H : Subfield M} (hKH : K ≤ H)
    (hreg : let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
      ∀ x : M, x ∈ H → IsAlgebraic (↥K) x → x ∈ K) :
    let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
    IsIntegrallyClosedIn (↥K) (subfieldToIF hKH) := by
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap (↥K) (subfieldToIF hKH)).injective, ?_⟩
  intro x hx
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  have hp_M : Polynomial.aeval (x : M) p = 0 := by
    have h1 := congrArg (subfieldToIF hKH).val.toRingHom hp_eval
    rw [Polynomial.hom_eval₂, map_zero] at h1
    exact h1
  have hxK : (x : M) ∈ K := hreg (x : M) x.2 ⟨p, hp_monic.ne_zero, hp_M⟩
  exact ⟨⟨(x : M), hxK⟩, Subtype.ext rfl⟩

/-- `FreeOver K H E` implies `PreservesSquares E (H ⊔ E)`. -/
theorem FreeOver.preservesSquares {K H E : Subfield M} (h : FreeOver K H E) :
    PreservesSquares E (H ⊔ E) := by
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  let _ : CharZero (↥K) := subfieldCharZeroF K
  let HK : IntermediateField (↥K) M := subfieldToIF h.hKH
  let EK : IntermediateField (↥K) M := subfieldToIF h.hKE
  have _ : IsIntegrallyClosedIn (↥K) HK := isIntegrallyClosedIn_of_reg h.hKH h.hreg
  have hpres := regular_preserves_squares_of_linearDisjoint h.hld
  refine ⟨le_sup_right, fun w hw hw2 => ?_⟩
  have hsup : H ⊔ E ≤ (HK ⊔ EK).toSubfield :=
    sup_le (fun y hy => le_sup_left (a := HK) (b := EK) hy)
      (fun y hy => le_sup_right (a := HK) (b := EK) hy)
  exact hpres.2 w (hsup hw) hw2

/-- `FreeOver K H E` implies square-class descent (`lem:free`, §13.1): if `a ∈ Hˣ`, `b ∈ Eˣ`,
`w ∈ H ⊔ E`, and `w^2 = a * b`, then `a` and `b` share a common square class `c ∈ Kˣ`. -/
theorem FreeOver.free_descent {K H E : Subfield M} (h : FreeOver K H E)
    {a b w : M} (haH : a ∈ H) (ha0 : a ≠ 0) (hbE : b ∈ E) (hb0 : b ≠ 0)
    (hw : w ∈ H ⊔ E) (heq : w ^ 2 = a * b) :
    ∃ c ∈ K, c ≠ 0 ∧ SqEq H a c ∧ SqEq E b c := by
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  let _ : CharZero (↥K) := subfieldCharZeroF K
  let HK : IntermediateField (↥K) M := subfieldToIF h.hKH
  let EK : IntermediateField (↥K) M := subfieldToIF h.hKE
  have _ : IsIntegrallyClosedIn (↥K) HK := isIntegrallyClosedIn_of_reg h.hKH h.hreg
  have hsup : H ⊔ E ≤ (HK ⊔ EK).toSubfield :=
    sup_le (fun y hy => le_sup_left (a := HK) (b := EK) hy)
      (fun y hy => le_sup_right (a := HK) (b := EK) hy)
  obtain ⟨c, hc0, ⟨z, hzH, ha_eq⟩, ⟨t, htE, hb_eq⟩⟩ :=
    _root_.Ivrii.Formal.free_descent h.hld haH ha0 hbE hb0 (hsup hw) heq
  have ha_eq' : a = (c : M) * z ^ 2 := ha_eq
  have hb_eq' : b = (c : M) * t ^ 2 := hb_eq
  have hcM : (c : M) ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
  have hz0 : z ≠ 0 := fun h0 => ha0 (by rw [ha_eq', h0]; ring)
  have ht0 : t ≠ 0 := fun h0 => hb0 (by rw [hb_eq', h0]; ring)
  exact ⟨(c : M), c.2, hcM, ⟨z, hzH, hz0, by rw [ha_eq']; ring⟩, ⟨t, htE, ht0, by rw [hb_eq']; ring⟩⟩

omit [CharZero M] in
/-- Shrinking the right-hand field preserves `FreeOver`. -/
theorem FreeOver.mono_right {K H E E' : Subfield M} (h : FreeOver K H E')
    (hKE : K ≤ E) (hEE' : E ≤ E') : FreeOver K H E := by
  classical
  refine ⟨h.hKH, hKE, h.hreg, ?_⟩
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  let HK : IntermediateField (↥K) M := subfieldToIF h.hKH
  let EK : IntermediateField (↥K) M := subfieldToIF hKE
  let BH := Module.Basis.ofVectorSpace (↥K) HK
  apply IntermediateField.LinearDisjoint.of_basis_left BH
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hsum' : ∑ j ∈ s, (g j : M) * (BH j : M) = 0 := by
    have h1 := hsum
    change ∑ j ∈ s, (g j : M) * (BH j : M) = 0 at h1
    exact h1
  have hres := linearDisjoint_basis_ind h.hld BH (f := fun j => ⟨(g j : M), hEE' (g j).2⟩) hsum' i hi
  exact Subtype.ext (congrArg (Subtype.val : ↥(subfieldToIF h.hKE) → M) hres)

/-- If `FreeOver K H E`, then `H ⊔ E` is regular (relatively algebraically closed) over `E`. -/
theorem FreeOver.regular_sup {K H E : Subfield M} (h : FreeOver K H E) :
    let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
    ∀ z : M, z ∈ H ⊔ E → IsAlgebraic (↥E) z → z ∈ E := by
  intro _ z hz_sup hz_alg
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  let _ : CharZero (↥K) := subfieldCharZeroF K
  let HK : IntermediateField (↥K) M := subfieldToIF h.hKH
  let EK : IntermediateField (↥K) M := subfieldToIF h.hKE
  have _ : IsIntegrallyClosedIn (↥K) HK := isIntegrallyClosedIn_of_reg h.hKH h.hreg
  have hsup : H ⊔ E ≤ (HK ⊔ EK).toSubfield :=
    sup_le (fun y hy => le_sup_left (a := HK) (b := EK) hy)
      (fun y hy => le_sup_right (a := HK) (b := EK) hy)
  exact regular_sup_abstract h.hld (hsup hz_sup) hz_alg

/-- Base-extending `E` by ANY algebraic extension `E' / E` preserves `FreeOver K H E'`. -/
theorem FreeOver.algebraic_ext {K H E E' : Subfield M} (h : FreeOver K H E)
    (hEE' : E ≤ E')
    (halg : let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
      ∀ x : M, x ∈ E' → IsAlgebraic (↥E) x) :
    FreeOver K H E' := by
  classical
  refine ⟨h.hKH, h.hKE.trans hEE', h.hreg, ?_⟩
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  let _ : CharZero (↥K) := subfieldCharZeroF K
  let HK : IntermediateField (↥K) M := subfieldToIF h.hKH
  let BH := Module.Basis.ofVectorSpace (↥K) HK
  apply IntermediateField.LinearDisjoint.of_basis_left BH
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let _ : CharZero (↥E) := subfieldCharZeroF E
  let HE_E : IntermediateField (↥E) M := subfieldToIF (le_sup_right : E ≤ H ⊔ E)
  have _ : IsIntegrallyClosedIn (↥E) HE_E :=
    isIntegrallyClosedIn_of_reg (le_sup_right : E ≤ H ⊔ E) (fun x hx hxalg => h.regular_sup x hx hxalg)
  let F : IntermediateField (↥E) M :=
    IntermediateField.adjoin (↥E) ((s.image fun j => (g j : M)) : Set M)
  have _ : FiniteDimensional (↥E) F := by
    apply IntermediateField.finiteDimensional_adjoin
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact (halg (g j : M) (g j).2).isIntegral
  have hld_F : F.LinearDisjoint HE_E := finite_disjoint F HE_E
  let BF := Module.finBasis (↥E) F
  have hgF : ∀ j ∈ s, (g j : M) ∈ F := fun j hj =>
    IntermediateField.subset_adjoin (↥E) _ (Finset.mem_image_of_mem _ hj)
  let c : Module.Basis.ofVectorSpaceIndex (↥K) HK → Fin (Module.finrank (↥E) F) → ↥E :=
    fun j k => if hj : j ∈ s then BF.repr ⟨(g j : M), hgF j hj⟩ k else 0
  have hg_repr : ∀ j ∈ s, (g j : M) = ∑ k, (c j k : M) * (BF k : M) := by
    intro j hj
    have hrepr := congrArg (Subtype.val : F → M) (BF.sum_repr ⟨(g j : M), hgF j hj⟩).symm
    rw [AddSubmonoidClass.coe_finsetSum] at hrepr
    rw [hrepr]
    apply Finset.sum_congr rfl; intro k _
    simp only [c, hj, ↓reduceDIte]; rfl
  have hsum_val : ∑ j ∈ s, (g j : M) * (BH j : M) = 0 := by
    have h1 := hsum
    change ∑ j ∈ s, (g j : M) * (BH j : M) = 0 at h1
    exact h1
  let coeffHE : Fin (Module.finrank (↥E) F) → HE_E := fun k =>
    ⟨∑ j ∈ s, (c j k : M) * (BH j : M),
      (H ⊔ E).sum_mem fun j _ => (H ⊔ E).mul_mem (le_sup_right (a := H) (b := E) (c j k).2)
        (le_sup_left (a := H) (b := E) (BH j).2)⟩
  have hsum_swap : ∑ k ∈ Finset.univ, (coeffHE k : M) * (BF k : M) = 0 := by
    calc ∑ k ∈ Finset.univ, (coeffHE k : M) * (BF k : M)
        = ∑ k, ∑ j ∈ s, ((c j k : M) * (BF k : M)) * (BH j : M) := by
          apply Finset.sum_congr rfl; intro k _
          change (∑ j ∈ s, (c j k : M) * (BH j : M)) * (BF k : M) = _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ j ∈ s, (∑ k, (c j k : M) * (BF k : M)) * (BH j : M) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
      _ = ∑ j ∈ s, (g j : M) * (BH j : M) :=
          Finset.sum_congr rfl fun j hj => by rw [← hg_repr j hj]
      _ = 0 := hsum_val
  have hcoeff0 : ∀ k, ∑ j ∈ s, (c j k : M) * (BH j : M) = 0 := fun k =>
    congrArg (Subtype.val : HE_E → M) (linearDisjoint_basis_ind hld_F BF hsum_swap k (Finset.mem_univ k))
  have hci0 : ∀ k, c i k = 0 := fun k =>
    Subtype.ext (congrArg Subtype.val
      (linearDisjoint_basis_ind h.hld BH (f := fun j => ⟨(c j k : M), (c j k).2⟩) (hcoeff0 k) i hi))
  apply Subtype.ext
  rw [hg_repr i hi]
  simp [hci0]

end FreeOverDefs

end Ivrii.Formal
