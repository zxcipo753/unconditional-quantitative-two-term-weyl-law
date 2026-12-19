module
public import TwoTermWeylLawLean.R9Ivrii.DisjointTensors
public import TwoTermWeylLawLean.R9Ivrii.Descent
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## Square-class descent on a free incidence (§13.1, Lemma `lem:free`)

Proves:
1. Nullstellensatz point existence for finitely generated domains over an
   algebraically closed field;
2. `F₁ ⊗[C] F₂` is a domain for any two fields over an algebraically closed field `C`;
3. `H ⊗[K] E` is a domain whenever `CharZero K` and `H/K` is regular (`IsIntegrallyClosedIn K H`);
4. Regular linearly disjoint extensions preserve squares;
5. Lemma `lem:free`: if `H/K` is regular, `H` and `E` are linearly disjoint over `K`,
   and `a ∈ Hˣ`, `b ∈ Eˣ` satisfy `a * b = w^2` in `H ⊔ E`, then `[a]` and `[b]`
   descend to a common square class `c ∈ Kˣ`. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace Ivrii.Formal

section LinearAlgebraHelpers

private theorem algHom_map_one {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) : f 1 = 1 :=
  f.map_one'

private theorem algHom_map_mul {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x y : A) : f (x * y) = f x * f y :=
  f.map_mul' x y

private theorem algHom_map_add {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x y : A) : f (x + y) = f x + f y :=
  f.map_add' x y

private theorem algHom_map_zero {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) : f 0 = 0 :=
  f.map_zero'

/-- Over a field `K`, tensoring an injective `K`-linear map on the left with any `K`-module
is injective. -/
theorem lTensor_injective_of_field {K H E E' : Type*} [Field K] [AddCommMonoid H]
    [Module K H] [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
    {f : E →ₗ[K] E'} (hf : Function.Injective f) :
    Function.Injective (f.lTensor H) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have h1 := congrArg (g.lTensor H) hxy
  simp only [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hg, LinearMap.lTensor_id,
    LinearMap.id_apply] at h1
  exact h1

/-- Over a field `K`, tensoring an injective `K`-linear map on the right with any `K`-module
is injective. -/
theorem rTensor_injective_of_field {K H H' E : Type*} [Field K] [AddCommGroup H]
    [Module K H] [AddCommGroup H'] [Module K H'] [AddCommGroup E] [Module K E]
    {f : H →ₗ[K] H'} (hf : Function.Injective f) :
    Function.Injective (f.rTensor E) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have h1 := congrArg (g.rTensor E) hxy
  simp only [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hg, LinearMap.rTensor_id,
    LinearMap.id_apply] at h1
  exact h1

/-- Decompose any tensor in `M ⊗[K] V` along a `K`-basis `B` of `V`. -/
def tensorCoord {K M V ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] (B : Module.Basis ι K V) :
    M ⊗[K] V ≃ₗ[K] (ι →₀ M) := by
  classical
  exact ((TensorProduct.congr (LinearEquiv.refl K M) B.repr).trans
    (TensorProduct.finsuppRight K K M K ι)).trans
    (Finsupp.mapRange.linearEquiv (TensorProduct.rid K M))

theorem tensorCoord_tmul {K M V ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] (B : Module.Basis ι K V) (m : M) (v : V) (i : ι) :
    tensorCoord B (m ⊗ₜ[K] v) i = B.repr v i • m := by
  classical
  simp only [tensorCoord, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply]
  have h1 : TensorProduct.finsuppRight K K M K ι (m ⊗ₜ[K] B.repr v) i = m ⊗ₜ[K] B.repr v i := by
    rw [TensorProduct.finsuppRight_apply_tmul, Finsupp.sum_apply]
    rw [Finsupp.sum_eq_single (a := i)]
    · exact Finsupp.single_eq_same
    · intro a _ ha; exact Finsupp.single_eq_of_ne (Ne.symm ha)
    · simp
  rw [h1, TensorProduct.rid_tmul]

theorem tensor_eq_sum_coord {K M V ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] (B : Module.Basis ι K V) (z : M ⊗[K] V) :
    z = ∑ i ∈ (tensorCoord B z).support, (tensorCoord B z i) ⊗ₜ[K] B i := by
  classical
  apply (tensorCoord B).injective
  ext j
  rw [map_sum, _root_.sum_apply]
  have hterm : ∀ i, tensorCoord B ((tensorCoord B z i) ⊗ₜ[K] B i) j =
      if i = j then tensorCoord B z i else 0 := by
    intro i
    rw [tensorCoord_tmul, B.repr_self]
    by_cases h : i = j
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]
  simp only [hterm, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact Finsupp.notMem_support_iff.mp hj

/-- Decompose any tensor in `V ⊗[K] M` along a `K`-basis `B` of `V`. -/
def tensorCoordLeft {K V M ι : Type*} [Field K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid M] [Module K M] (B : Module.Basis ι K V) :
    V ⊗[K] M ≃ₗ[K] (ι →₀ M) := by
  classical
  exact ((TensorProduct.congr B.repr (LinearEquiv.refl K M)).trans
    (TensorProduct.finsuppLeft K K K M ι)).trans
    (Finsupp.mapRange.linearEquiv (TensorProduct.lid K M))

theorem tensorCoordLeft_tmul {K V M ι : Type*} [Field K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid M] [Module K M] (B : Module.Basis ι K V) (v : V) (m : M) (i : ι) :
    tensorCoordLeft B (v ⊗ₜ[K] m) i = B.repr v i • m := by
  classical
  simp only [tensorCoordLeft, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
    TensorProduct.finsuppLeft_apply_tmul_apply, TensorProduct.lid_tmul]

theorem tensor_eq_sum_coordLeft {K V M ι : Type*} [Field K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid M] [Module K M] (B : Module.Basis ι K V) (z : V ⊗[K] M) :
    z = ∑ i ∈ (tensorCoordLeft B z).support, B i ⊗ₜ[K] (tensorCoordLeft B z i) := by
  classical
  apply (tensorCoordLeft B).injective
  ext j
  rw [map_sum, _root_.sum_apply]
  have hterm : ∀ i, tensorCoordLeft B (B i ⊗ₜ[K] (tensorCoordLeft B z i)) j =
      if i = j then tensorCoordLeft B z i else 0 := by
    intro i
    rw [tensorCoordLeft_tmul, B.repr_self]
    by_cases h : i = j
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]
  simp only [hterm, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact Finsupp.notMem_support_iff.mp hj

theorem eval_sum_basis_ne_zero {C V ι : Type*} [Field C] [AddCommMonoid V] [Module C V]
    (B : Module.Basis ι C V) {s : Finset ι} {c : ι → C} {i₀ : ι}
    (hi0 : i₀ ∈ s) (hc0 : c i₀ ≠ 0) :
    ∑ i ∈ s, c i • B i ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (fun v => B.repr v i₀) h0
  rw [map_sum, _root_.sum_apply, map_zero, _root_.zero_apply] at h1
  have hterm : ∀ i, B.repr (c i • B i) i₀ = if i = i₀ then c i else 0 := by
    intro i
    rw [map_smul, B.repr_self, _root_.smul_apply, smul_eq_mul]
    by_cases h : i = i₀
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]
  simp only [hterm, Finset.sum_ite_eq', hi0, ↓reduceIte] at h1
  exact hc0 h1

/-- Injectivity of multiplication `H ⊗[K] E → M` from `H.LinearDisjoint E`. -/
theorem linearDisjoint_lift_injective {K M : Type*} [Field K] [Field M] [Algebra K M]
    {H E : IntermediateField K M} (hld : H.LinearDisjoint E) :
    Function.Injective (Algebra.TensorProduct.lift H.val E.val (fun _ _ => Commute.all _ _)) := by
  let mul := Algebra.TensorProduct.lift H.val E.val (fun _ _ => Commute.all _ _)
  intro x y hxy
  have h0 : mul (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  suffices hker : ∀ z, mul z = 0 → z = 0 from sub_eq_zero.mp (hker _ h0)
  intro z hz
  let B := Module.Basis.ofVectorSpace K E
  have hli : LinearIndependent H (fun i => (B i : M)) :=
    hld.linearIndependent_right B.linearIndependent
  have hsum : mul z = ∑ i ∈ (tensorCoord B z).support, (tensorCoord B z i) • (B i : M) := by
    conv_lhs => rw [tensor_eq_sum_coord B z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [mul]
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  rw [hsum] at hz
  apply (tensorCoord B).injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  change tensorCoord B z i = 0
  by_cases hi : i ∈ (tensorCoord B z).support
  · exact linearIndependent_iff'.mp hli (tensorCoord B z).support (tensorCoord B z) hz i hi
  · exact Finsupp.notMem_support_iff.mp hi

end LinearAlgebraHelpers

section NullstellensatzDomain

/-- Nullstellensatz point existence: a nonzero element of a finitely generated domain
over an algebraically closed field `C` is nonvanishing under some `C`-algebra map to `C`. -/
theorem exists_algHom_ne_zero_of_isAlgClosed {C R : Type*} [Field C] [IsAlgClosed C]
    [CommRing R] [IsDomain R] [Algebra C R] [Algebra.FiniteType C R]
    {x : R} (hx : x ≠ 0) :
    ∃ φ : R →ₐ[C] C, φ x ≠ 0 := by
  let S := Localization.Away x
  have h0 : (0 : R) ∉ Submonoid.powers x := by
    rintro ⟨n, hn⟩
    exact pow_ne_zero n hx hn
  have : Nontrivial S := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    have h2 : (algebraMap R S) 1 = (algebraMap R S) 0 := by simpa using h10
    obtain ⟨⟨c, hc⟩, hc0⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) S).mp h2
    simp only [mul_one, mul_zero] at hc0
    exact h0 (hc0 ▸ hc)
  have : Algebra.FiniteType R S := by
    let s : Finset S := {IsLocalization.Away.invSelf (S := S) x}
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨⟨r, ⟨p, n, hn⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers x) y
    have h1 : y * (algebraMap R S x) ^ n = algebraMap R S r := by
      simpa [← hn, map_pow] using hy
    have hy' : y = algebraMap R S r * (IsLocalization.Away.invSelf (S := S) x) ^ n := by
      calc y = y * (algebraMap R S x * IsLocalization.Away.invSelf (S := S) x) ^ n := by
              rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
        _ = (y * (algebraMap R S x) ^ n) * (IsLocalization.Away.invSelf (S := S) x) ^ n := by
              rw [mul_pow]; ring
        _ = algebraMap R S r * (IsLocalization.Away.invSelf (S := S) x) ^ n := by rw [h1]
    rw [hy']
    have h1m : algebraMap R S r ∈ Algebra.adjoin R (s : Set S) :=
      Subalgebra.algebraMap_mem _ r
    have h2m : IsLocalization.Away.invSelf (S := S) x ∈ Algebra.adjoin R (s : Set S) :=
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
    exact Subalgebra.mul_mem _ h1m (Subalgebra.pow_mem _ h2m n)
  have : Algebra.FiniteType C S :=
    Algebra.FiniteType.trans (R := C) (S := R) (A := S) inferInstance inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType C (S ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C m) Ideal.Quotient.mk_surjective
  have : Module.Finite C (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing C (S ⧸ m)
  have : Algebra.IsAlgebraic C (S ⧸ m) := Algebra.IsAlgebraic.of_finite C (S ⧸ m)
  let ψ : (S ⧸ m) →ₐ[C] C := IsAlgClosed.lift
  let φ : R →ₐ[C] C := ψ.comp ((Ideal.Quotient.mkₐ C m).comp (IsScalarTower.toAlgHom C R S))
  refine ⟨φ, ?_⟩
  have hu : IsUnit (algebraMap R S x) := IsLocalization.Away.algebraMap_isUnit x
  have hu' : IsUnit (φ x) := hu.map (ψ.comp (Ideal.Quotient.mkₐ C m))
  exact hu'.ne_zero

/-- The tensor product of two fields over an algebraically closed field is a domain. -/
theorem tensor_fields_isDomain_of_isAlgClosed (C F₁ F₂ : Type*) [Field C] [IsAlgClosed C]
    [Field F₁] [Field F₂] [Algebra C F₁] [Algebra C F₂] :
    IsDomain (F₁ ⊗[C] F₂) := by
  classical
  have : Nontrivial (F₁ ⊗[C] F₂) := by
    let B := Module.Basis.ofVectorSpace C F₂
    have h1 : (1 : F₁) ⊗ₜ[C] (1 : F₂) ≠ 0 := by
      intro h0
      have hc := congrArg (tensorCoord B) h0
      rw [map_zero] at hc
      have hrepr : B.repr 1 ≠ 0 := fun hr =>
        one_ne_zero (B.repr.injective (hr.trans (map_zero _).symm))
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
      have hci := congrFun (congrArg DFunLike.coe hc) i
      rw [tensorCoord_tmul, FunLike.coe_zero, Pi.zero_apply, Algebra.smul_def, mul_one] at hci
      exact hi ((map_eq_zero_iff (algebraMap C F₁) (algebraMap C F₁).injective).mp hci)
    exact nontrivial_of_ne _ _ h1
  have : NoZeroDivisors (F₁ ⊗[C] F₂) := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨ha, hb⟩ := hne
    let B := Module.Basis.ofVectorSpace C F₂
    have ha' : tensorCoord B a ≠ 0 := fun h => ha ((tensorCoord B).injective (h.trans (map_zero _).symm))
    have hb' : tensorCoord B b ≠ 0 := fun h => hb ((tensorCoord B).injective (h.trans (map_zero _).symm))
    obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp ha'
    obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp hb'
    have hi₀_supp : i₀ ∈ (tensorCoord B a).support := Finsupp.mem_support_iff.mpr hi₀
    have hj₀_supp : j₀ ∈ (tensorCoord B b).support := Finsupp.mem_support_iff.mpr hj₀
    let s : Finset F₁ :=
      (tensorCoord B a).support.image (tensorCoord B a) ∪
      (tensorCoord B b).support.image (tensorCoord B b)
    let R₁ : Subalgebra C F₁ := Algebra.adjoin C (s : Set F₁)
    have : Algebra.FiniteType C R₁ := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
    have ha_mem : ∀ i ∈ (tensorCoord B a).support, tensorCoord B a i ∈ R₁ := fun i hi =>
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
    have hb_mem : ∀ j ∈ (tensorCoord B b).support, tensorCoord B b j ∈ R₁ := fun j hj =>
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))
    let x₀ : R₁ := ⟨tensorCoord B a i₀ * tensorCoord B b j₀,
      R₁.mul_mem (ha_mem i₀ hi₀_supp) (hb_mem j₀ hj₀_supp)⟩
    have hx₀ : x₀ ≠ 0 := fun h0 => mul_ne_zero hi₀ hj₀ (congrArg Subtype.val h0)
    obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isAlgClosed (C := C) hx₀
    have hφa : φ ⟨tensorCoord B a i₀, ha_mem i₀ hi₀_supp⟩ ≠ 0 := fun h0 =>
      hφ (by
        have : x₀ = ⟨tensorCoord B a i₀, ha_mem i₀ hi₀_supp⟩ *
                    ⟨tensorCoord B b j₀, hb_mem j₀ hj₀_supp⟩ := rfl
        rw [this, map_mul, h0, zero_mul])
    have hφb : φ ⟨tensorCoord B b j₀, hb_mem j₀ hj₀_supp⟩ ≠ 0 := fun h0 =>
      hφ (by
        have : x₀ = ⟨tensorCoord B a i₀, ha_mem i₀ hi₀_supp⟩ *
                    ⟨tensorCoord B b j₀, hb_mem j₀ hj₀_supp⟩ := rfl
        rw [this, map_mul, h0, mul_zero])
    let aR : R₁ ⊗[C] F₂ :=
      ∑ i ∈ (tensorCoord B a).support.attach,
        (⟨tensorCoord B a i.1, ha_mem i.1 i.2⟩ : R₁) ⊗ₜ[C] B i.1
    let bR : R₁ ⊗[C] F₂ :=
      ∑ j ∈ (tensorCoord B b).support.attach,
        (⟨tensorCoord B b j.1, hb_mem j.1 j.2⟩ : R₁) ⊗ₜ[C] B j.1
    let incl : R₁ ⊗[C] F₂ →ₐ[C] F₁ ⊗[C] F₂ :=
      Algebra.TensorProduct.map R₁.val (AlgHom.id C F₂)
    have hincl_inj : Function.Injective incl :=
      rTensor_injective_of_field (f := R₁.val.toLinearMap) Subtype.val_injective
    have ha_eq : incl aR = a := by
      rw [tensor_eq_sum_coord B a]
      simp only [aR, map_sum, incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Subalgebra.coe_val]
      exact Finset.sum_attach _ (fun i => tensorCoord B a i ⊗ₜ[C] B i)
    have hb_eq : incl bR = b := by
      rw [tensor_eq_sum_coord B b]
      simp only [bR, map_sum, incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Subalgebra.coe_val]
      exact Finset.sum_attach _ (fun j => tensorCoord B b j ⊗ₜ[C] B j)
    have habR : aR * bR = 0 := hincl_inj (by rw [map_mul, ha_eq, hb_eq, hab, map_zero])
    let ev : R₁ ⊗[C] F₂ →ₐ[C] F₂ :=
      Algebra.TensorProduct.lift ((Algebra.ofId C F₂).comp φ) (AlgHom.id C F₂) (fun _ _ => Commute.all _ _)
    have hev_prod : ev aR * ev bR = 0 := by rw [← map_mul, habR, map_zero]
    have hev_a : ev aR ≠ 0 := by
      have hsum : ev aR = ∑ i ∈ (tensorCoord B a).support,
          (if hi : i ∈ (tensorCoord B a).support then φ ⟨tensorCoord B a i, ha_mem i hi⟩ else 0) • B i := by
        simp only [aR, map_sum, ev, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
          AlgHom.id_apply, Algebra.ofId_apply, Algebra.smul_def]
        rw [← Finset.sum_attach (tensorCoord B a).support
          (fun i => algebraMap C F₂ (if hi : i ∈ (tensorCoord B a).support then
            φ ⟨tensorCoord B a i, ha_mem i hi⟩ else 0) * B i)]
        apply Finset.sum_congr rfl
        intro i _
        simp [i.2]
      rw [hsum]
      apply eval_sum_basis_ne_zero B hi₀_supp
      simpa [hi₀_supp] using hφa
    have hev_b : ev bR ≠ 0 := by
      have hsum : ev bR = ∑ j ∈ (tensorCoord B b).support,
          (if hj : j ∈ (tensorCoord B b).support then φ ⟨tensorCoord B b j, hb_mem j hj⟩ else 0) • B j := by
        simp only [bR, map_sum, ev, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
          AlgHom.id_apply, Algebra.ofId_apply, Algebra.smul_def]
        rw [← Finset.sum_attach (tensorCoord B b).support
          (fun j => algebraMap C F₂ (if hj : j ∈ (tensorCoord B b).support then
            φ ⟨tensorCoord B b j, hb_mem j hj⟩ else 0) * B j)]
        apply Finset.sum_congr rfl
        intro j _
        simp [j.2]
      rw [hsum]
      apply eval_sum_basis_ne_zero B hj₀_supp
      simpa [hj₀_supp] using hφb
    exact mul_ne_zero hev_a hev_b hev_prod
  exact NoZeroDivisors.to_isDomain _

end NullstellensatzDomain

section RegularTensor

/-- If `CharZero K` and `H/K` is regular (`IsIntegrallyClosedIn K H`), then
`H ⊗[K] AlgebraicClosure K` is a field. -/
theorem regular_tensor_algClosure_isField (K H : Type*) [Field K] [CharZero K] [Field H]
    [Algebra K H] [IsIntegrallyClosedIn K H] :
    IsField (H ⊗[K] AlgebraicClosure K) := by
  classical
  let C := AlgebraicClosure K
  let B := Module.Basis.ofVectorSpace K H
  have h10 : (1 : H) ⊗ₜ[K] (1 : C) ≠ 0 := by
    intro h0
    have hc := congrArg (tensorCoordLeft B) h0
    rw [map_zero] at hc
    have hrepr : B.repr 1 ≠ 0 := fun hr =>
      one_ne_zero (B.repr.injective (hr.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
    have hci := congrFun (congrArg DFunLike.coe hc) i
    rw [tensorCoordLeft_tmul, FunLike.coe_zero, Pi.zero_apply, Algebra.smul_def, mul_one] at hci
    exact hi ((map_eq_zero_iff (algebraMap K C) (algebraMap K C).injective).mp hci)
  refine ⟨⟨1, 0, h10⟩, mul_comm, fun {z} hz => ?_⟩
  let coords := tensorCoordLeft B z
  let A : IntermediateField K C := IntermediateField.adjoin K (coords.support.image coords : Set C)
  have : FiniteDimensional K A :=
    IntermediateField.finiteDimensional_adjoin fun c _ =>
      Algebra.IsIntegral.isIntegral c
  have hAfield : IsField (H ⊗[K] A) := disjoint_tensor K H A
  have hz_mem : ∀ i ∈ coords.support, coords i ∈ A := fun i hi =>
    IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
  let zA : H ⊗[K] A :=
    ∑ i ∈ coords.support.attach, B i.1 ⊗ₜ[K] (⟨coords i.1, hz_mem i.1 i.2⟩ : A)
  let incl : H ⊗[K] A →ₐ[K] H ⊗[K] C :=
    Algebra.TensorProduct.map (AlgHom.id K H) A.val
  have hincl_z : incl zA = z := by
    rw [tensor_eq_sum_coordLeft B z]
    simp only [zA, incl, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      IntermediateField.coe_val]
    exact Finset.sum_attach _ (fun i => B i ⊗ₜ[K] coords i)
  have hzA_ne : zA ≠ 0 := fun h0 => hz (by rw [← hincl_z, h0, map_zero])
  obtain ⟨wA, hwA⟩ := hAfield.mul_inv_cancel hzA_ne
  refine ⟨incl wA, ?_⟩
  rw [← hincl_z, ← algHom_map_mul incl, hwA, algHom_map_one incl]

/-- Right `C`-algebra structure on `H ⊗[K] C` with compatible `K`-tower. -/
@[instance_reducible]
def rightTensorAlg (K H C : Type*) [Field K] [Field H] [Field C]
    [Algebra K H] [Algebra K C] : Algebra C (H ⊗[K] C) :=
  (Algebra.TensorProduct.includeRight (R := K) (A := H) (B := C)).toRingHom.toAlgebra

/-- Explicit `C`-basis of `H ⊗[K] C` lifted from a `K`-basis of `H` (avoiding `AddCommGroup` diamonds). -/
def rightTensorBasis (K H C : Type*) [Field K] [Field H] [Field C]
    [Algebra K H] [Algebra K C] :
    letI : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
    Module.Basis (Module.Basis.ofVectorSpaceIndex K H) C (H ⊗[K] C) := by
  classical
  letI : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
  let B := Module.Basis.ofVectorSpace K H
  let eC : (H ⊗[K] C) ≃ₗ[C] (Module.Basis.ofVectorSpaceIndex K H →₀ C) :=
    { toLinearMap :=
        { toFun := tensorCoordLeft B
          map_add' := map_add _
          map_smul' := fun c z => by
            rw [tensor_eq_sum_coordLeft B z]
            simp only [RingHom.id_apply, Finset.smul_sum]
            ext j
            rw [map_sum, _root_.sum_apply, _root_.smul_apply, map_sum,
              _root_.sum_apply, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro i _
            have hsm : c • (B i ⊗ₜ[K] tensorCoordLeft B z i) =
                B i ⊗ₜ[K] (c * tensorCoordLeft B z i) := by
              change ((1 : H) ⊗ₜ[K] c) * (B i ⊗ₜ[K] tensorCoordLeft B z i) = _
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            rw [hsm, tensorCoordLeft_tmul, tensorCoordLeft_tmul, B.repr_self]
            by_cases hij : i = j
            · subst hij; simp [smul_eq_mul]
            · simp [Finsupp.single_eq_of_ne (Ne.symm hij)] }
      invFun := (tensorCoordLeft B).symm
      left_inv := (tensorCoordLeft B).left_inv
      right_inv := (tensorCoordLeft B).right_inv }
  exact Module.Basis.ofRepr eC

theorem rightTensorBasis_apply (K H C : Type*) [Field K] [Field H] [Field C]
    [Algebra K H] [Algebra K C] (i : Module.Basis.ofVectorSpaceIndex K H) :
    letI : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
    rightTensorBasis K H C i = (Module.Basis.ofVectorSpace K H i) ⊗ₜ[K] (1 : C) := by
  classical
  let : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
  let B := Module.Basis.ofVectorSpace K H
  apply (tensorCoordLeft B).injective
  ext j
  have hrepr : tensorCoordLeft B (rightTensorBasis K H C i) j =
      (Finsupp.single i (1 : C)) j := by
    change ((rightTensorBasis K H C).repr (rightTensorBasis K H C i)) j = _
    rw [Module.Basis.repr_self]
  rw [hrepr, tensorCoordLeft_tmul, B.repr_self]
  by_cases h : i = j
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- Canonical injective ring homomorphism `H ⊗[K] E →+* (H ⊗[K] C) ⊗[C] C'`. -/
def embedRegularTensor (K H E C C' : Type*) [Field K] [Field H] [Field E] [Field C] [Field C']
    [Algebra K H] [Algebra K E] [Algebra K C] [Algebra K C'] [Algebra E C'] [Algebra C C']
    [IsScalarTower K E C'] [IsScalarTower K C C'] :
    letI : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
    H ⊗[K] E →+* (H ⊗[K] C) ⊗[C] C' := by
  letI : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
  have hKc : ∀ r : K, ((algebraMap K H r ⊗ₜ[K] (1 : C)) ⊗ₜ[C] (1 : C')) =
      (((1 : H) ⊗ₜ[K] (1 : C)) ⊗ₜ[C] algebraMap K C' r) := by
    intro r
    have h1 : (algebraMap K H r ⊗ₜ[K] (1 : C)) = (1 : H) ⊗ₜ[K] algebraMap K C r := by
      calc algebraMap K H r ⊗ₜ[K] (1 : C)
          = (r • (1 : H)) ⊗ₜ[K] (1 : C) := by rw [Algebra.smul_def, mul_one]
        _ = (1 : H) ⊗ₜ[K] (r • (1 : C)) := TensorProduct.smul_tmul r (1 : H) (1 : C)
        _ = (1 : H) ⊗ₜ[K] algebraMap K C r := by rw [Algebra.smul_def, mul_one]
    rw [h1]
    have h2 : ((1 : H) ⊗ₜ[K] algebraMap K C r) = algebraMap K C r • ((1 : H) ⊗ₜ[K] (1 : C)) := by
      change (1 : H) ⊗ₜ[K] algebraMap K C r = ((1 : H) ⊗ₜ[K] algebraMap K C r) * ((1 : H) ⊗ₜ[K] (1 : C))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
    rw [h2, TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply K C C']
  let bil : H →ₗ[K] E →ₗ[K] (H ⊗[K] C) ⊗[C] C' :=
    { toFun := fun h =>
        { toFun := fun e => (h ⊗ₜ[K] (1 : C)) ⊗ₜ[C] algebraMap E C' e
          map_add' := fun e₁ e₂ => by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun r e => by
            simp only [RingHom.id_apply, Algebra.smul_def, map_mul,
              ← IsScalarTower.algebraMap_apply K E C']
            have hsc : ((h ⊗ₜ[K] (1 : C)) ⊗ₜ[C] (algebraMap K C' r * algebraMap E C' e)) =
                ((h ⊗ₜ[K] (1 : C)) ⊗ₜ[C] (1 : C')) *
                  (((1 : H) ⊗ₜ[K] (1 : C)) ⊗ₜ[C] algebraMap K C' r) *
                  (((1 : H) ⊗ₜ[K] (1 : C)) ⊗ₜ[C] algebraMap E C' e) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
              simp only [mul_one, one_mul]
            rw [hsc, ← hKc r, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
            simp only [mul_one, one_mul]
            rw [mul_comm h]
            change _ = (r • (h ⊗ₜ[K] (1 : C))) ⊗ₜ[C] algebraMap E C' e
            rw [TensorProduct.smul_tmul', Algebra.smul_def] }
      map_add' := fun h₁ h₂ => by
        ext e
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.add_tmul]
      map_smul' := fun r h => by
        ext e
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        change ((r • h) ⊗ₜ[K] (1 : C)) ⊗ₜ[C] algebraMap E C' e =
          (r • (h ⊗ₜ[K] (1 : C))) ⊗ₜ[C] algebraMap E C' e
        rw [TensorProduct.smul_tmul'] }
  let toLin : H ⊗[K] E →ₗ[K] (H ⊗[K] C) ⊗[C] C' := TensorProduct.lift bil
  exact
    { toFun := toLin
      map_one' := by
        change toLin ((1 : H) ⊗ₜ[K] (1 : E)) = ((1 : H) ⊗ₜ[K] (1 : C)) ⊗ₜ[C] (1 : C')
        simp [toLin, bil]
      map_zero' := map_zero toLin
      map_add' := map_add toLin
      map_mul' := fun x y => by
        induction x using TensorProduct.inductionOn with
        | tmul h₁ e₁ =>
          induction y using TensorProduct.inductionOn with
          | tmul h₂ e₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            simp only [toLin, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk,
              map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          | add y₁ y₂ hy₁ hy₂ =>
            rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
        | add x₁ x₂ hx₁ hx₂ =>
          rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂] }

theorem embedRegularTensor_tmul (K H E C C' : Type*) [Field K] [Field H] [Field E]
    [Field C] [Field C'] [Algebra K H] [Algebra K E] [Algebra K C] [Algebra K C']
    [Algebra E C'] [Algebra C C'] [IsScalarTower K E C'] [IsScalarTower K C C']
    (h : H) (e : E) :
    let : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
    embedRegularTensor K H E C C' (h ⊗ₜ[K] e) = (h ⊗ₜ[K] (1 : C)) ⊗ₜ[C] algebraMap E C' e := by
  simp only [embedRegularTensor, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]

/-- Injectivity of `embedRegularTensor` via basis coordinates. -/
theorem embedRegularTensor_injective (K H E C C' : Type*) [Field K] [Field H] [Field E]
    [Field C] [Field C'] [Algebra K H] [Algebra K E] [Algebra K C] [Algebra K C']
    [Algebra E C'] [Algebra C C'] [IsScalarTower K E C'] [IsScalarTower K C C'] :
    let : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
    Function.Injective (embedRegularTensor K H E C C') := by
  classical
  dsimp only
  let : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
  let B := Module.Basis.ofVectorSpace K H
  let BC := rightTensorBasis K H C
  have hBC : ∀ i, BC i = B i ⊗ₜ[K] (1 : C) := rightTensorBasis_apply K H C
  intro z₁ z₂ h12
  have hdiff : embedRegularTensor K H E C C' (z₁ - z₂) = 0 := by rw [map_sub, h12, sub_self]
  suffices h0 : ∀ z, embedRegularTensor K H E C C' z = 0 → z = 0 from sub_eq_zero.mp (h0 _ hdiff)
  intro z hz
  have hcoord := congrArg (tensorCoordLeft BC) hz
  rw [map_zero] at hcoord
  apply (tensorCoordLeft B).injective
  rw [map_zero]
  ext j
  have hsum : embedRegularTensor K H E C C' z =
      ∑ i ∈ (tensorCoordLeft B z).support,
        BC i ⊗ₜ[C] algebraMap E C' (tensorCoordLeft B z i) := by
    conv_lhs => rw [tensor_eq_sum_coordLeft B z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hBC i, embedRegularTensor_tmul]
  rw [hsum, map_sum] at hcoord
  have hj := congrFun (congrArg DFunLike.coe hcoord) j
  rw [_root_.sum_apply, FunLike.coe_zero, Pi.zero_apply] at hj
  have hterm : ∀ i, tensorCoordLeft BC (BC i ⊗ₜ[C] algebraMap E C' (tensorCoordLeft B z i)) j =
      if i = j then algebraMap E C' (tensorCoordLeft B z i) else 0 := by
    intro i
    rw [tensorCoordLeft_tmul, BC.repr_self]
    by_cases h : i = j
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]
  simp only [hterm, Finset.sum_ite_eq'] at hj
  split_ifs at hj with hmem
  · exact (map_eq_zero_iff (algebraMap E C') (algebraMap E C').injective).mp hj
  · exact Finsupp.notMem_support_iff.mp hmem

/-- If `CharZero K` and `H/K` is regular (`IsIntegrallyClosedIn K H`), then
`H ⊗[K] E` is a domain for EVERY field extension `E/K`. -/
theorem regular_tensor_isDomain (K H E : Type*) [Field K] [CharZero K] [Field H] [Field E]
    [Algebra K H] [Algebra K E] [IsIntegrallyClosedIn K H] :
    IsDomain (H ⊗[K] E) := by
  let C := AlgebraicClosure K
  let C' := AlgebraicClosure E
  let embC : C →ₐ[K] C' := IsAlgClosed.lift
  let : Algebra C C' := embC.toRingHom.toAlgebra
  have : IsScalarTower K C C' := IsScalarTower.of_algebraMap_eq' embC.comp_algebraMap.symm
  let : Field (H ⊗[K] C) := (regular_tensor_algClosure_isField K H).toField
  let : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
  have : IsDomain ((H ⊗[K] C) ⊗[C] C') := tensor_fields_isDomain_of_isAlgClosed C (H ⊗[K] C) C'
  let f := embedRegularTensor K H E C C'
  have hf : Function.Injective f := embedRegularTensor_injective K H E C C'
  exact Function.Injective.isDomain f hf

end RegularTensor

section FreeDescentMain

/-- Every element of `H ⊔ E` (`H, E : IntermediateField K M`) is a quotient `mul p / mul q`
of elements in the tensor product `H ⊗[K] E` (`q ≠ 0`), when `H.LinearDisjoint E`. -/
theorem exists_tensor_div_of_mem_sup {K M : Type*} [Field K] [Field M] [Algebra K M]
    {H E : IntermediateField K M} (hld : H.LinearDisjoint E)
    {w : M} (hw : w ∈ (H ⊔ E : IntermediateField K M)) :
    ∃ p q : H ⊗[K] E, q ≠ 0 ∧
      w = Algebra.TensorProduct.lift H.val E.val (fun _ _ => Commute.all _ _) p /
          Algebra.TensorProduct.lift H.val E.val (fun _ _ => Commute.all _ _) q := by
  let mul : H ⊗[K] E →ₐ[K] M :=
    Algebra.TensorProduct.lift H.val E.val (fun _ _ => Commute.all _ _)
  have hmul_inj : Function.Injective mul := linearDisjoint_lift_injective hld
  let S : Set M := {z | ∃ p q : H ⊗[K] E, q ≠ 0 ∧ z = mul p / mul q}
  have hmul_ne : ∀ q : H ⊗[K] E, q ≠ 0 → mul q ≠ 0 :=
    fun q hq h0 => hq (hmul_inj (h0.trans (map_zero mul).symm))
  have hmul_prod : ∀ q₁ q₂ : H ⊗[K] E, q₁ ≠ 0 → q₂ ≠ 0 → q₁ * q₂ ≠ 0 := by
    intro q₁ q₂ h1 h2 h0
    have h3 : mul q₁ * mul q₂ = 0 := by rw [← algHom_map_mul mul, h0, algHom_map_zero mul]
    exact mul_ne_zero (hmul_ne q₁ h1) (hmul_ne q₂ h2) h3
  have h1ne : (1 : H ⊗[K] E) ≠ 0 := fun h0 => one_ne_zero (by rw [← algHom_map_one mul, h0, algHom_map_zero mul])
  let hK' : Subfield M :=
    { carrier := S
      zero_mem' := ⟨0, 1, h1ne, by simp [algHom_map_zero mul]⟩
      one_mem' := ⟨1, 1, h1ne, by rw [algHom_map_one mul, div_one]⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, hmul_prod q₁ q₂ hq₁ hq₂, ?_⟩
        rw [algHom_map_add mul, algHom_map_mul mul, algHom_map_mul mul, algHom_map_mul mul]
        field_simp [hmul_ne q₁ hq₁, hmul_ne q₂ hq₂]
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, hmul_prod q₁ q₂ hq₁ hq₂, by rw [algHom_map_mul mul, algHom_map_mul mul, mul_div_mul_comm]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · rw [hp, algHom_map_zero mul, zero_div, inv_zero]
          exact ⟨0, 1, h1ne, by simp [algHom_map_zero mul]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  let IF : IntermediateField K M :=
    { hK' with
      algebraMap_mem' := fun r =>
        show algebraMap K M r ∈ S from
          ⟨algebraMap K H r ⊗ₜ[K] 1, 1, h1ne, by
            rw [algHom_map_one mul, div_one]
            dsimp only [mul]
            rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
            rfl⟩ }
  have hle : H ⊔ E ≤ IF := by
    refine sup_le ?_ ?_
    · intro h hh
      exact show h ∈ S from ⟨⟨h, hh⟩ ⊗ₜ[K] 1, 1, h1ne, by
        rw [algHom_map_one mul, div_one]
        dsimp only [mul]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl⟩
    · intro e he
      exact show e ∈ S from ⟨1 ⊗ₜ[K] ⟨e, he⟩, 1, h1ne, by
        rw [algHom_map_one mul, div_one]
        dsimp only [mul]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rfl⟩
  exact hle hw

/-- A regular extension `H/K` linearly disjoint from `E/K` (in char 0) preserves squares over `E`. -/
theorem regular_preserves_squares_of_linearDisjoint {K M : Type} [Field K] [CharZero K]
    [Field M] [Algebra K M] {H E : IntermediateField K M} [IsIntegrallyClosedIn K H]
    (hld : H.LinearDisjoint E) :
    PreservesSquares E.toSubfield (H ⊔ E : IntermediateField K M).toSubfield := by
  refine ⟨fun x hx => le_sup_right (a := H) (b := E) hx, fun y hy hy2 => ?_⟩
  by_contra hyE
  let d : E := ⟨y ^ 2, hy2⟩
  have hnosq : ∀ t : E, t ^ 2 ≠ d := by
    intro t ht
    have hsq : y ^ 2 = (t : M) ^ 2 := congrArg Subtype.val ht.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact hyE (h ▸ t.2)
    · exact hyE (h ▸ E.neg_mem t.2)
  let f : Polynomial E := Polynomial.X ^ 2 - Polynomial.C d
  have hf_deg : f.natDegree = 2 := by simp [f]
  have hf_ne : f ≠ 0 := fun h0 => by rw [h0] at hf_deg; simp at hf_deg
  have hf_irred : Irreducible f := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · simp [hf_deg]
    · intro t hroot
      simp only [Polynomial.IsRoot, f, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
      exact hnosq t hroot
  let E' := AdjoinRoot f
  let : Field E' := (AdjoinRoot.isField_iff_irreducible.mpr hf_irred).toField
  have hdom : IsDomain (H ⊗[K] E') := regular_tensor_isDomain K H E'
  obtain ⟨p, q, hq, hy_eq⟩ := exists_tensor_div_of_mem_sup hld hy
  let mul : H ⊗[K] E →ₐ[K] M :=
    Algebra.TensorProduct.lift H.val E.val (fun _ _ => Commute.all _ _)
  have hmul_inj : Function.Injective mul := linearDisjoint_lift_injective hld
  have hmul_q : mul q ≠ 0 := fun h0 => hq (hmul_inj (h0.trans (map_zero mul).symm))
  have hpq : p * p = (1 ⊗ₜ[K] d) * (q * q) := by
    apply hmul_inj
    rw [algHom_map_mul mul, algHom_map_mul mul, algHom_map_mul mul]
    have htm : mul (1 ⊗ₜ[K] d) = y ^ 2 := by
      dsimp only [mul]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    rw [htm]
    have hy2' : y ^ 2 = (mul p * mul p) / (mul q * mul q) := by
      rw [hy_eq, sq, mul_div_mul_comm]
    rw [hy2', div_mul_cancel₀ _ (mul_ne_zero hmul_q hmul_q)]
  let ι : H ⊗[K] E →ₐ[K] H ⊗[K] E' :=
    Algebra.TensorProduct.map (AlgHom.id K H) (IsScalarTower.toAlgHom K E E')
  have hroot2 : AdjoinRoot.root f * AdjoinRoot.root f = algebraMap E E' d := by
    rw [AdjoinRoot.algebraMap_eq]
    have h0 := AdjoinRoot.eval₂_root f
    change Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) (Polynomial.X ^ 2 - Polynomial.C d) = 0 at h0
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h0
    simpa [sq] using h0
  have hsq' : ι p * ι p = ((1 ⊗ₜ[K] AdjoinRoot.root f) * ι q) * ((1 ⊗ₜ[K] AdjoinRoot.root f) * ι q) := by
    rw [← algHom_map_mul ι, hpq, algHom_map_mul ι, algHom_map_mul ι]
    have hιd : ι (1 ⊗ₜ[K] d) = (1 ⊗ₜ[K] AdjoinRoot.root f) * (1 ⊗ₜ[K] AdjoinRoot.root f) := by
      dsimp only [ι]
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, hroot2]
      rfl
    rw [hιd]
    ring
  let pb := AdjoinRoot.powerBasis hf_ne
  have hpb_dim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hf_deg]
  let idx1 : Fin pb.dim := ⟨1, by omega⟩
  let π₁ : E' →ₗ[E] E := pb.basis.coord idx1
  have hπ1_one : π₁ 1 = 0 := by
    have h0 : (1 : E') = pb.basis ⟨0, by omega⟩ := by
      simp [pb, PowerBasis.coe_basis]
    rw [h0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    simp [idx1]
  have hπ1_root : π₁ (AdjoinRoot.root f) = 1 := by
    have h1 : AdjoinRoot.root f = pb.basis idx1 := by
      simp [pb, idx1, PowerBasis.coe_basis]
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let proj : H ⊗[K] E' →ₗ[K] H ⊗[K] E := (π₁.restrictScalars K).lTensor H
  have hproj_ι : ∀ z : H ⊗[K] E, proj (ι z) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul h e =>
      change h ⊗ₜ[K] π₁ (algebraMap E E' e) = 0
      rw [← mul_one (algebraMap E E' e), ← Algebra.smul_def, map_smul, hπ1_one, smul_zero,
        TensorProduct.tmul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have hproj_root : ∀ z : H ⊗[K] E, proj ((1 ⊗ₜ[K] AdjoinRoot.root f) * ι z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul h e =>
      change proj (((1 : H) ⊗ₜ[K] AdjoinRoot.root f) * (h ⊗ₜ[K] algebraMap E E' e)) = h ⊗ₜ[K] e
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm (AdjoinRoot.root f),
        ← Algebra.smul_def]
      change h ⊗ₜ[K] π₁ (e • AdjoinRoot.root f) = h ⊗ₜ[K] e
      rw [map_smul, hπ1_root, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy]
  have hprod : (ι p - (1 ⊗ₜ[K] AdjoinRoot.root f) * ι q) *
      (ι p + (1 ⊗ₜ[K] AdjoinRoot.root f) * ι q) = 0 := by
    linear_combination hsq'
  by_cases h1 : ι p - (1 ⊗ₜ[K] AdjoinRoot.root f) * ι q = 0
  · have heq' : ι p = (1 ⊗ₜ[K] AdjoinRoot.root f) * ι q := sub_eq_zero.mp h1
    have h0 := congrArg proj heq'
    rw [hproj_ι p, hproj_root q] at h0
    exact hq h0.symm
  · have h2 : ι p + (1 ⊗ₜ[K] AdjoinRoot.root f) * ι q = 0 :=
      hdom.mul_left_cancel_of_ne_zero h1 (hprod.trans (mul_zero _).symm)
    have heq' : ι p = -((1 ⊗ₜ[K] AdjoinRoot.root f) * ι q) := eq_neg_of_add_eq_zero_left h2
    have h0 := congrArg proj heq'
    rw [hproj_ι p, map_neg, hproj_root q, zero_eq_neg] at h0
    exact hq h0

/-- Nullstellensatz specialization over an algebraically closed base `C`:
if `p * p = (aA ⊗ (sb * sb)) * (q * q)` in `A ⊗[C] C'` with `A` a `C`-algebra that is a field
and has a `C`-basis `B₁`, `sb ≠ 0`, `q ≠ 0`, then `aA` is a square in `A`. -/
theorem exists_root_over_algClosed {C C' A ι : Type*} [Field C] [IsAlgClosed C]
    [Field C'] [Algebra C C'] [CommSemiring A] [Algebra C A] (hA : IsField A)
    (B₁ : Module.Basis ι C A)
    {aA : A} {sb : C'} (hsb_ne : sb ≠ 0)
    {p q : A ⊗[C] C'} (hq : q ≠ 0)
    (hpq : p * p = (aA ⊗ₜ[C] (sb * sb)) * (q * q)) :
    ∃ u : A, u * u = aA := by
  classical
  have hcoordq_ne : tensorCoordLeft B₁ q ≠ 0 := fun h0 =>
    hq ((tensorCoordLeft B₁).injective (h0.trans (tensorCoordLeft B₁).map_zero.symm))
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hcoordq_ne
  have hi₀_supp : i₀ ∈ (tensorCoordLeft B₁ q).support := Finsupp.mem_support_iff.mpr hi₀
  let sC' : Finset C' :=
    insert sb ((tensorCoordLeft B₁ p).support.image (tensorCoordLeft B₁ p) ∪
               (tensorCoordLeft B₁ q).support.image (tensorCoordLeft B₁ q))
  let R₂ : Subalgebra C C' := Algebra.adjoin C (sC' : Set C')
  have : Algebra.FiniteType C R₂ := Algebra.FiniteType.adjoin_of_finite sC'.finite_toSet
  have hsb_mem : sb ∈ R₂ :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self sb _))
  have hp_mem : ∀ i ∈ (tensorCoordLeft B₁ p).support, tensorCoordLeft B₁ p i ∈ R₂ :=
    fun i hi => Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))))
  have hq_mem : ∀ i ∈ (tensorCoordLeft B₁ q).support, tensorCoordLeft B₁ q i ∈ R₂ :=
    fun i hi => Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))))
  let x₀ : R₂ := ⟨sb * tensorCoordLeft B₁ q i₀, R₂.mul_mem hsb_mem (hq_mem i₀ hi₀_supp)⟩
  have hx₀ : x₀ ≠ 0 := fun h0 => mul_ne_zero hsb_ne hi₀ (congrArg Subtype.val h0)
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isAlgClosed (C := C) hx₀
  have hφ_sb : φ ⟨sb, hsb_mem⟩ ≠ 0 := fun h0 => hφ (by
    have : x₀ = ⟨sb, hsb_mem⟩ * ⟨tensorCoordLeft B₁ q i₀, hq_mem i₀ hi₀_supp⟩ := rfl
    rw [this, map_mul, h0, zero_mul])
  have hφ_qi : φ ⟨tensorCoordLeft B₁ q i₀, hq_mem i₀ hi₀_supp⟩ ≠ 0 := fun h0 => hφ (by
    have : x₀ = ⟨sb, hsb_mem⟩ * ⟨tensorCoordLeft B₁ q i₀, hq_mem i₀ hi₀_supp⟩ := rfl
    rw [this, map_mul, h0, mul_zero])
  let pR : A ⊗[C] R₂ :=
    ∑ i ∈ (tensorCoordLeft B₁ p).support.attach,
      B₁ i.1 ⊗ₜ[C] (⟨tensorCoordLeft B₁ p i.1, hp_mem i.1 i.2⟩ : R₂)
  let qR : A ⊗[C] R₂ :=
    ∑ i ∈ (tensorCoordLeft B₁ q).support.attach,
      B₁ i.1 ⊗ₜ[C] (⟨tensorCoordLeft B₁ q i.1, hq_mem i.1 i.2⟩ : R₂)
  let inclR : A ⊗[C] R₂ →ₐ[C] A ⊗[C] C' :=
    Algebra.TensorProduct.map (AlgHom.id C A) R₂.val
  have hinclR_inj : Function.Injective inclR :=
    lTensor_injective_of_field (f := R₂.val.toLinearMap) Subtype.val_injective
  have hpR_eq : inclR pR = p := by
    rw [tensor_eq_sum_coordLeft B₁ p]
    simp only [pR, inclR, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val]
    exact Finset.sum_attach _ (fun i => B₁ i ⊗ₜ[C] tensorCoordLeft B₁ p i)
  have hqR_eq : inclR qR = q := by
    rw [tensor_eq_sum_coordLeft B₁ q]
    simp only [qR, inclR, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val]
    exact Finset.sum_attach _ (fun i => B₁ i ⊗ₜ[C] tensorCoordLeft B₁ q i)
  have hpqR : pR * pR = (aA ⊗ₜ[C] ((⟨sb, hsb_mem⟩ : R₂) * ⟨sb, hsb_mem⟩)) * (qR * qR) := by
    apply hinclR_inj
    rw [algHom_map_mul inclR, hpR_eq, algHom_map_mul inclR, algHom_map_mul inclR, hqR_eq]
    have htm : inclR (aA ⊗ₜ[C] ((⟨sb, hsb_mem⟩ : R₂) * ⟨sb, hsb_mem⟩)) = aA ⊗ₜ[C] (sb * sb) := by
      dsimp only [inclR]
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, Subalgebra.coe_val]
    rw [htm]
    exact hpq
  let ev : A ⊗[C] R₂ →ₐ[C] A :=
    Algebra.TensorProduct.lift (AlgHom.id C A) ((Algebra.ofId C A).comp φ) (fun _ _ => Commute.all _ _)
  have hevq_ne : ev qR ≠ 0 := by
    have hsum : ev qR = ∑ i ∈ (tensorCoordLeft B₁ q).support,
        (if hi : i ∈ (tensorCoordLeft B₁ q).support then
          φ ⟨tensorCoordLeft B₁ q i, hq_mem i hi⟩ else 0) • B₁ i := by
      simp only [qR, map_sum, ev, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
        AlgHom.comp_apply, Algebra.ofId_apply, Algebra.smul_def]
      rw [← Finset.sum_attach (tensorCoordLeft B₁ q).support
        (fun i => algebraMap C A (if hi : i ∈ (tensorCoordLeft B₁ q).support then
          φ ⟨tensorCoordLeft B₁ q i, hq_mem i hi⟩ else 0) * B₁ i)]
      apply Finset.sum_congr rfl
      intro i _
      simp [i.2, mul_comm]
    rw [hsum]
    apply eval_sum_basis_ne_zero B₁ hi₀_supp
    simpa [hi₀_supp] using hφ_qi
  have hdenom_ne : algebraMap C A (φ ⟨sb, hsb_mem⟩) * ev qR ≠ 0 := by
    rw [← Algebra.smul_def]
    intro h0
    rcases smul_eq_zero.mp h0 with h | h
    · exact hφ_sb h
    · exact hevq_ne h
  obtain ⟨inv_d, hinv_d⟩ := hA.mul_inv_cancel hdenom_ne
  refine ⟨ev pR * inv_d, ?_⟩
  have hev_eq := congrArg ev hpqR
  rw [algHom_map_mul ev, algHom_map_mul ev, algHom_map_mul ev] at hev_eq
  have hev_tm : ev (aA ⊗ₜ[C] ((⟨sb, hsb_mem⟩ : R₂) * ⟨sb, hsb_mem⟩)) =
      aA * (algebraMap C A (φ ⟨sb, hsb_mem⟩) * algebraMap C A (φ ⟨sb, hsb_mem⟩)) := by
    dsimp only [ev]
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply,
      map_mul, map_mul]
  rw [hev_tm] at hev_eq
  calc (ev pR * inv_d) * (ev pR * inv_d)
      = (ev pR * ev pR) * (inv_d * inv_d) := by ring
    _ = (aA * (algebraMap C A (φ ⟨sb, hsb_mem⟩) * algebraMap C A (φ ⟨sb, hsb_mem⟩)) *
          (ev qR * ev qR)) * (inv_d * inv_d) := by rw [hev_eq]
    _ = aA * ((algebraMap C A (φ ⟨sb, hsb_mem⟩) * ev qR) * inv_d) *
          ((algebraMap C A (φ ⟨sb, hsb_mem⟩) * ev qR) * inv_d) := by ring
    _ = aA := by rw [hinv_d, mul_one, mul_one]

/-- Galois descent for `u * u = aH ⊗ 1` over `H ⊗[K] AlgebraicClosure K` (Step 3 of `lem:free`):
if `CharZero K`, `H/K` is regular, and `aH ⊗ 1` is a square in `H ⊗[K] AlgebraicClosure K`,
then `aH = algebraMap K H c * zH ^ 2` for some `c ∈ Kˣ` and `zH ∈ H`. -/
theorem galois_descent_tensor_sq {K H : Type*} [Field K] [CharZero K] [Field H] [Algebra K H]
    [IsIntegrallyClosedIn K H] {aH : H} (haH_ne : aH ≠ 0)
    {u : H ⊗[K] AlgebraicClosure K} (hu2 : u * u = aH ⊗ₜ[K] (1 : AlgebraicClosure K)) :
    ∃ c : K, c ≠ 0 ∧ ∃ zH : H, aH = algebraMap K H c * zH ^ 2 := by
  classical
  let C := AlgebraicClosure K
  let BH := Module.Basis.ofVectorSpace K H
  let ucoords := tensorCoordLeft BH u
  let A₀ : IntermediateField K C :=
    IntermediateField.adjoin K (ucoords.support.image ucoords : Set C)
  have : FiniteDimensional K A₀ :=
    IntermediateField.finiteDimensional_adjoin fun c _ =>
      Algebra.IsIntegral.isIntegral c
  let A : IntermediateField K C := IntermediateField.normalClosure K A₀ C
  have : IsGalois K A := IsGalois.mk
  have hHA_field : IsField (H ⊗[K] A) := disjoint_tensor K H A
  have hu_mem : ∀ i ∈ ucoords.support, ucoords i ∈ A := fun i hi =>
    IntermediateField.le_normalClosure A₀
      (IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
  let uA : H ⊗[K] A :=
    ∑ i ∈ ucoords.support.attach, BH i.1 ⊗ₜ[K] (⟨ucoords i.1, hu_mem i.1 i.2⟩ : A)
  let inclA : H ⊗[K] A →ₐ[K] H ⊗[K] C :=
    Algebra.TensorProduct.map (AlgHom.id K H) A.val
  have hinclA_inj : Function.Injective inclA :=
    lTensor_injective_of_field (f := A.val.toLinearMap) Subtype.val_injective
  have hinclA_u : inclA uA = u := by
    rw [tensor_eq_sum_coordLeft BH u]
    simp only [uA, inclA, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      IntermediateField.coe_val]
    exact Finset.sum_attach _ (fun i => BH i ⊗ₜ[K] ucoords i)
  have huA2 : uA * uA = aH ⊗ₜ[K] (1 : A) := by
    apply hinclA_inj
    rw [algHom_map_mul inclA, hinclA_u, hu2]
    simp [inclA]
  have huA_ne : uA ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at huA2
    have h1 := congrArg (tensorCoordLeft BH) huA2
    rw [map_zero] at h1
    have hrepr : BH.repr aH ≠ 0 := fun hr => haH_ne (BH.repr.injective (hr.trans BH.repr.map_zero.symm))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
    have hi1 := congrFun (congrArg DFunLike.coe h1) i
    rw [tensorCoordLeft_tmul, FunLike.coe_zero, Pi.zero_apply, Algebra.smul_def, mul_one] at hi1
    exact hi ((map_eq_zero_iff (algebraMap K A) (algebraMap K A).injective).mp hi1.symm)
  let actH : (A ≃ₐ[K] A) → (H ⊗[K] A ≃ₐ[K] H ⊗[K] A) := fun σ =>
    Algebra.TensorProduct.congr AlgEquiv.refl σ
  have hact_sq : ∀ σ : A ≃ₐ[K] A, actH σ uA = uA ∨ actH σ uA = -uA := by
    intro σ
    have hsq : actH σ uA * actH σ uA = uA * uA := by
      rw [← map_mul, huA2]
      change aH ⊗ₜ[K] σ (1 : A) = aH ⊗ₜ[K] (1 : A)
      rw [map_one]
    have hprod : (actH σ uA - uA) * (actH σ uA + uA) = 0 := by linear_combination hsq
    by_cases h1 : actH σ uA - uA = 0
    · exact Or.inl (sub_eq_zero.mp h1)
    · obtain ⟨inv1, hinv1⟩ := hHA_field.mul_inv_cancel h1
      have h2 : actH σ uA + uA = 0 := by
        calc actH σ uA + uA = ((actH σ uA - uA) * inv1) * (actH σ uA + uA) := by rw [hinv1, one_mul]
          _ = inv1 * ((actH σ uA - uA) * (actH σ uA + uA)) := by ring
          _ = 0 := by rw [hprod, mul_zero]
      exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  let χ : (A ≃ₐ[K] A) → K := fun σ => if actH σ uA = uA then 1 else -1
  have hχ_act : ∀ σ, actH σ uA = χ σ • uA := by
    intro σ
    dsimp only [χ]
    rcases hact_sq σ with h | h
    · simp [h]
    · by_cases h1 : actH σ uA = uA
      · simp [h1]
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h1), h]
        have hzero : (-1 : K) • uA + uA = 0 := by
          conv_lhs => rhs; rw [← one_smul K uA]
          rw [← add_smul, neg_add_cancel, zero_smul]
        exact (eq_neg_of_add_eq_zero_left hzero).symm
  have hχ_sq : ∀ σ, χ σ ^ 2 = 1 := by
    intro σ
    dsimp only [χ]
    split_ifs <;> ring
  have huA_ne_neg : uA ≠ -uA := by
    intro hneg
    have h2 : (2 : K) • uA = 0 := by
      calc (2 : K) • uA = uA + uA := two_smul K uA
        _ = uA + (-uA) := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel uA
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    have h0 := congrArg ((2 : K)⁻¹ • ·) h2
    rw [smul_zero, smul_smul, inv_mul_cancel₀ h2ne, one_smul] at h0
    exact huA_ne h0
  have hχ_mul : ∀ σ τ, χ (σ * τ) = χ σ * χ τ := by
    intro σ τ
    have hcomp : actH (σ * τ) uA = actH σ (actH τ uA) := by
      change (Algebra.TensorProduct.congr AlgEquiv.refl (σ * τ)) uA =
        (Algebra.TensorProduct.congr AlgEquiv.refl σ) ((Algebra.TensorProduct.congr AlgEquiv.refl τ) uA)
      induction uA using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    dsimp only [χ]
    rcases hact_sq σ with hσ | hσ <;> rcases hact_sq τ with hτ | hτ
    · have hst : actH (σ * τ) uA = uA := by rw [hcomp, hτ, hσ]
      simp [hst, hσ, hτ]
    · have hst : actH (σ * τ) uA = -uA := by rw [hcomp, hτ, map_neg, hσ]
      simp [hst, hσ, hτ, huA_ne_neg.symm]
    · have hst : actH (σ * τ) uA = -uA := by rw [hcomp, hτ, hσ]
      simp [hst, hσ, hτ, huA_ne_neg.symm]
    · have hst : actH (σ * τ) uA = uA := by rw [hcomp, hτ, map_neg, hσ, neg_neg]
      simp [hst, hσ, hτ, huA_ne_neg.symm]
  have hlin_ind : LinearIndependent A (fun σ : A ≃ₐ[K] A => (σ : A →ₐ[K] A).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap K A A).comp (fun σ : A ≃ₐ[K] A => (σ : A →ₐ[K] A))
      (fun σ τ h => AlgEquiv.ext fun x => DFunLike.congr_fun h x)
  have hsum_ne : (∑ σ : A ≃ₐ[K] A, (algebraMap K A (χ σ)) • (σ : A →ₐ[K] A).toLinearMap) ≠ 0 := by
    intro h0
    have h1 := Fintype.linearIndependent_iff.mp hlin_ind (fun σ => algebraMap K A (χ σ)) h0 (1 : A ≃ₐ[K] A)
    have hχ1 : χ 1 = 1 := by
      have : actH 1 uA = uA := by
        induction uA using TensorProduct.inductionOn with
        | tmul x y => rfl
        | add x y hx hy => rw [map_add, hx, hy]
      simp [χ, this]
    rw [hχ1, map_one] at h1
    exact one_ne_zero h1
  have hex_s : ∃ x : A, (∑ σ : A ≃ₐ[K] A, χ σ • σ x) ≠ 0 := by
    by_contra h
    push Not at h
    apply hsum_ne
    apply LinearMap.ext
    intro x
    have hx := h x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, smul_eq_mul]
    simpa only [Algebra.smul_def] using hx
  obtain ⟨xA, hs_ne⟩ := hex_s
  let s : A := ∑ σ : A ≃ₐ[K] A, χ σ • σ xA
  have hs_eq : ∀ τ : A ≃ₐ[K] A, τ s = χ τ • s := by
    intro τ
    simp only [s, map_sum, Finset.smul_sum, smul_smul]
    rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : A ≃ₐ[K] A => (χ τ * χ σ) • σ xA)]
    apply Finset.sum_congr rfl
    intro σ _
    have h1 : χ τ * χ (τ * σ) = χ σ := by
      rw [hχ_mul, ← mul_assoc, ← sq, hχ_sq, one_mul]
    change τ (χ σ • σ xA) = (χ τ * χ (τ * σ)) • (τ * σ) xA
    rw [h1, Algebra.smul_def, map_mul, τ.commutes, ← Algebra.smul_def]
    rfl
  have hs2_fix : ∀ τ : A ≃ₐ[K] A, τ (s ^ 2) = s ^ 2 := by
    intro τ
    rw [map_pow, hs_eq τ, smul_pow, hχ_sq, one_smul]
  have hs2_mem : s ^ 2 ∈ (⊥ : IntermediateField K A) := by
    rw [← IsGalois.fixedField_top (F := K) (E := A), IntermediateField.mem_fixedField_iff]
    intro τ _
    exact hs2_fix τ
  obtain ⟨c, hc_eq⟩ := IntermediateField.mem_bot.mp hs2_mem
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc_eq
    exact pow_ne_zero 2 hs_ne hc_eq.symm
  let zA : H ⊗[K] A := uA * ((1 : H) ⊗ₜ[K] s⁻¹)
  have hzA_fix : ∀ τ : A ≃ₐ[K] A, actH τ zA = zA := by
    intro τ
    have hs_inv : τ s⁻¹ = χ τ • s⁻¹ := by
      rw [map_inv₀, hs_eq τ]
      rw [Algebra.smul_def, mul_inv, ← map_inv₀, Algebra.smul_def]
      have hinv : (χ τ)⁻¹ = χ τ := inv_eq_of_mul_eq_one_right (by rw [← sq, hχ_sq])
      rw [hinv]
    simp only [zA, map_mul, hχ_act τ]
    have h1 : actH τ ((1 : H) ⊗ₜ[K] s⁻¹) = χ τ • ((1 : H) ⊗ₜ[K] s⁻¹) := by
      change (1 : H) ⊗ₜ[K] τ s⁻¹ = _
      rw [hs_inv, TensorProduct.tmul_smul]
    rw [h1, smul_mul_smul_comm, ← sq, hχ_sq, one_smul]
  have hcoord_fix : ∀ i, ∀ τ : A ≃ₐ[K] A, τ (tensorCoordLeft BH zA i) = tensorCoordLeft BH zA i := by
    intro i τ
    have hact_coord : ∀ y : H ⊗[K] A, tensorCoordLeft BH (actH τ y) i = τ (tensorCoordLeft BH y i) := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul h x =>
        change tensorCoordLeft BH (h ⊗ₜ[K] τ x) i = τ (tensorCoordLeft BH (h ⊗ₜ[K] x) i)
        rw [tensorCoordLeft_tmul, tensorCoordLeft_tmul,
          Algebra.smul_def, Algebra.smul_def, map_mul, τ.commutes]
      | add x y hx hy => simp [hx, hy]
    rw [← hact_coord zA, hzA_fix τ]
  have hcoord_K : ∀ i, ∃ k : K, algebraMap K A k = tensorCoordLeft BH zA i := by
    intro i
    apply IntermediateField.mem_bot.mp
    rw [← IsGalois.fixedField_top (F := K) (E := A), IntermediateField.mem_fixedField_iff]
    intro τ _
    exact hcoord_fix i τ
  let kfun : _ → K := fun i => (hcoord_K i).choose
  have hkfun : ∀ i, algebraMap K A (kfun i) = tensorCoordLeft BH zA i := fun i => (hcoord_K i).choose_spec
  let zH : H := ∑ i ∈ (tensorCoordLeft BH zA).support, kfun i • BH i
  have hzA_eq : zA = zH ⊗ₜ[K] (1 : A) := by
    conv_lhs => rw [tensor_eq_sum_coordLeft BH zA]
    simp only [zH, TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hkfun i, ← mul_one (algebraMap K A (kfun i)), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul]
  have hzH2 : zH ^ 2 = aH * (algebraMap K H c)⁻¹ := by
    have hsqA : (zH * zH) ⊗ₜ[K] (1 : A) = (aH * (algebraMap K H c)⁻¹) ⊗ₜ[K] (1 : A) := by
      have h1 : zA * zA = (zH * zH) ⊗ₜ[K] (1 : A) := by
        rw [hzA_eq, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [← h1]
      have h2 : zA * zA = (uA * uA) * (((1 : H) ⊗ₜ[K] s⁻¹) * ((1 : H) ⊗ₜ[K] s⁻¹)) := by
        simp only [zA]; ring
      rw [h2, huA2, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← mul_inv, ← sq, ← hc_eq,
        ← map_inv₀]
      rw [← mul_one (algebraMap K A c⁻¹), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_comm, map_inv₀]
    have h2 := congrArg (tensorCoordLeft BH) hsqA
    have h3 : zH * zH = aH * (algebraMap K H c)⁻¹ := by
      apply BH.repr.injective
      ext i
      have hi := congrFun (congrArg DFunLike.coe h2) i
      rw [tensorCoordLeft_tmul, tensorCoordLeft_tmul, Algebra.smul_def, mul_one,
        Algebra.smul_def, mul_one] at hi
      exact (algebraMap K A).injective hi
    simpa [sq] using h3
  have hcH : algebraMap K H c ≠ 0 :=
    (map_ne_zero_iff (algebraMap K H) (algebraMap K H).injective).mpr hc0
  refine ⟨c, hc0, zH, ?_⟩
  rw [hzH2, mul_comm, mul_assoc, inv_mul_cancel₀ hcH, mul_one]

/-- Lemma `lem:free` (§13.1): Square-class descent on a free incidence.
If `CharZero K`, `H/K` is regular (`IsIntegrallyClosedIn K H`), `H` and `E` are
linearly disjoint over `K`, and `a ∈ Hˣ`, `b ∈ Eˣ` satisfy `a * b = w^2` in `H ⊔ E`,
then there exists `c ∈ Kˣ` such that `[a] = [c]` in `H` and `[b] = [c]` in `E`. -/
theorem free_descent {K M : Type} [Field K] [CharZero K] [Field M] [Algebra K M]
    {H E : IntermediateField K M} [IsIntegrallyClosedIn K H] (hld : H.LinearDisjoint E)
    {a b w : M} (haH : a ∈ H) (ha0 : a ≠ 0) (hbE : b ∈ E) (hb0 : b ≠ 0)
    (hw : w ∈ (H ⊔ E : IntermediateField K M)) (heq : w ^ 2 = a * b) :
    ∃ c : K, c ≠ 0 ∧
      (∃ z ∈ H, a = algebraMap K M c * z ^ 2) ∧
      (∃ t ∈ E, b = algebraMap K M c * t ^ 2) := by
  classical
  -- Step 1: Express `w = mul p / mul q` with `p^2 = (a ⊗ b) * q^2` in `H ⊗[K] E`
  obtain ⟨p, q, hq, hw_eq⟩ := exists_tensor_div_of_mem_sup hld hw
  let mul : H ⊗[K] E →ₐ[K] M :=
    Algebra.TensorProduct.lift H.val E.val (fun _ _ => Commute.all _ _)
  have hmul_inj : Function.Injective mul := linearDisjoint_lift_injective hld
  have hmul_q : mul q ≠ 0 := fun h0 => hq (hmul_inj (h0.trans (map_zero mul).symm))
  let aH : H := ⟨a, haH⟩
  let bE : E := ⟨b, hbE⟩
  have hpq : p * p = (aH ⊗ₜ[K] bE) * (q * q) := by
    apply hmul_inj
    rw [algHom_map_mul mul, algHom_map_mul mul, algHom_map_mul mul]
    have htm : mul (aH ⊗ₜ[K] bE) = a * b := Algebra.TensorProduct.lift_tmul _ _ _ aH bE
    rw [htm]
    have h1 : w ^ 2 = (mul p * mul p) / (mul q * mul q) := by rw [hw_eq, sq, mul_div_mul_comm]
    rw [← heq, h1, div_mul_cancel₀ _ (mul_ne_zero hmul_q hmul_q)]
  -- Step 2: Embed `H ⊗[K] E → (H ⊗[K] C) ⊗[C] C'` and specialize `C'` to `C` via Nullstellensatz
  let C := AlgebraicClosure K
  let C' := AlgebraicClosure E
  let embC : C →ₐ[K] C' := IsAlgClosed.lift
  let : Algebra C C' := embC.toRingHom.toAlgebra
  have : IsScalarTower K C C' := IsScalarTower.of_algebraMap_eq' embC.comp_algebraMap.symm
  have hHC_field : IsField (H ⊗[K] C) := regular_tensor_algClosure_isField K H
  let : Algebra C (H ⊗[K] C) := rightTensorAlg K H C
  let ψ := embedRegularTensor K H E C C'
  have hψ_inj : Function.Injective ψ := embedRegularTensor_injective K H E C C'
  have hψq_ne : ψ q ≠ 0 := fun h0 => hq (hψ_inj (h0.trans (map_zero ψ).symm))
  obtain ⟨sb, hsb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E C' bE) (by decide : 0 < 2)
  have hsb_ne : sb ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsb
    exact hb0 (congrArg Subtype.val ((map_eq_zero_iff (algebraMap E C') (algebraMap E C').injective).mp hsb.symm))
  have hψpq := congrArg ψ hpq
  rw [map_mul, map_mul, map_mul, embedRegularTensor_tmul, ← hsb, sq] at hψpq
  obtain ⟨u, hu2⟩ := exists_root_over_algClosed (C := C) (C' := C') (A := H ⊗[K] C)
    hHC_field (rightTensorBasis K H C) hsb_ne hψq_ne hψpq
  -- Step 3: Galois descent from `H ⊗[K] C` to `H`
  have haH_ne : aH ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨c, hc0, zH, hzH_eq⟩ := galois_descent_tensor_sq haH_ne hu2
  have ha_eq : a = algebraMap K M c * (zH : M) ^ 2 := by
    simpa [aH] using congrArg Subtype.val hzH_eq
  have hz_ne : (zH : M) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at ha_eq
    exact ha0 ha_eq
  -- Step 4: Descend `c * b = (w / zH)^2` from `H ⊔ E` to `E`
  have hpres := regular_preserves_squares_of_linearDisjoint hld
  have hwz_mem : w / (zH : M) ∈ (H ⊔ E : IntermediateField K M).toSubfield :=
    (H ⊔ E : IntermediateField K M).toSubfield.div_mem hw (le_sup_left (a := H) (b := E) zH.2)
  have hwz_sq : (w / (zH : M)) ^ 2 = algebraMap K M c * b := by
    rw [div_pow, heq, ha_eq]
    field_simp [hz_ne]
  have hwz_E : w / (zH : M) ∈ E := by
    apply hpres.2 (w / (zH : M)) hwz_mem
    rw [hwz_sq]
    exact E.mul_mem (E.algebraMap_mem c) hbE
  have hcM : algebraMap K M c ≠ 0 :=
    (map_ne_zero_iff (algebraMap K M) (algebraMap K M).injective).mpr hc0
  refine ⟨c, hc0, ⟨zH, zH.2, ha_eq⟩,
    ⟨(w / (zH : M)) / algebraMap K M c, E.div_mem hwz_E (E.algebraMap_mem c), ?_⟩⟩
  rw [div_pow, hwz_sq]
  field_simp [hcM]

end FreeDescentMain

end Ivrii.Formal
