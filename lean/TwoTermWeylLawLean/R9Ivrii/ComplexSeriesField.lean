module
public import TwoTermWeylLawLean.R9Ivrii.ImaginaryDescent
public import TwoTermWeylLawLean.R9Ivrii.NonalgebraicStep
public import TwoTermWeylLawLean.R9Ivrii.ReverseFields
public import TwoTermWeylLawLean.R9Ivrii.Kernel
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! ## Canonical algebraically closed ambient field `PhaseAlg n` and complexified path fields

Constructs:
- `PhaseFrac n := FractionRing (R n)` and `PhaseAlg n := AlgebraicClosure (PhaseFrac n)`,
  with `[Field (PhaseAlg n)]`, `[CharZero (PhaseAlg n)]`, `[IsAlgClosed (PhaseAlg n)]`,
  `[Algebra ℝ (PhaseAlg n)]`, `[Algebra ℂ (PhaseAlg n)]`, `[IsScalarTower ℝ ℂ (PhaseAlg n)]`,
  and injective `ℝ`-algebra embedding `phaseEmb n : R n →ₐ[ℝ] PhaseAlg n`;
- Complexification of real subfields `complexifySubfield E = imaginaryBase E j (phaseI n)`,
  identification with `lineField ℂ` and `pathField ℂ`, and transfer of relative algebraic
  closedness (`complexify_rel_alg_closed`, `nonalg_step_closed_C`);
- Intrinsic `rayField` invariance, reversal (`pathField_reverse_C`), and associative slicing
  (`pathField_split_C`) of complexified path fields. -/

@[expose] public section
noncomputable section

open MvPowerSeries Set Polynomial

namespace Ivrii.Formal

/-! ### Part 1: `PhaseFrac n`, `PhaseAlg n`, and `ℂ`-algebra structure -/

abbrev PhaseFrac (n : ℕ) : Type := FractionRing (R n)

abbrev PhaseAlg (n : ℕ) : Type := AlgebraicClosure (PhaseFrac n)

section AmbientField

variable (n : ℕ)

instance instCharZeroPhaseFrac : CharZero (PhaseFrac n) :=
  charZero_of_injective_algebraMap (algebraMap ℝ (PhaseFrac n)).injective

instance instCharZeroPhaseAlg : CharZero (PhaseAlg n) :=
  charZero_of_injective_algebraMap (algebraMap ℝ (PhaseAlg n)).injective

/-- Canonical embedding `PhaseFrac n →+* PhaseAlg n`. -/
def fracToAlg : PhaseFrac n →+* PhaseAlg n :=
  algebraMap (PhaseFrac n) (PhaseAlg n)

theorem fracToAlg_injective : Function.Injective (fracToAlg n) :=
  (algebraMap (PhaseFrac n) (PhaseAlg n)).injective

/-- Canonical injective `ℝ`-algebra map `R n →ₐ[ℝ] PhaseAlg n`. -/
def phaseEmb : R n →ₐ[ℝ] PhaseAlg n :=
  (IsScalarTower.toAlgHom ℝ (PhaseFrac n) (PhaseAlg n)).comp
    (IsScalarTower.toAlgHom ℝ (R n) (PhaseFrac n))

theorem phaseEmb_injective : Function.Injective (phaseEmb n) :=
  (fracToAlg_injective n).comp (IsFractionRing.injective (R n) (PhaseFrac n))

theorem phaseEmb_apply (f : R n) :
    phaseEmb n f = fracToAlg n (algebraMap (R n) (PhaseFrac n) f) := rfl

theorem poly_x2_add_one_deg_ne_zero :
    (Polynomial.X ^ 2 + 1 : Polynomial (PhaseAlg n)).degree ≠ 0 := by
  have hlt : (1 : Polynomial (PhaseAlg n)).degree < (Polynomial.X ^ 2 : Polynomial (PhaseAlg n)).degree := by
    simp
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt]
  simp

/-- Chosen root of `X^2 + 1 = 0` inside the algebraically closed field `PhaseAlg n`. -/
def phaseI : PhaseAlg n :=
  (IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial (PhaseAlg n))
    (poly_x2_add_one_deg_ne_zero n)).choose

theorem phaseI_sq : (phaseI n) ^ 2 = -1 := by
  have hroot : Polynomial.IsRoot (Polynomial.X ^ 2 + 1 : Polynomial (PhaseAlg n)) (phaseI n) :=
    (IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial (PhaseAlg n))
      (poly_x2_add_one_deg_ne_zero n)).choose_spec
  simp only [Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_one] at hroot
  linear_combination hroot

/-- Canonical `ℝ`-linear ring homomorphism `ℂ →+* PhaseAlg n` sending `I ↦ phaseI n`. -/
def complexToPhaseAlg : ℂ →+* PhaseAlg n where
  toFun z := algebraMap ℝ (PhaseAlg n) z.re + algebraMap ℝ (PhaseAlg n) z.im * phaseI n
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, map_add]; ring
  map_mul' z w := by
    simp only [Complex.mul_re, Complex.mul_im, map_sub, map_add, map_mul]
    linear_combination -(algebraMap ℝ (PhaseAlg n) z.im * algebraMap ℝ (PhaseAlg n) w.im) * phaseI_sq n

instance instAlgebraComplexPhaseAlg : Algebra ℂ (PhaseAlg n) :=
  RingHom.toAlgebra (complexToPhaseAlg n)

instance instIsScalarTowerRealComplexPhaseAlg : IsScalarTower ℝ ℂ (PhaseAlg n) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap ℝ (PhaseAlg n) r =
      algebraMap ℝ (PhaseAlg n) (r : ℂ).re + algebraMap ℝ (PhaseAlg n) (r : ℂ).im * phaseI n
    simp

theorem algebraMap_complex_I : algebraMap ℂ (PhaseAlg n) Complex.I = phaseI n := by
  change algebraMap ℝ (PhaseAlg n) Complex.I.re + algebraMap ℝ (PhaseAlg n) Complex.I.im * phaseI n =
    phaseI n
  simp

theorem algebraMap_complex_eq (z : ℂ) :
    algebraMap ℂ (PhaseAlg n) z =
      algebraMap ℝ (PhaseAlg n) z.re + algebraMap ℝ (PhaseAlg n) z.im * phaseI n := rfl

theorem phaseEmb_C (r : ℝ) :
    phaseEmb n (MvPowerSeries.C r) = algebraMap ℂ (PhaseAlg n) (r : ℂ) := by
  rw [algebraMap_complex_eq, Complex.ofReal_re, Complex.ofReal_im, map_zero, zero_mul, add_zero,
    MvPowerSeries.c_eq_algebraMap, (phaseEmb n).commutes r]

/-- Complexification of a subfield `E ≤ PhaseFrac n` inside `PhaseAlg n`: `E(i)`. -/
def complexifySubfield (E : Subfield (PhaseFrac n)) : Subfield (PhaseAlg n) :=
  imaginaryBase E (fracToAlg n) (phaseI n)

theorem complexifySubfield_eq_adjoin (E : Subfield (PhaseFrac n)) :
    complexifySubfield n E = (IntermediateField.adjoin (E.map (fracToAlg n)) ({phaseI n} : Set (PhaseAlg n))).toSubfield :=
  rfl

theorem complexifySubfield_mono {E F : Subfield (PhaseFrac n)} (h : E ≤ F) :
    complexifySubfield n E ≤ complexifySubfield n F :=
  imaginaryBase_mono (fracToAlg n) h (phaseI n)

theorem complexifySubfield_sup (E F : Subfield (PhaseFrac n)) :
    complexifySubfield n (E ⊔ F) = complexifySubfield n E ⊔ complexifySubfield n F := by
  apply le_antisymm
  · apply insertRoot_le
    · rw [Subfield.map_sup]
      exact sup_le (le_trans (le_insertRoot _ _) le_sup_left) (le_trans (le_insertRoot _ _) le_sup_right)
    · exact le_sup_left (a := complexifySubfield n E) (b := complexifySubfield n F) (root_mem _ _)
  · exact sup_le (complexifySubfield_mono n le_sup_left) (complexifySubfield_mono n le_sup_right)

theorem complexifySubfield_complex_mem {E : Subfield (PhaseFrac n)}
    (hR : ∀ r : ℝ, algebraMap ℝ (PhaseFrac n) r ∈ E) (z : ℂ) :
    algebraMap ℂ (PhaseAlg n) z ∈ complexifySubfield n E := by
  rw [algebraMap_complex_eq]
  have hre : algebraMap ℝ (PhaseAlg n) z.re ∈ complexifySubfield n E := by
    have : algebraMap ℝ (PhaseAlg n) z.re = fracToAlg n (algebraMap ℝ (PhaseFrac n) z.re) :=
      IsScalarTower.algebraMap_apply ℝ (PhaseFrac n) (PhaseAlg n) z.re
    rw [this]
    exact imaginaryBase_mem (fracToAlg n) (phaseI n) (hR z.re)
  have him : algebraMap ℝ (PhaseAlg n) z.im ∈ complexifySubfield n E := by
    have : algebraMap ℝ (PhaseAlg n) z.im = fracToAlg n (algebraMap ℝ (PhaseFrac n) z.im) :=
      IsScalarTower.algebraMap_apply ℝ (PhaseFrac n) (PhaseAlg n) z.im
    rw [this]
    exact imaginaryBase_mem (fracToAlg n) (phaseI n) (hR z.im)
  exact (complexifySubfield n E).add_mem hre
    ((complexifySubfield n E).mul_mem him (root_mem _ _))

/-- Every element of `complexifySubfield n E` has unique real and imaginary parts in `E`. -/
theorem complexifySubfield_decomp {E : Subfield (PhaseFrac n)} {z : PhaseAlg n}
    (hz : z ∈ complexifySubfield n E) :
    ∃ a b : PhaseFrac n, a ∈ E ∧ b ∈ E ∧ z = fracToAlg n a + fracToAlg n b * phaseI n := by
  have hsq : (phaseI n) ^ 2 ∈ E.map (fracToAlg n) := by
    rw [phaseI_sq]; exact (E.map (fracToAlg n)).neg_mem (E.map (fracToAlg n)).one_mem
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hEq⟩ := quadratic_form hsq hz
  exact ⟨a, b, ha, hb, hEq⟩

theorem complexifySubfield_decomp_unique {a₁ b₁ a₂ b₂ : PhaseFrac n}
    (heq : fracToAlg n a₁ + fracToAlg n b₁ * phaseI n = fracToAlg n a₂ + fracToAlg n b₂ * phaseI n) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  by_cases hb : b₁ = b₂
  · subst hb
    have ha : fracToAlg n a₁ = fracToAlg n a₂ := add_right_cancel heq
    exact ⟨fracToAlg_injective n ha, rfl⟩
  · exfalso
    have hdiff : fracToAlg n (a₂ - a₁) = fracToAlg n (b₁ - b₂) * phaseI n := by
      rw [map_sub, map_sub]; linear_combination -heq
    have hne : fracToAlg n (b₁ - b₂) ≠ 0 := fun h0 =>
      hb (sub_eq_zero.mp (fracToAlg_injective n (h0.trans (map_zero _).symm)))
    apply imaginary_outside (fracToAlg n) (phaseI_sq n) (phase_real n) ((a₂ - a₁) / (b₁ - b₂))
    rw [map_div₀, hdiff, mul_div_cancel_left₀ _ hne]

/-- Real part / imaginary part polynomial identity: if a polynomial over `E.map fracToAlg`
vanishes at `a + b i`, it also vanishes at `a - b i`. -/
theorem aeval_conj_eq_zero {p : Polynomial (PhaseFrac n)}
    {a b : PhaseFrac n}
    (hp : Polynomial.aeval (fracToAlg n a + fracToAlg n b * phaseI n) (p.map (fracToAlg n)) = 0) :
    Polynomial.aeval (fracToAlg n a - fracToAlg n b * phaseI n) (p.map (fracToAlg n)) = 0 := by
  -- Define conjugation `σ` on `complexifySubfield n ⊤` fixing `fracToAlg` and sending `phaseI ↦ -phaseI`
  let T := complexifySubfield n ⊤
  have hmem : ∀ u v : PhaseFrac n, fracToAlg n u + fracToAlg n v * phaseI n ∈ T := fun u v =>
    T.add_mem (imaginaryBase_mem (fracToAlg n) (phaseI n) trivial)
      (T.mul_mem (imaginaryBase_mem (fracToAlg n) (phaseI n) trivial) (root_mem _ _))
  -- Prove by polynomial induction on `p` that `aeval (a + bi) p = u + vi` implies `aeval (a - bi) p = u - vi`
  have hconj : ∀ q : Polynomial (PhaseFrac n),
      ∃ u v : PhaseFrac n,
        Polynomial.aeval (fracToAlg n a + fracToAlg n b * phaseI n) (q.map (fracToAlg n)) =
          fracToAlg n u + fracToAlg n v * phaseI n ∧
        Polynomial.aeval (fracToAlg n a - fracToAlg n b * phaseI n) (q.map (fracToAlg n)) =
          fracToAlg n u - fracToAlg n v * phaseI n := by
    intro q
    induction q using Polynomial.induction_on with
    | C c =>
      refine ⟨c, 0, ?_, ?_⟩ <;> simp
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨u₁, v₁, hp₁, hm₁⟩ := h₁
      obtain ⟨u₂, v₂, hp₂, hm₂⟩ := h₂
      refine ⟨u₁ + u₂, v₁ + v₂, ?_, ?_⟩
      · simp only [Polynomial.map_add, map_add, hp₁, hp₂]; ring
      · simp only [Polynomial.map_add, map_add, hm₁, hm₂]; ring
    | monomial k c _ =>
      have hpow : ∀ m : ℕ, ∃ u v : PhaseFrac n,
          (fracToAlg n a + fracToAlg n b * phaseI n) ^ m = fracToAlg n u + fracToAlg n v * phaseI n ∧
          (fracToAlg n a - fracToAlg n b * phaseI n) ^ m = fracToAlg n u - fracToAlg n v * phaseI n := by
        intro m
        induction m with
        | zero => exact ⟨1, 0, by simp, by simp⟩
        | succ m ihm =>
          obtain ⟨u, v, hup, hum⟩ := ihm
          refine ⟨u * a - v * b, u * b + v * a, ?_, ?_⟩
          · rw [pow_succ, hup, map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
            linear_combination (fracToAlg n v * fracToAlg n b) * phaseI_sq n
          · rw [pow_succ, hum, map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
            linear_combination (fracToAlg n v * fracToAlg n b) * phaseI_sq n
      obtain ⟨u, v, hup, hum⟩ := hpow (k + 1)
      refine ⟨c * u, c * v, ?_, ?_⟩
      · simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_self, RingHom.id_apply, hup]
        ring
      · simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_self, RingHom.id_apply, hum]
        ring
  obtain ⟨u, v, hup, hum⟩ := hconj p
  have hzero : fracToAlg n u + fracToAlg n v * phaseI n = fracToAlg n 0 + fracToAlg n 0 * phaseI n := by
    rw [← hup, hp]; simp
  obtain ⟨rfl, rfl⟩ := complexifySubfield_decomp_unique n hzero
  rw [hum]; simp

/-- Relative algebraic closedness lifts from real subfields `E ≤ F ≤ PhaseFrac n` to their
complexifications `E(i) ≤ F(i) ≤ PhaseAlg n`. -/
theorem complexify_rel_alg_closed {E F : Subfield (PhaseFrac n)} (_hle : E ≤ F)
    (hclosed : let _ : Algebra (↥E) (PhaseFrac n) := RingHom.toAlgebra E.subtype
      ∀ x : PhaseFrac n, x ∈ F → IsAlgebraic (↥E) x → x ∈ E) :
    let _ : Algebra (↥(complexifySubfield n E)) (PhaseAlg n) :=
      RingHom.toAlgebra (complexifySubfield n E).subtype
    ∀ z : PhaseAlg n, z ∈ complexifySubfield n F →
      IsAlgebraic (↥(complexifySubfield n E)) z → z ∈ complexifySubfield n E := by
  intro _ z hzF hzAlg
  obtain ⟨a, b, haF, hbF, rfl⟩ := complexifySubfield_decomp n hzF
  -- Since `E(i) / E.map fracToAlg` is algebraic (degree 2), `z` is algebraic over `E.map fracToAlg`
  let E' := E.map (fracToAlg n)
  let _ : Algebra (↥E') (PhaseAlg n) := RingHom.toAlgebra E'.subtype
  let _ : Algebra (↥E') (↥(complexifySubfield n E)) :=
    RingHom.toAlgebra (Subfield.inclusion (le_insertRoot E' (phaseI n)))
  have htower : IsScalarTower (↥E') (↥(complexifySubfield n E)) (PhaseAlg n) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hEi_int : Algebra.IsIntegral (↥E') (↥(complexifySubfield n E)) := by
    constructor
    intro w
    have hsq : (phaseI n) ^ 2 ∈ E' := by rw [phaseI_sq]; exact E'.neg_mem E'.one_mem
    obtain ⟨u, hu, v, hv, hw⟩ := quadratic_form hsq w.2
    have h2E' : (2 : PhaseAlg n) ∈ E' := by
      rw [← one_add_one_eq_two]; exact E'.add_mem E'.one_mem E'.one_mem
    let p : Polynomial (↥E') :=
      Polynomial.X ^ 2 - Polynomial.C (⟨2 * u, E'.mul_mem h2E' hu⟩ : ↥E') * Polynomial.X +
      Polynomial.C (⟨u ^ 2 + v ^ 2, E'.add_mem (E'.pow_mem hu 2) (E'.pow_mem hv 2)⟩ : ↥E')
    refine ⟨p, ?_, ?_⟩
    · have hmon : p.Monic := by
        have hlt : (Polynomial.C (⟨u ^ 2 + v ^ 2, E'.add_mem (E'.pow_mem hu 2) (E'.pow_mem hv 2)⟩ : ↥E') -
            Polynomial.C (⟨2 * u, E'.mul_mem h2E' hu⟩ : ↥E') * Polynomial.X).degree <
            (Polynomial.X ^ 2 : Polynomial (↥E')).degree := by
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
          · exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
              (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le le_rfl) (by simp))
        have hpeq : p = Polynomial.X ^ 2 +
            (Polynomial.C (⟨u ^ 2 + v ^ 2, E'.add_mem (E'.pow_mem hu 2) (E'.pow_mem hv 2)⟩ : ↥E') -
            Polynomial.C (⟨2 * u, E'.mul_mem h2E' hu⟩ : ↥E') * Polynomial.X) := by
          dsimp only [p]; ring
        rw [hpeq]
        exact (Polynomial.monic_X_pow 2).add_of_left hlt
      exact hmon
    · apply Subtype.ext
      simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      change (w : PhaseAlg n) ^ 2 - (2 * u) * (w : PhaseAlg n) + (u ^ 2 + v ^ 2) = 0
      rw [hw]
      linear_combination (v ^ 2) * phaseI_sq n
  have hz_E'_int : IsIntegral (↥E') (fracToAlg n a + fracToAlg n b * phaseI n) :=
    @isIntegral_trans (↥E') (↥(complexifySubfield n E)) (PhaseAlg n) _ _ _ _ _ _
      htower hEi_int (fracToAlg n a + fracToAlg n b * phaseI n) hzAlg.isIntegral
  have hz_E' : IsAlgebraic (↥E') (fracToAlg n a + fracToAlg n b * phaseI n) :=
    hz_E'_int.isAlgebraic
  -- Pull back an annihilating polynomial of `z` from `E'` to `E`
  obtain ⟨q, hq0, hqz⟩ := hz_E'
  let fE : ↥E →+* ↥E' :=
    { toFun := fun x => ⟨fracToAlg n x.1, Subfield.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let eE : ↥E ≃+* ↥E' := RingEquiv.ofBijective fE
    ⟨fun x y h => Subtype.ext (fracToAlg_injective n (congrArg Subtype.val h)),
     fun ⟨_, hx⟩ => by
       obtain ⟨x, hxE, rfl⟩ := Subfield.mem_map.mp hx
       exact ⟨⟨x, hxE⟩, rfl⟩⟩
  let qE : Polynomial (↥E) := q.map eE.symm.toRingHom
  have hqE0 : qE ≠ 0 := by
    intro h0
    apply hq0
    have := congrArg (Polynomial.map eE.toRingHom) h0
    simpa [qE, Polynomial.map_map] using this
  let qF : Polynomial (PhaseFrac n) := qE.map E.subtype
  have hqF_map : qF.map (fracToAlg n) = q.map E'.subtype := by
    simp only [qF, qE, Polynomial.map_map]
    congr 1
    ext x
    change fracToAlg n (eE.symm x).1 = x.1
    exact congrArg Subtype.val (eE.apply_symm_apply x)
  have hz_qF : Polynomial.aeval (fracToAlg n a + fracToAlg n b * phaseI n) (qF.map (fracToAlg n)) = 0 := by
    rw [hqF_map]
    change Polynomial.eval₂ (RingHom.id (PhaseAlg n)) (fracToAlg n a + fracToAlg n b * phaseI n)
      (q.map E'.subtype) = 0
    rw [Polynomial.eval₂_map]
    exact hqz
  have hconj_zero := aeval_conj_eq_zero n hz_qF
  have hconj_E' : IsAlgebraic (↥E') (fracToAlg n a - fracToAlg n b * phaseI n) := by
    refine ⟨q, hq0, ?_⟩
    rw [hqF_map] at hconj_zero
    change Polynomial.eval₂ (RingHom.id (PhaseAlg n)) (fracToAlg n a - fracToAlg n b * phaseI n)
      (q.map E'.subtype) = 0 at hconj_zero
    rw [Polynomial.eval₂_map] at hconj_zero
    exact hconj_zero
  -- Hence `2 * a = z + z̄` and `-(2b)^2 = (z - z̄)^2` are algebraic over `E'`, so `a, b` are algebraic over `E`!
  have h2E' : (2 : PhaseAlg n) ∈ E' := by
    rw [← one_add_one_eq_two]; exact E'.add_mem E'.one_mem E'.one_mem
  have h2a_alg : IsAlgebraic (↥E') (fracToAlg n (2 * a)) := by
    have hsum := IsIntegral.add hz_E'_int hconj_E'.isIntegral
    have heq : fracToAlg n (2 * a) =
        (fracToAlg n a + fracToAlg n b * phaseI n) + (fracToAlg n a - fracToAlg n b * phaseI n) := by
      rw [map_mul, map_ofNat]; ring
    rw [heq]
    exact hsum.isAlgebraic
  have ha_alg_E' : IsAlgebraic (↥E') (fracToAlg n a) := by
    have h2inv : (2⁻¹ : PhaseAlg n) ∈ E' := E'.inv_mem h2E'
    have hmul := IsIntegral.mul (isIntegral_algebraMap (x := (⟨2⁻¹, h2inv⟩ : ↥E'))) h2a_alg.isIntegral
    have heq : fracToAlg n a = (2⁻¹ : PhaseAlg n) * fracToAlg n (2 * a) := by
      rw [map_mul, map_ofNat]; field_simp
    rw [heq]
    exact hmul.isAlgebraic
  have h4b2_alg : IsAlgebraic (↥E') (fracToAlg n (4 * b ^ 2)) := by
    have hdiff := IsIntegral.pow (IsIntegral.sub hz_E'_int hconj_E'.isIntegral) 2
    have hneg := IsIntegral.neg hdiff
    have heq : fracToAlg n (4 * b ^ 2) =
        -((fracToAlg n a + fracToAlg n b * phaseI n) - (fracToAlg n a - fracToAlg n b * phaseI n)) ^ 2 := by
      rw [map_mul, map_ofNat, map_pow]
      linear_combination (4 * (fracToAlg n b) ^ 2) * phaseI_sq n
    rw [heq]
    exact hneg.isAlgebraic
  have hb2_alg_E' : IsAlgebraic (↥E') (fracToAlg n (b ^ 2)) := by
    have h4inv : (4⁻¹ : PhaseAlg n) ∈ E' := E'.inv_mem (show (4 : PhaseAlg n) ∈ E' by
      simpa [show (4 : PhaseAlg n) = 2 * 2 by norm_num] using E'.mul_mem h2E' h2E')
    have hmul := IsIntegral.mul (isIntegral_algebraMap (x := (⟨4⁻¹, h4inv⟩ : ↥E'))) h4b2_alg.isIntegral
    have heq : fracToAlg n (b ^ 2) = (4⁻¹ : PhaseAlg n) * fracToAlg n (4 * b ^ 2) := by
      rw [map_mul, map_ofNat]; field_simp
    rw [heq]
    exact hmul.isAlgebraic
  -- Pull back algebraicity from `E'` in `PhaseAlg n` to `E` in `PhaseFrac n`
  let _ : Algebra (↥E) (PhaseFrac n) := RingHom.toAlgebra E.subtype
  have pull_alg : ∀ x : PhaseFrac n, IsAlgebraic (↥E') (fracToAlg n x) → IsAlgebraic (↥E) x := by
    intro x ⟨r, hr0, hrx⟩
    refine ⟨r.map eE.symm.toRingHom, ?_, ?_⟩
    · intro h0
      apply hr0
      have := congrArg (Polynomial.map eE.toRingHom) h0
      simpa [Polynomial.map_map] using this
    · apply fracToAlg_injective n
      rw [map_zero, ← hrx, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [Polynomial.hom_eval₂]
      congr 1
      ext y
      exact congrArg Subtype.val (eE.apply_symm_apply y)
  have haE : a ∈ E := hclosed a haF (pull_alg a ha_alg_E')
  have hb_alg : IsAlgebraic (↥E) b := by
    have hb2_alg : IsAlgebraic (↥E) (b ^ 2) := pull_alg (b ^ 2) hb2_alg_E'
    have hb2E : b ^ 2 ∈ E := hclosed (b ^ 2) (F.pow_mem hbF 2) hb2_alg
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := PhaseFrac n) (⟨b ^ 2, hb2E⟩ : ↥E)
  have hbE : b ∈ E := hclosed b hbF hb_alg
  exact (complexifySubfield n E).add_mem
    (imaginaryBase_mem (fracToAlg n) (phaseI n) haE)
    ((complexifySubfield n E).mul_mem (imaginaryBase_mem (fracToAlg n) (phaseI n) hbE) (root_mem _ _))

/-! ### Part 2: Identification of `lineField ℂ` and `pathField ℂ` with `complexifySubfield` -/

theorem lineField_complex_eq (c : Vars n → R n) :
    (lineField ℂ (phaseEmb n).toRingHom c).toSubfield =
      complexifySubfield n (lineField ℝ (algebraMap (R n) (PhaseFrac n)) c).toSubfield := by
  let L_R := lineField ℝ (algebraMap (R n) (PhaseFrac n)) c
  let L_C := lineField ℂ (phaseEmb n).toRingHom c
  apply le_antisymm
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨z, rfl⟩
      exact complexifySubfield_complex_mem n (fun r => L_R.algebraMap_mem r) z
    · rintro _ ⟨i, rfl⟩
      exact imaginaryBase_mem (fracToAlg n) (phaseI n)
        (IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i))
  · apply insertRoot_le
    · rintro _ ⟨x, hx, rfl⟩
      change x ∈ L_R at hx
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
      | algebraMap r =>
        have : fracToAlg n (algebraMap ℝ (PhaseFrac n) r) = algebraMap ℂ (PhaseAlg n) (r : ℂ) := by
          rw [algebraMap_complex_eq, Complex.ofReal_re, Complex.ofReal_im, map_zero, zero_mul, add_zero]
          exact (IsScalarTower.algebraMap_apply ℝ (PhaseFrac n) (PhaseAlg n) r).symm
        rw [this]
        exact L_C.algebraMap_mem (r : ℂ)
      | add x y _ _ h1 h2 => rw [map_add]; exact L_C.add_mem h1 h2
      | mul x y _ _ h1 h2 => rw [map_mul]; exact L_C.mul_mem h1 h2
      | inv x _ h1 => rw [map_inv₀]; exact L_C.inv_mem h1
    · rw [← algebraMap_complex_I n]
      exact L_C.algebraMap_mem Complex.I

theorem pathField_complex_eq (c : Vars n → R n) (q : ℕ) (P : Path n) :
    (pathField ℂ (phaseEmb n).toRingHom c q P).toSubfield =
      complexifySubfield n (pathField ℝ (algebraMap (R n) (PhaseFrac n)) c q P).toSubfield := by
  let P_R := pathField ℝ (algebraMap (R n) (PhaseFrac n)) c q P
  let P_C := pathField ℂ (phaseEmb n).toRingHom c q P
  apply le_antisymm
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨z, rfl⟩
      exact complexifySubfield_complex_mem n (fun r => P_R.algebraMap_mem r) z
    · rintro _ (⟨i, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact imaginaryBase_mem (fracToAlg n) (phaseI n)
          (IntermediateField.subset_adjoin ℝ _ (Or.inl (Set.mem_range_self i)))
      · exact imaginaryBase_mem (fracToAlg n) (phaseI n)
          (IntermediateField.subset_adjoin ℝ _ (Or.inr ⟨x, hx, rfl⟩))
  · apply insertRoot_le
    · rintro _ ⟨x, hx, rfl⟩
      change x ∈ P_R at hx
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩ | ⟨f, hf, rfl⟩
        · exact IntermediateField.subset_adjoin ℂ _ (Or.inl (Set.mem_range_self i))
        · exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨f, hf, rfl⟩)
      | algebraMap r =>
        have : fracToAlg n (algebraMap ℝ (PhaseFrac n) r) = algebraMap ℂ (PhaseAlg n) (r : ℂ) := by
          rw [algebraMap_complex_eq, Complex.ofReal_re, Complex.ofReal_im, map_zero, zero_mul, add_zero]
          exact (IsScalarTower.algebraMap_apply ℝ (PhaseFrac n) (PhaseAlg n) r).symm
        rw [this]
        exact P_C.algebraMap_mem (r : ℂ)
      | add x y _ _ h1 h2 => rw [map_add]; exact P_C.add_mem h1 h2
      | mul x y _ _ h1 h2 => rw [map_mul]; exact P_C.mul_mem h1 h2
      | inv x _ h1 => rw [map_inv₀]; exact P_C.inv_mem h1
    · rw [← algebraMap_complex_I n]
      exact P_C.algebraMap_mem Complex.I

/-- Complexified relative algebraic closedness at every individually nonalgebraic contact (`single_nonalg_reg`). -/
theorem nonalg_step_closed_C {q : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (h : Valid (q + 1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (ht : AlgebraicIndependent ℝ (P.p (q + 1))) :
    let F := (pathField ℂ (phaseEmb n).toRingHom c q P).toSubfield
    let _ : Algebra (↥F) (PhaseAlg n) := RingHom.toAlgebra F.subtype
    ∀ z : PhaseAlg n, z ∈ (pathField ℂ (phaseEmb n).toRingHom c (q + 1) P).toSubfield →
      IsAlgebraic (↥F) z → z ∈ F := by
  intro F _ z hz hzAlg
  have hreal := nonalgebraic_step_closed (PhaseFrac n) h he ha hc ht
  have hle : (pathField ℝ (algebraMap (R n) (PhaseFrac n)) c q P).toSubfield ≤
      (pathField ℝ (algebraMap (R n) (PhaseFrac n)) c (q + 1) P).toSubfield :=
    path_mono ℝ (algebraMap (R n) (PhaseFrac n)) c (Nat.le_succ q)
  have hlift := complexify_rel_alg_closed n hle hreal
  have hEq0 : F = complexifySubfield n (pathField ℝ (algebraMap (R n) (PhaseFrac n)) c q P).toSubfield :=
    pathField_complex_eq n c q P
  have hEq1 := pathField_complex_eq n c (q + 1) P
  rw [hEq1] at hz
  have hgen : ∀ (F' : Subfield (PhaseAlg n)) (hF' : F' = complexifySubfield n (pathField ℝ (algebraMap (R n) (PhaseFrac n)) c q P).toSubfield),
      let _ : Algebra (↥F') (PhaseAlg n) := RingHom.toAlgebra F'.subtype
      IsAlgebraic (↥F') z → z ∈ F' := by
    rintro F' rfl _ hzA
    exact hlift z hz hzA
  exact hgen F hEq0 hzAlg

/-! ### Part 3: Intrinsic ray field, path reversal, and associative path splitting over `ℂ` -/

/-- Two ray charts for the same formal ray (even with different anchors `p₁ = p₂ + s • u` and
different coordinate axes `e₁, e₂`) generate the EXACT same `lineField ℂ`. -/
theorem lineField_eq_of_ray {p₁ p₂ u : V n} {e₁ e₂ : Axes n} {c₁ c₂ : Vars n → R n} {s : R n}
    (hp : p₂ = p₁ + s • u)
    (h1 : constantCoeff (u (e₁ none)) ≠ 0)
    (ha1 : ∀ i, u (e₁ (some i)) = c₁ (.inl i) * u (e₁ none) ∧
      p₁ (e₁ (some i)) = c₁ (.inr i) + c₁ (.inl i) * p₁ (e₁ none))
    (h2 : constantCoeff (u (e₂ none)) ≠ 0)
    (ha2 : ∀ i, u (e₂ (some i)) = c₂ (.inl i) * u (e₂ none) ∧
      p₂ (e₂ (some i)) = c₂ (.inr i) + c₂ (.inl i) * p₂ (e₂ none)) :
    (lineField ℂ (phaseEmb n).toRingHom c₁).toSubfield =
      (lineField ℂ (phaseEmb n).toRingHom c₂).toSubfield := by
  -- Use `ray_coordinates_mem` in both directions over `PhaseFrac n`, then apply `complexifySubfield`
  rw [lineField_complex_eq, lineField_complex_eq]
  congr 1
  let ι := algebraMap (R n) (PhaseFrac n)
  have inj : Function.Injective ι := IsFractionRing.injective (R n) (PhaseFrac n)
  have hle_dir : ∀ {pA pB : V n} {eA eB : Axes n} {cA cB : Vars n → R n} {t : R n},
      pB = pA + t • u →
      constantCoeff (u (eA none)) ≠ 0 →
      (∀ i, u (eA (some i)) = cA (.inl i) * u (eA none) ∧
        pA (eA (some i)) = cA (.inr i) + cA (.inl i) * pA (eA none)) →
      constantCoeff (u (eB none)) ≠ 0 →
      (∀ i, u (eB (some i)) = cB (.inl i) * u (eB none) ∧
        pB (eB (some i)) = cB (.inr i) + cB (.inl i) * pB (eB none)) →
      (lineField ℝ ι cB).toSubfield ≤ (lineField ℝ ι cA).toSubfield := by
    intro pA pB eA eB cA cB t hpB hA haA hB haB
    let FA := (lineField ℝ ι cA).toSubfield
    have hsc : Scaled ι FA (scale ι u eA) u :=
      scale_rational_direction (K := ℝ) inj hA (fun i => (haA i).1)
    have hx : scale ι u eA ≠ 0 := left_ne_zero_of_mul
      ((scale_components inj hA (fun i => (haA i).1)).1.trans_ne one_ne_zero)
    have hancA : Anchored ι FA pA u :=
      initial_anchor hA haA (fun i => IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i))
    have hancB : Anchored ι FA pB u := by
      obtain ⟨r, hr⟩ := hancA
      refine ⟨r - t, ?_⟩
      have heq : pB + (r - t) • u = pA + r • u := by
        rw [hpB, sub_smul]; abel
      rw [heq]
      exact hr
    have hmem := ray_coordinates_mem inj hancB hsc hx hB haB
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r, rfl⟩
      exact (lineField ℝ ι cA).algebraMap_mem r
    · rintro _ ⟨i, rfl⟩
      exact hmem i
  apply le_antisymm
  · exact hle_dir (t := -s) (by rw [hp, neg_smul, add_neg_cancel_right]) h2 ha2 h1 ha1
  · exact hle_dir hp h1 ha1 h2 ha2

/-- Path reversal preserves `pathField ℂ`. -/
theorem pathField_reverse_C {q : ℕ} {P : Path n} {e b : Axes n} {c d : Vars n → R n}
    (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (b none)) ≠ 0)
    (hd : ∀ i, P.u q (b (some i)) = d (.inl i) * P.u q (b none) ∧
      P.p q (b (some i)) = d (.inr i) + d (.inl i) * P.p q (b none)) :
    (pathField ℂ (phaseEmb n).toRingHom c q P).toSubfield =
      (pathField ℂ (phaseEmb n).toRingHom d q (P.back q)).toSubfield := by
  rw [pathField_complex_eq, pathField_complex_eq]
  exact congrArg (complexifySubfield n) (congrArg IntermediateField.toSubfield
    (reversed_field (PhaseFrac n) h he ha hb hd).1)

/-- Slicing a valid path at cut `k ≤ q` splits `pathField ℂ` as a supremum of the prefix and suffix fields. -/
theorem pathField_split_C {q k : ℕ} {P : Path n} {e b : Axes n} {c d : Vars n → R n}
    (h : Valid q P) (hk : k ≤ q)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u k (b none)) ≠ 0)
    (hd : ∀ i, P.u k (b (some i)) = d (.inl i) * P.u k (b none) ∧
      P.p k (b (some i)) = d (.inr i) + d (.inl i) * P.p k (b none)) :
    (pathField ℂ (phaseEmb n).toRingHom c q P).toSubfield =
      (pathField ℂ (phaseEmb n).toRingHom c k P).toSubfield ⊔
      (pathField ℂ (phaseEmb n).toRingHom d (q - k) (P.suffix k)).toSubfield := by
  rw [pathField_complex_eq, pathField_complex_eq, pathField_complex_eq, ← complexifySubfield_sup]
  congr 1
  let ι := algebraMap (R n) (PhaseFrac n)
  let F_all := (pathField ℝ ι c q P).toSubfield
  let F_L := (pathField ℝ ι c k P).toSubfield
  let F_R := (pathField ℝ ι d (q - k) (P.suffix k)).toSubfield
  have inj : Function.Injective ι := IsFractionRing.injective (R n) (PhaseFrac n)
  -- The ray coordinates `d` at cut `k` belong to `F_L`
  have hd_in_FL : ∀ i, ι (d i) ∈ F_L := by
    have hrev := (reversed_field (PhaseFrac n) (h.prefix hk) he ha hb hd).1
    intro i
    have hi_rev : ι (d i) ∈ pathField ℝ ι d k (P.back k) :=
      line_le_path (IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i))
    change ι (d i) ∈ pathField ℝ ι c k P
    rw [hrev]
    exact hi_rev
  apply le_antisymm
  · -- `F_all ≤ F_L ⊔ F_R`
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r, rfl⟩
      exact le_sup_left (a := F_L) (b := F_R) ((pathField ℝ ι c k P).algebraMap_mem r)
    · rintro _ (⟨i, rfl⟩ | ⟨x, ⟨i, hiq, hmark⟩, rfl⟩)
      · exact le_sup_left (a := F_L) (b := F_R)
          (IntermediateField.subset_adjoin ℝ _ (Or.inl (Set.mem_range_self i)))
      · by_cases hik : i < k
        · exact le_sup_left (a := F_L) (b := F_R)
            (IntermediateField.subset_adjoin ℝ _ (Or.inr ⟨x, ⟨i, hik, hmark⟩, rfl⟩))
        · have hsub : i - k < q - k := by omega
          have heq_idx : k + (i - k) = i := by omega
          have hmark' : (∃ j, (P.suffix k).p (i - k + 1) j = x) ∨
              ∃ is, ((P.suffix k).graph (i - k)).jet ((P.suffix k).p (i - k + 1)) is = x := by
            simp only [Path.suffix, show k + (i - k + 1) = i + 1 by omega, heq_idx]
            exact hmark
          exact le_sup_right (a := F_L) (b := F_R)
            (IntermediateField.subset_adjoin ℝ _ (Or.inr ⟨x, ⟨i - k, hsub, hmark'⟩, rfl⟩))
  · -- `F_L ⊔ F_R ≤ F_all`
    refine sup_le (path_mono ℝ ι c hk) ?_
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r, rfl⟩
      exact (pathField ℝ ι c q P).algebraMap_mem r
    · rintro _ (⟨i, rfl⟩ | ⟨x, ⟨i, hi, hmark⟩, rfl⟩)
      · exact path_mono ℝ ι c hk (hd_in_FL i)
      · have hmark' : (∃ j, P.p (k + i + 1) j = x) ∨
            ∃ is, (P.graph (k + i)).jet (P.p (k + i + 1)) is = x := by
          simp only [Path.suffix, ← Nat.add_assoc] at hmark
          exact hmark
        exact IntermediateField.subset_adjoin ℝ _ (Or.inr ⟨x, ⟨k + i, by omega, hmark'⟩, rfl⟩)

end AmbientField

end Ivrii.Formal
