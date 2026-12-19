module
public import TwoTermWeylLawLean.R9Ivrii.Descent
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## One-sheet square-class descent against a tower (§5.3, §13.4)

Implements Lemma `lem:tower` (and its §13.4 extension permitting regular steps)
purely algebraically via an equivariant subgroup filtration and Vandermonde
descent. -/

@[expose] public section
noncomputable section
open Equiv
namespace Ivrii.Formal

section PermHelpers

/-- For `m ≥ 3` and any `i, j`, there exists a third index `l` distinct from both. -/
theorem exists_third {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} :
    ∃ l : Fin m, l ≠ i ∧ l ≠ j := by
  have hcard : ({i, j} : Finset (Fin m)).card < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact Finset.card_le_two.trans_lt (by omega)
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl.1, hl.2⟩

/-- Explicit 3-cycle sending `(i, j, l)` to `(j, l, i)` for pairwise distinct `i, j, l`. -/
def cycleStep {m : ℕ} (i j l : Fin m) : Perm (Fin m) :=
  swap i j * swap j l

theorem cycleStep_first {m : ℕ} {i j l : Fin m} (hij : i ≠ j) (hil : i ≠ l) :
    cycleStep i j l i = j := by
  simp [cycleStep, swap_apply_of_ne_of_ne hij hil]

theorem cycleStep_second {m : ℕ} {i j l : Fin m} (hil : i ≠ l) (hjl : j ≠ l) :
    cycleStep i j l j = l := by
  simp [cycleStep, swap_apply_of_ne_of_ne hil.symm hjl.symm]

/-- Any homomorphism from `Perm (Fin r)` (`r ≥ 3`) to a commutative group
that is trivial on `Stab(0)` is identically trivial. -/
theorem perm_hom_eq_one_of_stab_zero {r : ℕ} (hr : 3 ≤ r) {G : Type*} [CommGroup G]
    (χ : Perm (Fin r) →* G)
    (hstab : ∀ σ : Perm (Fin r), σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → χ σ = 1) :
    ∀ σ : Perm (Fin r), χ σ = 1 := by
  let a : Fin r := ⟨1, by omega⟩
  let b : Fin r := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hbase : χ (swap a b) = 1 := by
    apply hstab
    apply swap_apply_of_ne_of_ne <;> simp [a, b]
  have hswap : ∀ x y : Fin r, x ≠ y → χ (swap x y) = 1 := by
    intro x y hxy
    obtain ⟨τ, hτ⟩ := isConj_iff.mp (Perm.isConj_swap hxy hab)
    have h1 : χ (swap a b) = χ (τ * swap x y * τ⁻¹) := congrArg χ hτ.symm
    rw [hbase, map_mul, map_mul, map_inv, mul_comm (χ τ), mul_assoc, mul_inv_cancel, mul_one] at h1
    exact h1.symm
  intro σ
  induction σ using Perm.swap_induction_on with
  | one => exact map_one χ
  | swap_mul f x y hxy ih =>
    rw [map_mul, hswap x y hxy, one_mul, ih]

end PermHelpers

section VandermondeHelper

/-- For an injective tuple `x : Fin m → M` and nonzero `w : Fin m → M` over a field,
some power sum `∑ i, (x i)^h * w i` is nonzero. -/
theorem exists_vandermonde_sum_ne_zero {m : ℕ} {M : Type*} [Field M]
    {x w : Fin m → M} (hx : Function.Injective x) (hw : ∃ i, w i ≠ 0) :
    ∃ h : Fin m, ∑ i : Fin m, x i ^ (h : ℕ) * w i ≠ 0 := by
  by_contra hall
  push Not at hall
  have hmul : (Matrix.vandermonde x).transpose.mulVec w = 0 := by
    ext h
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde] using hall h
  have hdet : (Matrix.vandermonde x).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hw0 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  obtain ⟨i, hi⟩ := hw
  exact hi (congrFun hw0 i)

end VandermondeHelper

section StepTypes

variable {M : Type} [Field M]

theorem units_inv_coe {N : Subfield M} (u : Nˣ) :
    ((u⁻¹ : Nˣ).1 : M) = ((u : Nˣ).1 : M)⁻¹ :=
  congrArg Subtype.val (Units.val_inv_eq_inv_val u)

/-- Simple `S_r`-sheet (`r ≥ 3`): a subfield fixed by `Stab(0)` under an `S_r`-action
with fixed field `F` preserves squares from `F`. -/
theorem preservesSquares_of_sym_sheet {r : ℕ} (hr : 3 ≤ r) {F P : Subfield M}
    (hFP : F ≤ P) (ρ : Perm (Fin r) →* (M ≃+* M))
    (hfixF : ∀ z : M, (∀ σ : Perm (Fin r), ρ σ z = z) → z ∈ F)
    (hfixP : ∀ z ∈ P, ∀ σ : Perm (Fin r), σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z)
    (hFfix : ∀ z ∈ F, ∀ σ : Perm (Fin r), ρ σ z = z) :
    PreservesSquares F P := by
  refine ⟨hFP, fun y hy hy2 => ?_⟩
  by_cases h0 : y = 0
  · rw [h0]; exact F.zero_mem
  have hsign : ∀ σ : Perm (Fin r), ρ σ y = y ∨ ρ σ y = -y := by
    intro σ
    have hsq : (ρ σ y) ^ 2 = y ^ 2 := by
      rw [← map_pow, hFfix _ hy2 σ]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  let χfun : Perm (Fin r) → Mˣ := fun σ =>
    Units.mk0 (ρ σ y / y) (div_ne_zero ((map_ne_zero (ρ σ)).mpr h0) h0)
  have hχval : ∀ σ, (χfun σ : M) = ρ σ y / y := fun _ => rfl
  have hχmul : ∀ σ τ, χfun (σ * τ) = χfun σ * χfun τ := by
    intro σ τ
    apply Units.ext
    simp only [Units.val_mul, hχval, map_mul]
    change ρ σ (ρ τ y) / y = ρ σ y / y * (ρ τ y / y)
    rcases hsign τ with hτ | hτ
    · rw [hτ]
      field_simp [h0]
    · rw [hτ, map_neg]
      field_simp [h0]
  let χ : Perm (Fin r) →* Mˣ :=
    { toFun := χfun
      map_one' := by
        apply Units.ext
        simp [hχval, h0]
      map_mul' := hχmul }
  have hstab : ∀ σ : Perm (Fin r), σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → χ σ = 1 := by
    intro σ hσ
    apply Units.ext
    simp [χ, hχval, hfixP y hy σ hσ, h0]
  have hall := perm_hom_eq_one_of_stab_zero hr χ hstab
  apply hfixF
  intro σ
  have h1 : ρ σ y / y = 1 := congrArg Units.val (hall σ)
  exact (div_eq_one_iff_eq h0).mp h1

/-- Every element of `adjoin F {s}` with `s^2 ∈ F` has the form `p + q * s` with `p, q ∈ F`. -/
theorem mem_adjoin_sqrt {F : Subfield M} {s : M} (hs2 : s ^ 2 ∈ F) {w : M}
    (hw : w ∈ (IntermediateField.adjoin F ({s} : Set M)).toSubfield) :
    ∃ p ∈ F, ∃ q ∈ F, w = p + q * s := by
  let S : Set M := {z | ∃ p ∈ F, ∃ q ∈ F, z = p + q * s}
  have hSub : ∀ z ∈ S, ∀ z' ∈ S, z + z' ∈ S ∧ z * z' ∈ S ∧ -z ∈ S := by
    rintro _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ _ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
    refine ⟨⟨p₁ + p₂, F.add_mem hp₁ hp₂, q₁ + q₂, F.add_mem hq₁ hq₂, by ring⟩,
      ⟨p₁ * p₂ + q₁ * q₂ * s ^ 2,
        F.add_mem (F.mul_mem hp₁ hp₂) (F.mul_mem (F.mul_mem hq₁ hq₂) hs2),
       p₁ * q₂ + q₁ * p₂, F.add_mem (F.mul_mem hp₁ hq₂) (F.mul_mem hq₁ hp₂), by ring⟩,
      ⟨-p₁, F.neg_mem hp₁, -q₁, F.neg_mem hq₁, by ring⟩⟩
  have hInv : ∀ z ∈ S, z⁻¹ ∈ S := by
    rintro z ⟨p, hp, q, hq, rfl⟩
    by_cases hs : s ∈ F
    · refine ⟨(p + q * s)⁻¹, F.inv_mem (F.add_mem hp (F.mul_mem hq hs)), 0, F.zero_mem, by ring⟩
    · by_cases hzero : p + q * s = 0
      · rw [hzero, inv_zero]
        exact ⟨0, F.zero_mem, 0, F.zero_mem, by ring⟩
      · have hd : p ^ 2 - q ^ 2 * s ^ 2 ≠ 0 := by
          intro h0
          have hq0 : q = 0 := by
            by_contra hqne
            have h1 : (p + q * s) * (p - q * s) = 0 := by linear_combination h0
            rcases mul_eq_zero.mp h1 with h1 | h1
            · exact hzero h1
            · apply hs
              have : s = p / q := by field_simp [hqne]; linear_combination -h1
              rw [this]; exact F.div_mem hp hq
          rw [hq0] at hzero
          simp only [zero_mul, add_zero] at hzero
          exact hzero (by rw [hq0] at h0; simpa using h0)
        have hdm : p ^ 2 - q ^ 2 * s ^ 2 ∈ F :=
          F.sub_mem (F.pow_mem hp 2) (F.mul_mem (F.pow_mem hq 2) hs2)
        refine ⟨p / (p ^ 2 - q ^ 2 * s ^ 2), F.div_mem hp hdm,
          -q / (p ^ 2 - q ^ 2 * s ^ 2), F.div_mem (F.neg_mem hq) hdm, ?_⟩
        apply inv_eq_of_mul_eq_one_right
        field_simp [hd]
        ring
  let K' : Subfield M :=
    { carrier := S
      add_mem' := fun hx hy => (hSub _ hx _ hy).1
      zero_mem' := ⟨0, F.zero_mem, 0, F.zero_mem, by ring⟩
      neg_mem' := fun hx => (hSub _ hx _ hx).2.2
      mul_mem' := fun hx hy => (hSub _ hx _ hy).2.1
      one_mem' := ⟨1, F.one_mem, 0, F.zero_mem, by ring⟩
      inv_mem' := hInv }
  have hle : (IntermediateField.adjoin F ({s} : Set M)).toSubfield ≤ K' := by
    rw [IntermediateField.adjoin_toSubfield]
    rw [Subfield.closure_le]
    rintro z (⟨a, rfl⟩ | rfl)
    · exact ⟨a.1, a.2, 0, F.zero_mem, by change (a : M) = a.1 + 0 * s; ring⟩
    · exact ⟨0, F.zero_mem, 1, F.one_mem, by ring⟩
  exact hle hw

/-- In a quadratic step `F(s)` (`s^2 ∈ F`) with an automorphism `σ` preserving `F` and fixing `s`,
if `u ∈ F` becomes a square in `F(s)`, then `σ(u) * u⁻¹` is already a square in `F`. -/
theorem quadratic_step_quotient_square [CharZero M] {F : Subfield M} {s u w : M}
    (hs2 : s ^ 2 ∈ F) (σ : M ≃+* M) (hσF : ∀ z ∈ F, σ z ∈ F) (hσs : σ s = s)
    (huF : u ∈ F) (hu0 : u ≠ 0)
    (hw : w ∈ (IntermediateField.adjoin F ({s} : Set M)).toSubfield) (hw2 : w ^ 2 = u) :
    ∃ z ∈ F, z ^ 2 = σ u * u⁻¹ := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_sqrt hs2 hw
  by_cases hs : s ∈ F
  · have hmem : p + q * s ∈ F := F.add_mem hp (F.mul_mem hq hs)
    refine ⟨σ (p + q * s) / (p + q * s), F.div_mem (hσF _ hmem) hmem, ?_⟩
    rw [div_pow, ← map_pow, hw2, div_eq_mul_inv]
  · have hpq : p = 0 ∨ q = 0 := by
      by_contra h
      push Not at h
      have h2pq : 2 * p * q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h.1) h.2
      have hval : s = (u - (p ^ 2 + q ^ 2 * s ^ 2)) / (2 * p * q) := by
        rw [eq_div_iff h2pq]
        linear_combination hw2
      have h2F : (2 : M) ∈ F := by
        simpa only [one_add_one_eq_two] using F.add_mem F.one_mem F.one_mem
      apply hs
      rw [hval]
      exact F.div_mem
        (F.sub_mem huF (F.add_mem (F.pow_mem hp 2) (F.mul_mem (F.pow_mem hq 2) hs2)))
        (F.mul_mem (F.mul_mem h2F hp) hq)
    rcases hpq with rfl | rfl
    · simp only [zero_add] at hw2
      have hq0 : q ≠ 0 := fun h => hu0 (by rw [← hw2, h]; ring)
      have hs0 : s ≠ 0 := fun h => hu0 (by rw [← hw2, h]; ring)
      refine ⟨σ q / q, F.div_mem (hσF _ hq) hq, ?_⟩
      have hσu : σ u = (σ q) ^ 2 * s ^ 2 := by
        rw [← hw2, map_pow, map_mul, hσs, mul_pow]
      rw [div_pow, hσu, ← hw2, mul_pow]
      field_simp [hq0, hs0]
    · simp only [zero_mul, add_zero] at hw2
      refine ⟨σ p / p, F.div_mem (hσF _ hp) hp, ?_⟩
      rw [div_pow, ← map_pow, hw2, div_eq_mul_inv]

end StepTypes

section OneSheetDescent

variable {M : Type} [Field M]

/-- The subgroup of `Nˣ` consisting of elements that become squares in `S`. -/
def sqKer (N S : Subfield M) : Subgroup Nˣ where
  carrier := {u | ∃ w ∈ S, w ^ 2 = (u : M)}
  mul_mem' := by
    rintro a b ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩
    exact ⟨w₁ * w₂, S.mul_mem hw₁ hw₂, by rw [mul_pow, h1, h2]; rfl⟩
  one_mem' := ⟨1, S.one_mem, by simp⟩
  inv_mem' := by
    rintro a ⟨w, hw, h⟩
    refine ⟨w⁻¹, S.inv_mem hw, ?_⟩
    rw [inv_pow, h, units_inv_coe]

theorem sq_mem_sqKer (N S : Subfield M) (hNS : N ≤ S) (u : Nˣ) :
    u ^ 2 ∈ sqKer N S :=
  ⟨u, hNS u.1.2, by simp [sq]⟩

/-- Action of `Perm (Fin m)` on `Nˣ` induced by a `RingEquiv` action preserving `N`. -/
def restrictUnits {m : ℕ} {N : Subfield M} (ρ : Perm (Fin m) →* (M ≃+* M))
    (hN : ∀ σ z, z ∈ N → ρ σ z ∈ N) (σ : Perm (Fin m)) (u : Nˣ) : Nˣ :=
  Units.mk0 ⟨ρ σ u, hN σ u u.1.2⟩ (by
    intro h0
    have h1 : ρ σ (u : M) = 0 := congrArg Subtype.val h0
    exact u.ne_zero (Subtype.ext ((map_eq_zero_iff (ρ σ) (ρ σ).injective).mp h1)))

theorem restrictUnits_val {m : ℕ} {N : Subfield M} (ρ : Perm (Fin m) →* (M ≃+* M))
    (hN : ∀ σ z, z ∈ N → ρ σ z ∈ N) (σ : Perm (Fin m)) (u : Nˣ) :
    ((restrictUnits ρ hN σ u : N) : M) = ρ σ u := rfl

/-- Commutative-group cancellation identity used in the filtration step. -/
private theorem comm_group_triangle_id {G : Type*} [CommGroup G] (x y z : G) :
    (y * z⁻¹ * (x * y⁻¹)⁻¹) * (z * x⁻¹ * (x * y⁻¹)⁻¹) * (x * y⁻¹) ^ 2 = (x * y⁻¹)⁻¹ := by
  have h1 : (x * y⁻¹)⁻¹ * (x * y⁻¹)⁻¹ * (x * y⁻¹) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, mul_assoc (x * y⁻¹)⁻¹, inv_mul_cancel, mul_one, inv_mul_cancel]
  calc
    (y * z⁻¹ * (x * y⁻¹)⁻¹) * (z * x⁻¹ * (x * y⁻¹)⁻¹) * (x * y⁻¹) ^ 2
      = (y * x⁻¹) * (z⁻¹ * z) * ((x * y⁻¹)⁻¹ * (x * y⁻¹)⁻¹ * (x * y⁻¹) ^ 2) := by ac_rfl
    _ = (y * x⁻¹) * 1 * 1 := by rw [inv_mul_cancel, h1]
    _ = (x * y⁻¹)⁻¹ := by simp

/-- Core filtration lemma: if `a : Fin m → Nˣ` is `S_m`-equivariant (`m ≥ 3`) and all
pairwise ratios `a i * (a j)⁻¹` lie in the top stage of a filtration with trivial
`S_m`-action on subquotients and base containing `(Nˣ)^2`, then every `a i * (a j)⁻¹`
lies in the base `K 0`. -/
theorem ratios_in_base_of_filtration {m r : ℕ} (hm : 3 ≤ m) {N : Subfield M}
    (ρ : Perm (Fin m) →* (M ≃+* M)) (hN : ∀ σ z, z ∈ N → ρ σ z ∈ N)
    (a : Fin m → Nˣ) (ha : ∀ σ i, restrictUnits ρ hN σ (a i) = a (σ i))
    (K : ℕ → Subgroup Nˣ)
    (hK0 : ∀ u : Nˣ, u ^ 2 ∈ K 0)
    (hKmono : ∀ k < r, K k ≤ K (k + 1))
    (hKtriv : ∀ k < r, ∀ u ∈ K (k + 1), ∀ σ : Perm (Fin m),
      restrictUnits ρ hN σ u * u⁻¹ ∈ K k)
    (htop : ∀ i j : Fin m, a i * (a j)⁻¹ ∈ K r) :
    ∀ i j : Fin m, a i * (a j)⁻¹ ∈ K 0 := by
  have hle0 : ∀ t ≤ r, K 0 ≤ K t := by
    intro t ht
    induction t with
    | zero => exact le_rfl
    | succ t iht => exact (iht (by omega)).trans (hKmono t (by omega))
  have hstep : ∀ k ≤ r, ∀ i j : Fin m, a i * (a j)⁻¹ ∈ K (r - k) := by
    intro k
    induction k with
    | zero =>
      intro _ i j
      simpa using htop i j
    | succ k ih =>
      intro hk i j
      have hkr : r - (k + 1) < r := by omega
      have hprev : ∀ p q : Fin m, a p * (a q)⁻¹ ∈ K (r - (k + 1) + 1) := by
        have : r - (k + 1) + 1 = r - k := by omega
        rw [this]
        exact ih (by omega)
      by_cases hij : i = j
      · subst hij
        rw [mul_inv_cancel]
        exact (K _).one_mem
      obtain ⟨l, hli, hlj⟩ := exists_third hm (i := i) (j := j)
      let σ₁ := cycleStep i j l
      have hσ₁i : σ₁ i = j := cycleStep_first hij hli.symm
      have hσ₁j : σ₁ j = l := cycleStep_second hli.symm hlj.symm
      let τ₂ := (cycleStep i j l)⁻¹
      have hτ₂i : τ₂ i = l := by
        apply (cycleStep i j l).injective
        change (cycleStep i j l) ((cycleStep i j l).symm i) = cycleStep i j l l
        rw [Equiv.apply_symm_apply]
        simp [cycleStep]
      have hτ₂j : τ₂ j = i := by
        apply (cycleStep i j l).injective
        change (cycleStep i j l) ((cycleStep i j l).symm j) = cycleStep i j l i
        rw [Equiv.apply_symm_apply]
        exact hσ₁i.symm
      have hru_mul : ∀ (σ : Perm (Fin m)) (p q : Fin m),
          restrictUnits ρ hN σ (a p * (a q)⁻¹) = a (σ p) * (a (σ q))⁻¹ := by
        intro σ p q
        apply Units.ext; apply Subtype.ext
        have hp : ((a (σ p) : N) : M) = ρ σ (a p) := by
          rw [← ha σ p]; rfl
        have hq : ((a (σ q) : N) : M) = ρ σ (a q) := by
          rw [← ha σ q]; rfl
        simp only [restrictUnits_val, Units.val_mul, Subfield.coe_mul, map_mul, hp]
        rw [units_inv_coe (a q), units_inv_coe (a (σ q)), map_inv₀, hq]
      have h1 : a j * (a l)⁻¹ * (a i * (a j)⁻¹)⁻¹ ∈ K (r - (k + 1)) := by
        have := hKtriv (r - (k + 1)) hkr (a i * (a j)⁻¹) (hprev i j) σ₁
        rwa [hru_mul, hσ₁i, hσ₁j] at this
      have h2 : a l * (a i)⁻¹ * (a i * (a j)⁻¹)⁻¹ ∈ K (r - (k + 1)) := by
        have := hKtriv (r - (k + 1)) hkr (a i * (a j)⁻¹) (hprev i j) τ₂
        rwa [hru_mul, hτ₂i, hτ₂j] at this
      have h3 : (a i * (a j)⁻¹) ^ 2 ∈ K (r - (k + 1)) :=
        hle0 (r - (k + 1)) (by omega) (hK0 _)
      have hprod := (K _).mul_mem ((K _).mul_mem h1 h2) h3
      rw [comm_group_triangle_id (a i) (a j) (a l)] at hprod
      exact (K _).inv_mem_iff.mp hprod
  simpa using hstep r le_rfl

/-- Ambient-subfield version of `one_sheet_descent` where `w₀` lies in a `ρ`-stable subfield `S`. -/
theorem one_sheet_descent_in {m r : ℕ} (hm : 3 ≤ m)
    {K N P E S : Subfield M} (hPN : P ≤ N)
    (hEP : ∀ z, z ∈ E → z ∈ P → z ∈ K)
    (ρ : Perm (Fin m) →* (M ≃+* M))
    (hN : ∀ σ z, z ∈ N → ρ σ z ∈ N)
    (hS : ∀ σ z, z ∈ S → ρ σ z ∈ S)
    (hfixE : ∀ z : M, (∀ σ, ρ σ z = z) → z ∈ E)
    (hEfix : ∀ z ∈ E, ∀ σ, ρ σ z = z)
    (hfixP : ∀ z ∈ N, (∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z) → z ∈ P)
    (hPfix : ∀ z ∈ P, ∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z)
    (x : Fin m → M) (hxN : ∀ i, x i ∈ N) (hx_inj : Function.Injective x)
    (hx_eq : ∀ σ i, ρ σ (x i) = x (σ i))
    (F : ℕ → Subgroup Nˣ)
    (hF0 : F 0 = sqKer N N)
    (hFmono : ∀ k < r, F k ≤ F (k + 1))
    (hFtriv : ∀ k < r, ∀ u ∈ F (k + 1), ∀ σ : Perm (Fin m),
      restrictUnits ρ hN σ u * u⁻¹ ∈ F k)
    (hFtop : sqKer N S ≤ F r)
    {a b w₀ : M} (haP : a ∈ P) (ha0 : a ≠ 0) (hbE : b ∈ E) (hb0 : b ≠ 0)
    (hw0S : w₀ ∈ S)
    (hw0_stab : ∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ w₀ = w₀)
    (heq : w₀ ^ 2 = a * b) :
    ∃ c ∈ K, c ≠ 0 ∧ (∃ s ∈ P, a = c * s ^ 2) ∧ (∃ t ∈ E, b = c * t ^ 2) := by
  let z0 : Fin m := ⟨0, by omega⟩
  have hw0_ne : w₀ ≠ 0 := fun h => mul_ne_zero ha0 hb0 (by rw [← heq, h]; ring)
  let τ : Fin m → Perm (Fin m) := fun i => swap z0 i
  have hτ0 : ∀ i, τ i z0 = i := fun i => swap_apply_left z0 i
  have hτ_inv : ∀ i, (τ i)⁻¹ i = z0 := fun i => by
    change (swap z0 i).symm i = z0
    simp [swap_apply_right]
  let aU : Fin m → Nˣ := fun i =>
    Units.mk0 ⟨ρ (τ i) a, hN (τ i) a (hPN haP)⟩ (by
      intro h0
      exact ha0 ((map_eq_zero_iff (ρ (τ i)) (ρ (τ i)).injective).mp (congrArg Subtype.val h0)))
  let w : Fin m → M := fun i => ρ (τ i) w₀
  have ha_eq : ∀ σ i, restrictUnits ρ hN σ (aU i) = aU (σ i) := by
    intro σ i
    apply Units.ext; apply Subtype.ext
    change ρ σ (ρ (τ i) a) = ρ (τ (σ i)) a
    have hstab : ((τ (σ i))⁻¹ * (σ * τ i)) z0 = z0 := by
      simp [Perm.mul_apply, hτ0, hτ_inv]
    have hfix := hPfix a haP _ hstab
    calc ρ σ (ρ (τ i) a) = ρ (σ * τ i) a := by rw [map_mul]; rfl
      _ = ρ (τ (σ i) * ((τ (σ i))⁻¹ * (σ * τ i))) a := by rw [mul_inv_cancel_left]
      _ = ρ (τ (σ i)) (ρ ((τ (σ i))⁻¹ * (σ * τ i)) a) := by rw [map_mul]; rfl
      _ = ρ (τ (σ i)) a := by rw [hfix]
  have hw_eq : ∀ σ i, ρ σ (w i) = w (σ i) := by
    intro σ i
    change ρ σ (ρ (τ i) w₀) = ρ (τ (σ i)) w₀
    have hstab : ((τ (σ i))⁻¹ * (σ * τ i)) z0 = z0 := by
      simp [Perm.mul_apply, hτ0, hτ_inv]
    calc ρ σ (ρ (τ i) w₀) = ρ (σ * τ i) w₀ := by rw [map_mul]; rfl
      _ = ρ (τ (σ i) * ((τ (σ i))⁻¹ * (σ * τ i))) w₀ := by rw [mul_inv_cancel_left]
      _ = ρ (τ (σ i)) (ρ ((τ (σ i))⁻¹ * (σ * τ i)) w₀) := by rw [map_mul]; rfl
      _ = ρ (τ (σ i)) w₀ := by rw [hw0_stab _ hstab]
  have hw_sq : ∀ i, w i ^ 2 = ((aU i : N) : M) * b := by
    intro i
    change (ρ (τ i) w₀) ^ 2 = ρ (τ i) a * b
    rw [← map_pow, heq, map_mul, hEfix b hbE (τ i)]
  have hw_ne : ∀ i, w i ≠ 0 := fun i => (map_ne_zero (ρ (τ i))).mpr hw0_ne
  have htop : ∀ i j : Fin m, aU i * (aU j)⁻¹ ∈ F r := by
    intro i j
    apply hFtop
    refine ⟨w i / w j, S.div_mem (hS (τ i) w₀ hw0S) (hS (τ j) w₀ hw0S), ?_⟩
    rw [div_pow, hw_sq i, hw_sq j]
    change ((aU i : N) : M) * b / (((aU j : N) : M) * b) = ((aU i : N) : M) * ((aU j)⁻¹ : Nˣ).1.1
    rw [units_inv_coe (aU j), mul_div_mul_right _ _ hb0, div_eq_mul_inv]
  have hF0sq : ∀ u : Nˣ, u ^ 2 ∈ F 0 := by
    rw [hF0]
    exact sq_mem_sqKer N N le_rfl
  have hratios := ratios_in_base_of_filtration hm ρ hN aU ha_eq F hF0sq hFmono hFtriv htop
  have hratio_N : ∀ i, w i / w z0 ∈ N := by
    intro i
    have hmem : aU i * (aU z0)⁻¹ ∈ sqKer N N := hF0 ▸ hratios i z0
    obtain ⟨u, huN, hu2⟩ := hmem
    have hsq : (w i / w z0) ^ 2 = u ^ 2 := by
      rw [div_pow, hw_sq i, hw_sq z0, mul_div_mul_right _ _ hb0, hu2]
      change ((aU i : N) : M) / ((aU z0 : N) : M) = ((aU i : N) : M) * ((aU z0)⁻¹ : Nˣ).1.1
      rw [units_inv_coe (aU z0), div_eq_mul_inv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h]; exact huN
    · rw [h]; exact N.neg_mem huN
  obtain ⟨h, hv_ne⟩ := exists_vandermonde_sum_ne_zero hx_inj ⟨z0, hw_ne z0⟩
  let v : M := ∑ i : Fin m, x i ^ (h : ℕ) * w i
  have hvE : v ∈ E := by
    apply hfixE
    intro σ
    change ρ σ (∑ i : Fin m, x i ^ (h : ℕ) * w i) = ∑ i : Fin m, x i ^ (h : ℕ) * w i
    rw [map_sum]
    simp only [map_mul, map_pow, hx_eq, hw_eq]
    exact Equiv.sum_comp σ (fun i => x i ^ (h : ℕ) * w i)
  have hvw_eq : v / w z0 = ∑ i : Fin m, x i ^ (h : ℕ) * (w i / w z0) := by
    simp only [v, Finset.sum_div, mul_div_assoc]
  have hvwN : v / w z0 ∈ N := by
    rw [hvw_eq]
    exact N.sum_mem fun i _ => N.mul_mem (N.pow_mem (hxN i) _) (hratio_N i)
  have hw_z0 : w z0 = w₀ := by
    have h1 : τ z0 = 1 := swap_self z0
    change ρ (τ z0) w₀ = w₀
    rw [h1, map_one]; rfl
  have hvwP : v / w₀ ∈ P := by
    rw [← hw_z0]
    apply hfixP _ hvwN
    intro σ hσ
    rw [map_div₀, hEfix v hvE σ, hw_eq, hσ]
  have hvw_ne : v / w₀ ≠ 0 := div_ne_zero hv_ne hw0_ne
  let c : M := v ^ 2 / b
  have hcE : c ∈ E := E.div_mem (E.pow_mem hvE 2) hbE
  have hc_alt : c = (v / w₀) ^ 2 * a := by
    simp only [c]
    rw [div_pow, heq]
    field_simp [ha0, hb0]
  have hcP : c ∈ P := by
    rw [hc_alt]
    exact P.mul_mem (P.pow_mem hvwP 2) haP
  have hcK : c ∈ K := hEP c hcE hcP
  have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero 2 hv_ne) hb0
  have hv_ne' : v ≠ 0 := hv_ne
  refine ⟨c, hcK, hc0, ⟨(v / w₀)⁻¹, P.inv_mem hvwP, ?_⟩, ⟨b / v, E.div_mem hbE hvE, ?_⟩⟩
  · rw [hc_alt, inv_pow]
    field_simp [hvw_ne, hv_ne']
  · simp only [c, div_pow]
    field_simp [hb0, hv_ne']

/-- Abstract One-Sheet Descent Theorem (`lem:tower` §5.3 + §13.4). -/
theorem one_sheet_descent {m r : ℕ} (hm : 3 ≤ m)
    {K N P E : Subfield M} (hPN : P ≤ N)
    (hEP : ∀ z, z ∈ E → z ∈ P → z ∈ K)
    (ρ : Perm (Fin m) →* (M ≃+* M))
    (hN : ∀ σ z, z ∈ N → ρ σ z ∈ N)
    (hfixE : ∀ z : M, (∀ σ, ρ σ z = z) → z ∈ E)
    (hEfix : ∀ z ∈ E, ∀ σ, ρ σ z = z)
    (hfixP : ∀ z ∈ N, (∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z) → z ∈ P)
    (hPfix : ∀ z ∈ P, ∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z)
    (x : Fin m → M) (hxN : ∀ i, x i ∈ N) (hx_inj : Function.Injective x)
    (hx_eq : ∀ σ i, ρ σ (x i) = x (σ i))
    (F : ℕ → Subgroup Nˣ)
    (hF0 : F 0 = sqKer N N)
    (hFmono : ∀ k < r, F k ≤ F (k + 1))
    (hFtriv : ∀ k < r, ∀ u ∈ F (k + 1), ∀ σ : Perm (Fin m),
      restrictUnits ρ hN σ u * u⁻¹ ∈ F k)
    (hFtop : sqKer N ⊤ ≤ F r)
    {a b w₀ : M} (haP : a ∈ P) (ha0 : a ≠ 0) (hbE : b ∈ E) (hb0 : b ≠ 0)
    (hw0_stab : ∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ w₀ = w₀)
    (heq : w₀ ^ 2 = a * b) :
    ∃ c ∈ K, c ≠ 0 ∧ (∃ s ∈ P, a = c * s ^ 2) ∧ (∃ t ∈ E, b = c * t ^ 2) :=
  one_sheet_descent_in (S := ⊤) hm hPN hEP ρ hN (fun _ _ _ => trivial) hfixE hEfix hfixP hPfix
    x hxN hx_inj hx_eq F hF0 hFmono hFtriv hFtop haP ha0 hbE hb0 trivial hw0_stab heq

/-- Tower step predicate for `one_sheet_descent_tower`: each step `E_k → E_{k+1}`
either preserves squares over `N ⊔ E_k` (covering regular extensions and simple
`S_r`-sheets for `r ≥ 3`), or is a quadratic step adjoining `s` fixed by `ρ` with
`s^2 ∈ N ⊔ E_k`. -/
def AdmissibleStep {m : ℕ} (ρ : Perm (Fin m) →* (M ≃+* M)) (N E₁ E₂ : Subfield M) : Prop :=
  E₁ ≤ E₂ ∧
  (PreservesSquares (N ⊔ E₁) (N ⊔ E₂) ∨
    ∃ s : M, s ^ 2 ∈ N ⊔ E₁ ∧ (∀ σ, ρ σ s = s) ∧
      N ⊔ E₂ = (IntermediateField.adjoin (↥(N ⊔ E₁)) ({s} : Set M)).toSubfield)

/-- Ambient-subfield tower version of `one_sheet_descent` (`w₀ ∈ N ⊔ E r`, without needing `N ⊔ E r = ⊤`). -/
theorem one_sheet_descent_tower_in [CharZero M] {m r : ℕ} (hm : 3 ≤ m)
    {K N P : Subfield M} {E : ℕ → Subfield M}
    (hE0 : E 0 = K) (hKN : K ≤ N) (hPN : P ≤ N)
    (hEP : ∀ z, z ∈ E r → z ∈ P → z ∈ K)
    (ρ : Perm (Fin m) →* (M ≃+* M))
    (hN : ∀ σ z, z ∈ N → ρ σ z ∈ N)
    (hfixE : ∀ z ∈ N ⊔ E r, (∀ σ, ρ σ z = z) → z ∈ E r)
    (hEfix : ∀ z ∈ E r, ∀ σ, ρ σ z = z)
    (hfixP : ∀ z ∈ N, (∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z) → z ∈ P)
    (hPfix : ∀ z ∈ P, ∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z)
    (x : Fin m → M) (hxN : ∀ i, x i ∈ N) (hx_inj : Function.Injective x)
    (hx_eq : ∀ σ i, ρ σ (x i) = x (σ i))
    (hsteps : ∀ k < r, AdmissibleStep ρ N (E k) (E (k + 1)))
    {a b w₀ : M} (haP : a ∈ P) (ha0 : a ≠ 0) (hbE : b ∈ E r) (hb0 : b ≠ 0)
    (hw0_mem : w₀ ∈ N ⊔ E r)
    (hw0_stab : ∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ w₀ = w₀)
    (heq : w₀ ^ 2 = a * b) :
    ∃ c ∈ K, c ≠ 0 ∧ (∃ s ∈ P, a = c * s ^ 2) ∧ (∃ t ∈ E r, b = c * t ^ 2) := by
  have hEle : ∀ j ≤ r, E (r - j) ≤ E r := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 : E (r - (j + 1)) ≤ E (r - (j + 1) + 1) := (hsteps (r - (j + 1)) (by omega)).1
      have h2 : r - (j + 1) + 1 = r - j := by omega
      rw [h2] at h1
      exact h1.trans (ih (by omega))
  have hE_le_Er : ∀ k ≤ r, E k ≤ E r := by
    intro k hk
    have := hEle (r - k) (by omega)
    rwa [Nat.sub_sub_self hk] at this
  have hNE_stable : ∀ k ≤ r, ∀ σ z, z ∈ N ⊔ E k → ρ σ z ∈ N ⊔ E k := by
    intro k hk σ z hz
    have hL : N ≤ N ⊔ E k := le_sup_left
    have hR : E k ≤ N ⊔ E k := le_sup_right
    have hle : N ⊔ E k ≤ (N ⊔ E k).comap (ρ σ).toRingHom := by
      refine sup_le ?_ ?_
      · intro y hy
        exact hL (hN σ y hy)
      · intro y hy
        change ρ σ y ∈ N ⊔ E k
        rw [hEfix y (hE_le_Er k hk hy) σ]
        exact hR hy
    exact hle hz
  let F : ℕ → Subgroup Nˣ := fun k => sqKer N (N ⊔ E k)
  have hF0 : F 0 = sqKer N N := by
    simp only [F, hE0, sup_eq_left.mpr hKN]
  have hFmono : ∀ k < r, F k ≤ F (k + 1) := by
    intro k hk u ⟨w, hw, hw2⟩
    exact ⟨w, sup_le_sup_left (hsteps k hk).1 N hw, hw2⟩
  have hFtop : sqKer N (N ⊔ E r) ≤ F r := le_rfl
  have hFtriv : ∀ k < r, ∀ u ∈ F (k + 1), ∀ σ : Perm (Fin m),
      restrictUnits ρ hN σ u * u⁻¹ ∈ F k := by
    intro k hk u ⟨w, hw, hw2⟩ σ
    have hL : N ≤ N ⊔ E k := le_sup_left
    rcases (hsteps k hk).2 with hpres | ⟨s, hs2, hσs, hadj⟩
    · have hw' : w ∈ N ⊔ E k := hpres.2 w hw (hL (hw2 ▸ u.1.2))
      have hσw : ρ σ w ∈ N ⊔ E k := hNE_stable k (by omega) σ w hw'
      refine ⟨ρ σ w / w, (N ⊔ E k).div_mem hσw hw', ?_⟩
      change (ρ σ w / w) ^ 2 = ρ σ (u : M) * ((u⁻¹ : Nˣ).1 : M)
      rw [div_pow, ← map_pow, hw2, units_inv_coe u, div_eq_mul_inv]
    · rw [hadj] at hw
      have hu0 : (u : M) ≠ 0 := by
        intro h0
        exact u.ne_zero (Subtype.ext h0)
      obtain ⟨z, hz, hz2⟩ := quadratic_step_quotient_square hs2 (ρ σ)
        (fun y hy => hNE_stable k (by omega) σ y hy) (hσs σ) (hL u.1.2) hu0 hw hw2
      refine ⟨z, hz, ?_⟩
      change z ^ 2 = ρ σ (u : M) * ((u⁻¹ : Nˣ).1 : M)
      rw [units_inv_coe u]
      exact hz2
  -- Notice in `one_sheet_descent_in`, `v = ∑ x_i^h * w_i` lies in `N ⊔ E r` because `x_i ∈ N` and `w_i ∈ N ⊔ E r`!
  -- So we only need `hfixE` on elements of `N ⊔ E r`!
  let z0 : Fin m := ⟨0, by omega⟩
  have hw0_ne : w₀ ≠ 0 := fun h => mul_ne_zero ha0 hb0 (by rw [← heq, h]; ring)
  let τ : Fin m → Perm (Fin m) := fun i => swap z0 i
  have hτ0 : ∀ i, τ i z0 = i := fun i => swap_apply_left z0 i
  have hτ_inv : ∀ i, (τ i)⁻¹ i = z0 := fun i => by
    change (swap z0 i).symm i = z0
    simp [swap_apply_right]
  let aU : Fin m → Nˣ := fun i =>
    Units.mk0 ⟨ρ (τ i) a, hN (τ i) a (hPN haP)⟩ (by
      intro h0
      exact ha0 ((map_eq_zero_iff (ρ (τ i)) (ρ (τ i)).injective).mp (congrArg Subtype.val h0)))
  let w : Fin m → M := fun i => ρ (τ i) w₀
  have ha_eq : ∀ σ i, restrictUnits ρ hN σ (aU i) = aU (σ i) := by
    intro σ i
    apply Units.ext; apply Subtype.ext
    change ρ σ (ρ (τ i) a) = ρ (τ (σ i)) a
    have hstab : ((τ (σ i))⁻¹ * (σ * τ i)) z0 = z0 := by
      simp [Perm.mul_apply, hτ0, hτ_inv]
    have hfix := hPfix a haP _ hstab
    calc ρ σ (ρ (τ i) a) = ρ (σ * τ i) a := by rw [map_mul]; rfl
      _ = ρ (τ (σ i) * ((τ (σ i))⁻¹ * (σ * τ i))) a := by rw [mul_inv_cancel_left]
      _ = ρ (τ (σ i)) (ρ ((τ (σ i))⁻¹ * (σ * τ i)) a) := by rw [map_mul]; rfl
      _ = ρ (τ (σ i)) a := by rw [hfix]
  have hw_eq : ∀ σ i, ρ σ (w i) = w (σ i) := by
    intro σ i
    change ρ σ (ρ (τ i) w₀) = ρ (τ (σ i)) w₀
    have hstab : ((τ (σ i))⁻¹ * (σ * τ i)) z0 = z0 := by
      simp [Perm.mul_apply, hτ0, hτ_inv]
    calc ρ σ (ρ (τ i) w₀) = ρ (σ * τ i) w₀ := by rw [map_mul]; rfl
      _ = ρ (τ (σ i) * ((τ (σ i))⁻¹ * (σ * τ i))) w₀ := by rw [mul_inv_cancel_left]
      _ = ρ (τ (σ i)) (ρ ((τ (σ i))⁻¹ * (σ * τ i)) w₀) := by rw [map_mul]; rfl
      _ = ρ (τ (σ i)) w₀ := by rw [hw0_stab _ hstab]
  have hw_sq : ∀ i, w i ^ 2 = ((aU i : N) : M) * b := by
    intro i
    change (ρ (τ i) w₀) ^ 2 = ρ (τ i) a * b
    rw [← map_pow, heq, map_mul, hEfix b hbE (τ i)]
  have hw_ne : ∀ i, w i ≠ 0 := fun i => (map_ne_zero (ρ (τ i))).mpr hw0_ne
  have hw_mem : ∀ i, w i ∈ N ⊔ E r := fun i => hNE_stable r le_rfl (τ i) w₀ hw0_mem
  have htop : ∀ i j : Fin m, aU i * (aU j)⁻¹ ∈ F r := by
    intro i j
    apply hFtop
    refine ⟨w i / w j, (N ⊔ E r).div_mem (hw_mem i) (hw_mem j), ?_⟩
    rw [div_pow, hw_sq i, hw_sq j]
    change ((aU i : N) : M) * b / (((aU j : N) : M) * b) = ((aU i : N) : M) * ((aU j)⁻¹ : Nˣ).1.1
    rw [units_inv_coe (aU j), mul_div_mul_right _ _ hb0, div_eq_mul_inv]
  have hF0sq : ∀ u : Nˣ, u ^ 2 ∈ F 0 := by
    rw [hF0]
    exact sq_mem_sqKer N N le_rfl
  have hratios := ratios_in_base_of_filtration hm ρ hN aU ha_eq F hF0sq hFmono hFtriv htop
  have hratio_N : ∀ i, w i / w z0 ∈ N := by
    intro i
    have hmem : aU i * (aU z0)⁻¹ ∈ sqKer N N := hF0 ▸ hratios i z0
    obtain ⟨u, huN, hu2⟩ := hmem
    have hsq : (w i / w z0) ^ 2 = u ^ 2 := by
      rw [div_pow, hw_sq i, hw_sq z0, mul_div_mul_right _ _ hb0, hu2]
      change ((aU i : N) : M) / ((aU z0 : N) : M) = ((aU i : N) : M) * ((aU z0)⁻¹ : Nˣ).1.1
      rw [units_inv_coe (aU z0), div_eq_mul_inv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h]; exact huN
    · rw [h]; exact N.neg_mem huN
  obtain ⟨h, hv_ne⟩ := exists_vandermonde_sum_ne_zero hx_inj ⟨z0, hw_ne z0⟩
  let v : M := ∑ i : Fin m, x i ^ (h : ℕ) * w i
  have hvS : v ∈ N ⊔ E r :=
    (N ⊔ E r).sum_mem fun i _ =>
      (N ⊔ E r).mul_mem ((N ⊔ E r).pow_mem (le_sup_left (a := N) (b := E r) (hxN i)) _) (hw_mem i)
  have hvE : v ∈ E r := by
    apply hfixE v hvS
    intro σ
    change ρ σ (∑ i : Fin m, x i ^ (h : ℕ) * w i) = ∑ i : Fin m, x i ^ (h : ℕ) * w i
    rw [map_sum]
    simp only [map_mul, map_pow, hx_eq, hw_eq]
    exact Equiv.sum_comp σ (fun i => x i ^ (h : ℕ) * w i)
  have hvw_eq : v / w z0 = ∑ i : Fin m, x i ^ (h : ℕ) * (w i / w z0) := by
    simp only [v, Finset.sum_div, mul_div_assoc]
  have hvwN : v / w z0 ∈ N := by
    rw [hvw_eq]
    exact N.sum_mem fun i _ => N.mul_mem (N.pow_mem (hxN i) _) (hratio_N i)
  have hw_z0 : w z0 = w₀ := by
    have h1 : τ z0 = 1 := swap_self z0
    change ρ (τ z0) w₀ = w₀
    rw [h1, map_one]; rfl
  have hvwP : v / w₀ ∈ P := by
    rw [← hw_z0]
    apply hfixP _ hvwN
    intro σ hσ
    rw [map_div₀, hEfix v hvE σ, hw_eq, hσ]
  have hvw_ne : v / w₀ ≠ 0 := div_ne_zero hv_ne hw0_ne
  let c : M := v ^ 2 / b
  have hcE : c ∈ E r := (E r).div_mem ((E r).pow_mem hvE 2) hbE
  have hc_alt : c = (v / w₀) ^ 2 * a := by
    simp only [c]
    rw [div_pow, heq]
    field_simp [ha0, hb0]
  have hcP : c ∈ P := by
    rw [hc_alt]
    exact P.mul_mem (P.pow_mem hvwP 2) haP
  have hcK : c ∈ K := hEP c hcE hcP
  have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero 2 hv_ne) hb0
  have hv_ne' : v ≠ 0 := hv_ne
  refine ⟨c, hcK, hc0, ⟨(v / w₀)⁻¹, P.inv_mem hvwP, ?_⟩, ⟨b / v, (E r).div_mem hbE hvE, ?_⟩⟩
  · rw [hc_alt, inv_pow]
    field_simp [hvw_ne, hv_ne']
  · simp only [c, div_pow]
    field_simp [hb0, hv_ne']

/-- Tower version of `one_sheet_descent` (`lem:tower` §5.3 + §13.4). -/
theorem one_sheet_descent_tower [CharZero M] {m r : ℕ} (hm : 3 ≤ m)
    {K N P : Subfield M} {E : ℕ → Subfield M}
    (hE0 : E 0 = K) (hKN : K ≤ N) (hPN : P ≤ N)
    (hEP : ∀ z, z ∈ E r → z ∈ P → z ∈ K)
    (ρ : Perm (Fin m) →* (M ≃+* M))
    (hN : ∀ σ z, z ∈ N → ρ σ z ∈ N)
    (hfixE : ∀ z : M, (∀ σ, ρ σ z = z) → z ∈ E r)
    (hEfix : ∀ z ∈ E r, ∀ σ, ρ σ z = z)
    (hfixP : ∀ z ∈ N, (∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z) → z ∈ P)
    (hPfix : ∀ z ∈ P, ∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ z = z)
    (x : Fin m → M) (hxN : ∀ i, x i ∈ N) (hx_inj : Function.Injective x)
    (hx_eq : ∀ σ i, ρ σ (x i) = x (σ i))
    (hsteps : ∀ k < r, AdmissibleStep ρ N (E k) (E (k + 1)))
    (hMtop : N ⊔ E r = ⊤)
    {a b w₀ : M} (haP : a ∈ P) (ha0 : a ≠ 0) (hbE : b ∈ E r) (hb0 : b ≠ 0)
    (hw0_stab : ∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ w₀ = w₀)
    (heq : w₀ ^ 2 = a * b) :
    ∃ c ∈ K, c ≠ 0 ∧ (∃ s ∈ P, a = c * s ^ 2) ∧ (∃ t ∈ E r, b = c * t ^ 2) :=
  one_sheet_descent_tower_in hm hE0 hKN hPN hEP ρ hN (fun z _ h => hfixE z h) hEfix hfixP hPfix
    x hxN hx_inj hx_eq hsteps haP ha0 hbE hb0 (hMtop.symm ▸ trivial) hw0_stab heq

end OneSheetDescent

end Ivrii.Formal
