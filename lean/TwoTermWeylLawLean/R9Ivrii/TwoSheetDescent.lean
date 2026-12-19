module
public import TwoTermWeylLawLean.R9Ivrii.OneSheetDescent
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## Square-class descent on two distinct sheets of the same polynomial (§5.3)

Implements the equivariant cocycle descent on ordered pairs of distinct roots
of an `S_e`-polynomial (`e ≥ 4`), including:
- Coboundary extraction via Vandermonde sums;
- Dichotomy `[H] = 0` or `[H] = [δ_M]`;
- Elimination of the `[H] = [δ_M]` branch for `e ≥ 5` via an outside transposition;
- Exact condition `[δ_M] + [b(P)] + [b(Q)] = 0` for `e = 4`;
- Positive exchange sign from an even-order diagonal valuation;
- Full descent of both classes to the base field `K` when `[H] = 0` and exchange sign is `+1`. -/

@[expose] public section
noncomputable section
open Equiv
namespace Ivrii.Formal

section TransitivityAndSign

/-- Double transitivity of `Perm (Fin e)`: map distinct `(a, b)` to distinct `(i, j)`. -/
theorem perm_exists_pair_map {e : ℕ} {a b i j : Fin e} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ τ : Perm (Fin e), τ a = i ∧ τ b = j := by
  let s₁ : Perm (Fin e) := swap a i
  have hs₁b : s₁ b ≠ i := by
    intro h
    have : s₁ b = s₁ a := by simp [s₁, h]
    exact hab (s₁.injective this).symm
  let s₂ : Perm (Fin e) := swap (s₁ b) j
  refine ⟨s₂ * s₁, ?_, ?_⟩
  · change s₂ (s₁ a) = i
    have ha : s₁ a = i := swap_apply_left a i
    rw [ha]
    exact swap_apply_of_ne_of_ne hs₁b.symm hij
  · change s₂ (s₁ b) = j
    exact swap_apply_left (s₁ b) j

/-- Triple transitivity of `Perm (Fin e)`: map pairwise distinct `(a, b, c)` to `(i, j, k)`. -/
theorem perm_exists_triple_map {e : ℕ} {a b c i j k : Fin e}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ τ : Perm (Fin e), τ a = i ∧ τ b = j ∧ τ c = k := by
  obtain ⟨τ₁, h1, h2⟩ := perm_exists_pair_map hab hij
  have hc1 : τ₁ c ≠ i := fun h => hac (τ₁.injective (h.trans h1.symm)).symm
  have hc2 : τ₁ c ≠ j := fun h => hbc (τ₁.injective (h.trans h2.symm)).symm
  let s : Perm (Fin e) := swap (τ₁ c) k
  refine ⟨s * τ₁, ?_, ?_, ?_⟩
  · change s (τ₁ a) = i
    rw [h1]
    exact swap_apply_of_ne_of_ne hc1.symm hik
  · change s (τ₁ b) = j
    rw [h2]
    exact swap_apply_of_ne_of_ne hc2.symm hjk
  · change s (τ₁ c) = k
    exact swap_apply_left (τ₁ c) k

/-- A homomorphism `χ : Perm (Fin e) →* Nˣ` (`e ≥ 2`) with values in `{±1}` is either
constantly `1` or equals `Perm.sign`. -/
theorem perm_sign_or_one {e : ℕ} (he : 2 ≤ e) {N : Type} [Field N]
    (χ : Perm (Fin e) →* Nˣ) (hsq : ∀ σ, (χ σ : N) ^ 2 = 1) :
    (∀ σ, (χ σ : N) = 1) ∨ (∀ σ, (χ σ : N) = ((Perm.sign σ : ℤ) : N)) := by
  let z0 : Fin e := ⟨0, by omega⟩
  let z1 : Fin e := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1]
  have hbase : (χ (swap z0 z1) : N) = 1 ∨ (χ (swap z0 z1) : N) = -1 := by
    have := hsq (swap z0 z1)
    rw [show (1 : N) = 1 ^ 2 by ring] at this
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  have hconj : ∀ x y : Fin e, x ≠ y → (χ (swap x y) : N) = (χ (swap z0 z1) : N) := by
    intro x y hxy
    obtain ⟨τ, hτ⟩ := isConj_iff.mp (Perm.isConj_swap hxy h01)
    have h1 : χ (swap z0 z1) = χ (τ * swap x y * τ⁻¹) := congrArg χ hτ.symm
    rw [map_mul, map_mul, map_inv, mul_comm (χ τ), mul_assoc, mul_inv_cancel, mul_one] at h1
    exact congrArg Units.val h1.symm
  rcases hbase with h1 | hm1
  · left
    intro σ
    induction σ using Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [map_mul, Units.val_mul, hconj x y hxy, h1, one_mul, ih]
  · right
    intro σ
    induction σ using Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [map_mul, Units.val_mul, hconj x y hxy, hm1, ih, map_mul, Perm.sign_swap hxy]
      simp

end TransitivityAndSign

section EquivariantCocycle

variable {N : Type} [Field N]

/-- Equivariant multiplicative 1-cocycle on distinct pairs of `Fin e` (`e ≥ 3`) with
values squared-coboundary splits via Vandermonde as `c i / c j = ε * r i j` (`ε = ±1`). -/
theorem equivariant_cocycle_coboundary {e : ℕ} (he : 3 ≤ e)
    (ρ : Perm (Fin e) →* (N ≃+* N))
    (x : Fin e → N) (hx_inj : Function.Injective x)
    (hx_eq : ∀ σ i, ρ σ (x i) = x (σ i))
    (r : Fin e → Fin e → N)
    (hr_ne : ∀ i j, i ≠ j → r i j ≠ 0)
    (hr_inv : ∀ i j, i ≠ j → r i j * r j i = 1)
    (hr_tri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (r i j * r j k * r k i) ^ 2 = 1)
    (hr_eq : ∀ σ i j, i ≠ j → ρ σ (r i j) = r (σ i) (σ j)) :
    ∃ c : Fin e → N, (∀ i, c i ≠ 0) ∧ (∀ σ i, ρ σ (c i) = c (σ i)) ∧
      ∃ ε : N, ε ^ 2 = 1 ∧ ∀ i j, i ≠ j → c i / c j = ε * r i j := by
  let z0 : Fin e := ⟨0, by omega⟩
  let z1 : Fin e := ⟨1, by omega⟩
  let z2 : Fin e := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1]
  have h02 : z0 ≠ z2 := by simp [z0, z2]
  have h12 : z1 ≠ z2 := by simp [z1, z2]
  let ε : N := r z0 z1 * r z1 z2 * r z2 z0
  have hε2 : ε ^ 2 = 1 := hr_tri z0 z1 z2 h01 h12 h02
  have hε_sign : ε = 1 ∨ ε = -1 := by
    have h := hε2
    rw [show (1 : N) = 1 ^ 2 by ring] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  have hε_fix : ∀ σ, ρ σ ε = ε := by
    intro σ
    rcases hε_sign with h | h <;> simp [h]
  have htri_eq : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → r i j * r j k * r k i = ε := by
    intro i j k hij hjk hik
    obtain ⟨τ, h1, h2, h3⟩ := perm_exists_triple_map h01 h02 h12 hij hik hjk
    have hmap := hε_fix τ
    simp only [ε, map_mul, hr_eq τ z0 z1 h01, hr_eq τ z1 z2 h12, hr_eq τ z2 z0 h02.symm,
      h1, h2, h3] at hmap
    exact hmap
  classical
  let r' : Fin e → Fin e → N := fun i j => if i = j then 1 else ε * r i j
  have hr'_eq : ∀ σ i j, ρ σ (r' i j) = r' (σ i) (σ j) := by
    intro σ i j
    by_cases hij : i = j
    · subst hij; simp [r']
    · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp only [r', hij, hσ, ↓reduceIte, map_mul, hε_fix σ, hr_eq σ i j hij]
  have hr'_cocycle : ∀ i j k, r' i j * r' j k = r' i k := by
    intro i j k
    by_cases hij : i = j
    · subst hij; simp [r']
    by_cases hjk : j = k
    · subst hjk; simp [r']
    by_cases hik : i = k
    · subst hik
      simp only [r', hij, hjk, ↓reduceIte]
      calc (ε * r i j) * (ε * r j i) = ε ^ 2 * (r i j * r j i) := by ring
        _ = 1 * 1 := by rw [hε2, hr_inv i j hij]
        _ = 1 := one_mul 1
    · simp only [r', hij, hjk, hik, ↓reduceIte]
      have ht := htri_eq i j k hij hjk hik
      have hki := hr_inv k i (Ne.symm hik)
      calc (ε * r i j) * (ε * r j k)
          = ε ^ 2 * (r i j * r j k) := by ring
        _ = (r i j * r j k) * (r k i * r i k) := by rw [hε2, hki, one_mul, mul_one]
        _ = (r i j * r j k * r k i) * r i k := by ring
        _ = ε * r i k := by rw [ht]
  have hr'00 : r' z0 z0 = 1 := by simp [r']
  obtain ⟨h, hc0_ne⟩ := exists_vandermonde_sum_ne_zero (w := r' z0) hx_inj
    ⟨z0, by rw [hr'00]; exact one_ne_zero⟩
  let c : Fin e → N := fun i => ∑ j : Fin e, x j ^ (h : ℕ) * r' i j
  have hc_rel : ∀ i k, c i = r' i k * c k := by
    intro i k
    simp only [c, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, mul_comm (r' i k), mul_assoc, hr'_cocycle i k j]
  have hc_ne : ∀ i, c i ≠ 0 := by
    intro i
    rw [hc_rel i z0]
    refine mul_ne_zero ?_ hc0_ne
    by_cases hiz : i = z0
    · subst hiz; simp [r']
    · simp only [r', hiz, ↓reduceIte]
      have hε0 : ε ≠ 0 := fun h0 => one_ne_zero (by rw [← hε2, h0]; ring)
      exact mul_ne_zero hε0 (hr_ne i z0 hiz)
  have hc_eq : ∀ σ i, ρ σ (c i) = c (σ i) := by
    intro σ i
    simp only [c, map_sum, map_mul, map_pow, hx_eq, hr'_eq]
    exact Equiv.sum_comp σ (fun j => x j ^ (h : ℕ) * r' (σ i) j)
  refine ⟨c, hc_ne, hc_eq, ε, hε2, fun i j hij => ?_⟩
  rw [hc_rel i j, mul_div_cancel_right₀ _ (hc_ne j)]
  simp [r', hij]

end EquivariantCocycle

section TwoSheetDescent

variable {N : Type} [Field N]

/-- Core two-sheet descent (§5.3, lines 1261–1321):
Given an `S_e`-action (`e ≥ 4`) on `N` with fixed field `K`, discriminant `δ ∈ K`
with alternating square root `sδ ∈ N`, equivariant nonzero single-sheet elements
`a, b : Fin e → N`, and `w₀ ∈ N^{Stab(0, 1)}` with `w₀ ^ 2 = a 0 * b 1`:
- Either there is an equivariant family `v i j` with `(v i j)^2 = b i * b j` and
  `a i = t^2 * b i * c i^2` (`t ∈ Kˣ`, `c` equivariant), AND if `v 1 0 = v 0 1`
  then both `a 0` and `b 0` descend to a common square class `C ∈ Kˣ`;
- Or `e = 4` AND `[δ] + [b 0] + [b 1] = 0` in `N^{Stab(0, 1)}`.
In particular, for `e ≥ 5` the second branch is impossible! -/
theorem two_sheet_descent [CharZero N] {e : ℕ} (he : 4 ≤ e)
    {K : Subfield N}
    (ρ : Perm (Fin e) →* (N ≃+* N))
    (hfixK : ∀ z : N, (∀ σ, ρ σ z = z) → z ∈ K)
    (x : Fin e → N) (hx_inj : Function.Injective x)
    (hx_eq : ∀ σ i, ρ σ (x i) = x (σ i))
    {δ sδ : N} (hδ0 : δ ≠ 0) (hsδ2 : sδ ^ 2 = δ)
    (hsδ_eq : ∀ σ, ρ σ sδ = ((Perm.sign σ : ℤ) : N) * sδ)
    (a b : Fin e → N) (ha_ne : ∀ i, a i ≠ 0) (hb_ne : ∀ i, b i ≠ 0)
    (ha_eq : ∀ σ i, ρ σ (a i) = a (σ i)) (hb_eq : ∀ σ i, ρ σ (b i) = b (σ i))
    {w₀ : N}
    (hw0_stab : ∀ σ : Perm (Fin e),
      σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → σ ⟨1, by omega⟩ = ⟨1, by omega⟩ → ρ σ w₀ = w₀)
    (hw0_sq : w₀ ^ 2 = a ⟨0, by omega⟩ * b ⟨1, by omega⟩) :
    (∃ v : Fin e → Fin e → N,
      (∀ i j, i ≠ j → v i j ^ 2 = b i * b j) ∧
      (∀ σ i j, i ≠ j → ρ σ (v i j) = v (σ i) (σ j)) ∧
      (v ⟨1, by omega⟩ ⟨0, by omega⟩ = v ⟨0, by omega⟩ ⟨1, by omega⟩ →
        ∃ C ∈ K, C ≠ 0 ∧
          (∃ s : N, (∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ s = s) ∧
            a ⟨0, by omega⟩ = C * s ^ 2) ∧
          (∃ t : N, (∀ σ, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ σ t = t) ∧
            b ⟨0, by omega⟩ = C * t ^ 2))) ∨
    (e = 4 ∧ ∃ u : N,
      (∀ σ : Perm (Fin e),
        σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → σ ⟨1, by omega⟩ = ⟨1, by omega⟩ → ρ σ u = u) ∧
      u ^ 2 = δ * b ⟨0, by omega⟩ * b ⟨1, by omega⟩) := by
  let z0 : Fin e := ⟨0, by omega⟩
  let z1 : Fin e := ⟨1, by omega⟩
  let z2 : Fin e := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1]
  have h02 : z0 ≠ z2 := by simp [z0, z2]
  have h12 : z1 ≠ z2 := by simp [z1, z2]
  have hw0_ne : w₀ ≠ 0 := fun h => mul_ne_zero (ha_ne z0) (hb_ne z1) (by rw [← hw0_sq, h]; ring)
  -- Build equivariant `w i j` for `i ≠ j`
  classical
  let τ : ∀ i j : Fin e, i ≠ j → Perm (Fin e) := fun i j hij =>
    (perm_exists_pair_map h01 hij).choose
  have hτ0 : ∀ i j (hij : i ≠ j), τ i j hij z0 = i := fun i j hij =>
    (perm_exists_pair_map h01 hij).choose_spec.1
  have hτ1 : ∀ i j (hij : i ≠ j), τ i j hij z1 = j := fun i j hij =>
    (perm_exists_pair_map h01 hij).choose_spec.2
  let w : Fin e → Fin e → N := fun i j => if hij : i ≠ j then ρ (τ i j hij) w₀ else 0
  have hw_eq : ∀ σ i j, i ≠ j → ρ σ (w i j) = w (σ i) (σ j) := by
    intro σ i j hij
    have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
    dsimp only [w]
    rw [dite_eq_left hij, dite_eq_left hσ]
    have hstab0 : ((τ (σ i) (σ j) hσ)⁻¹ * (σ * τ i j hij)) z0 = z0 := by
      apply (τ (σ i) (σ j) hσ).injective
      change (τ (σ i) (σ j) hσ) ((τ (σ i) (σ j) hσ).symm (σ (τ i j hij z0))) =
        τ (σ i) (σ j) hσ z0
      rw [Equiv.apply_symm_apply, hτ0 i j hij, hτ0 (σ i) (σ j) hσ]
    have hstab1 : ((τ (σ i) (σ j) hσ)⁻¹ * (σ * τ i j hij)) z1 = z1 := by
      apply (τ (σ i) (σ j) hσ).injective
      change (τ (σ i) (σ j) hσ) ((τ (σ i) (σ j) hσ).symm (σ (τ i j hij z1))) =
        τ (σ i) (σ j) hσ z1
      rw [Equiv.apply_symm_apply, hτ1 i j hij, hτ1 (σ i) (σ j) hσ]
    calc ρ σ (ρ (τ i j hij) w₀)
        = ρ (σ * τ i j hij) w₀ := by rw [map_mul]; rfl
      _ = ρ (τ (σ i) (σ j) hσ * ((τ (σ i) (σ j) hσ)⁻¹ * (σ * τ i j hij))) w₀ := by
          rw [mul_inv_cancel_left]
      _ = ρ (τ (σ i) (σ j) hσ) (ρ ((τ (σ i) (σ j) hσ)⁻¹ * (σ * τ i j hij)) w₀) := by
          rw [map_mul]; rfl
      _ = ρ (τ (σ i) (σ j) hσ) w₀ := by rw [hw0_stab _ hstab0 hstab1]
  have hw_sq : ∀ i j, i ≠ j → w i j ^ 2 = a i * b j := by
    intro i j hij
    dsimp only [w]
    rw [dite_eq_left hij, ← map_pow, hw0_sq, map_mul, ha_eq, hb_eq, hτ0 i j hij, hτ1 i j hij]
  have hw_ne : ∀ i j, i ≠ j → w i j ≠ 0 := by
    intro i j hij h0
    exact mul_ne_zero (ha_ne i) (hb_ne j) (by rw [← hw_sq i j hij, h0]; ring)
  -- Step 2: Cocycle `r i j = w i j / w j i` -> `a i = H * b i * c i^2`
  let r : Fin e → Fin e → N := fun i j => w i j / w j i
  have hr_ne : ∀ i j, i ≠ j → r i j ≠ 0 := fun i j hij =>
    div_ne_zero (hw_ne i j hij) (hw_ne j i hij.symm)
  have hr_inv : ∀ i j, i ≠ j → r i j * r j i = 1 := fun i j hij => by
    simp only [r]
    field_simp [hw_ne i j hij, hw_ne j i hij.symm]
  have hr_tri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (r i j * r j k * r k i) ^ 2 = 1 := by
    intro i j k hij hjk hik
    simp only [r, mul_pow, div_pow, hw_sq i j hij, hw_sq j i hij.symm,
      hw_sq j k hjk, hw_sq k j hjk.symm, hw_sq k i hik.symm, hw_sq i k hik]
    field_simp [ha_ne i, ha_ne j, ha_ne k, hb_ne i, hb_ne j, hb_ne k]
  have hr_eq : ∀ σ i j, i ≠ j → ρ σ (r i j) = r (σ i) (σ j) := fun σ i j hij => by
    simp only [r, map_div₀, hw_eq σ i j hij, hw_eq σ j i hij.symm]
  obtain ⟨c, hc_ne, hc_eq, ε, hε2, hc_ratio⟩ :=
    equivariant_cocycle_coboundary (by omega) ρ x hx_inj hx_eq r hr_ne hr_inv hr_tri hr_eq
  let H : N := a z0 / (b z0 * c z0 ^ 2)
  have hH_ne : H ≠ 0 := div_ne_zero (ha_ne z0) (mul_ne_zero (hb_ne z0) (pow_ne_zero 2 (hc_ne z0)))
  have hH_eq : ∀ i, a i = H * b i * c i ^ 2 := by
    intro i
    by_cases hiz : i = z0
    · subst hiz
      simp only [H]
      field_simp [hb_ne z0, hc_ne z0]
    · have hrat := congrArg (fun z : N => z ^ 2) (hc_ratio i z0 hiz)
      rw [div_pow, mul_pow, hε2, one_mul] at hrat
      simp only [r, div_pow, hw_sq i z0 hiz, hw_sq z0 i (Ne.symm hiz)] at hrat
      have hnz1 : c z0 ^ 2 ≠ 0 := pow_ne_zero 2 (hc_ne z0)
      have hnz2 : a z0 * b i ≠ 0 := mul_ne_zero (ha_ne z0) (hb_ne i)
      have h1 : c i ^ 2 * (a z0 * b i) = (a i * b z0) * c z0 ^ 2 :=
        (div_eq_div_iff hnz1 hnz2).mp hrat
      simp only [H]
      field_simp [hb_ne z0, hc_ne z0]
      linear_combination -h1
  have hH_fix : ∀ σ, ρ σ H = H := by
    intro σ
    simp only [H, map_div₀, map_mul, map_pow, ha_eq, hb_eq, hc_eq]
    have h := hH_eq (σ z0)
    field_simp [hb_ne (σ z0), hc_ne (σ z0)]
    linear_combination h
  have hHK : H ∈ K := hfixK H hH_fix
  -- Step 3: `u i j = w i j / c i`, `(u i j)^2 = H * b i * b j`, and `t^2 = H`
  let u : Fin e → Fin e → N := fun i j => w i j / c i
  have hu_sq : ∀ i j, i ≠ j → u i j ^ 2 = H * b i * b j := by
    intro i j hij
    simp only [u, div_pow, hw_sq i j hij, hH_eq i]
    field_simp [hc_ne i]
  have hu_eq : ∀ σ i j, i ≠ j → ρ σ (u i j) = u (σ i) (σ j) := fun σ i j hij => by
    simp only [u, map_div₀, hw_eq σ i j hij, hc_eq σ i]
  let t : N := (u z0 z1 * u z1 z2 * u z2 z0) / (H * b z0 * b z1 * b z2)
  have ht_sq : t ^ 2 = H := by
    simp only [t, div_pow, mul_pow, hu_sq z0 z1 h01, hu_sq z1 z2 h12, hu_sq z2 z0 h02.symm]
    field_simp [hH_ne, hb_ne z0, hb_ne z1, hb_ne z2]
  have ht_ne : t ≠ 0 := fun h0 => hH_ne (by rw [← ht_sq, h0]; ring)
  have ht_sign : ∀ σ, ρ σ t = t ∨ ρ σ t = -t := by
    intro σ
    have hsq : (ρ σ t) ^ 2 = t ^ 2 := by rw [← map_pow, ht_sq, hH_fix σ]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  let χfun : Perm (Fin e) → Nˣ := fun σ =>
    Units.mk0 (ρ σ t / t) (div_ne_zero ((map_ne_zero (ρ σ)).mpr ht_ne) ht_ne)
  let χ : Perm (Fin e) →* Nˣ :=
    { toFun := χfun
      map_one' := by apply Units.ext; change ρ 1 t / t = 1; rw [map_one]; exact div_self ht_ne
      map_mul' := fun σ τ => by
        apply Units.ext
        simp only [Units.val_mul, χfun, Units.val_mk0, map_mul]
        change ρ σ (ρ τ t) / t = ρ σ t / t * (ρ τ t / t)
        rcases ht_sign τ with h | h
        · rw [h]; field_simp [ht_ne]
        · rw [h, map_neg]; field_simp [ht_ne] }
  have hχsq : ∀ σ, (χ σ : N) ^ 2 = 1 := by
    intro σ
    change (ρ σ t / t) ^ 2 = 1
    rw [div_pow, ← map_pow, ht_sq, hH_fix σ, div_self hH_ne]
  rcases perm_sign_or_one (by omega) χ hχsq with htriv | hsign
  · -- Case 1: `[H] = 0`, so `t ∈ K`
    left
    have ht_fix : ∀ σ, ρ σ t = t := fun σ => (div_eq_one_iff_eq ht_ne).mp (htriv σ)
    have htK : t ∈ K := hfixK t ht_fix
    let v : Fin e → Fin e → N := fun i j => u i j / t
    have hv_sq : ∀ i j, i ≠ j → v i j ^ 2 = b i * b j := fun i j hij => by
      simp only [v, div_pow, hu_sq i j hij, ht_sq]
      field_simp [hH_ne]
    have hv_eq : ∀ σ i j, i ≠ j → ρ σ (v i j) = v (σ i) (σ j) := fun σ i j hij => by
      simp only [v, map_div₀, hu_eq σ i j hij, ht_fix σ]
    refine ⟨v, hv_sq, hv_eq, fun hsym => ?_⟩
    -- Exchange sign `+1` -> `v j i = v i j` for all `i ≠ j`
    have hsym_all : ∀ i j, i ≠ j → v j i = v i j := by
      intro i j hij
      obtain ⟨τ', h1, h2⟩ := perm_exists_pair_map h01 hij
      have hmap := congrArg (ρ τ') hsym
      rw [hv_eq τ' z1 z0 h01.symm, hv_eq τ' z0 z1 h01, h1, h2] at hmap
      exact hmap
    let q : Fin e → Fin e → N := fun i j => v i j / b j
    have hv_ne : ∀ i j, i ≠ j → v i j ≠ 0 := fun i j hij h0 =>
      mul_ne_zero (hb_ne i) (hb_ne j) (by rw [← hv_sq i j hij, h0]; ring)
    have hq_ne : ∀ i j, i ≠ j → q i j ≠ 0 := fun i j hij =>
      div_ne_zero (hv_ne i j hij) (hb_ne j)
    have hq_inv : ∀ i j, i ≠ j → q i j * q j i = 1 := fun i j hij => by
      simp only [q, hsym_all i j hij]
      have hmul : v i j / b j * (v i j / b i) = v i j ^ 2 / (b i * b j) := by ring
      rw [hmul, hv_sq i j hij, div_self (mul_ne_zero (hb_ne i) (hb_ne j))]
    have hq_tri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (q i j * q j k * q k i) ^ 2 = 1 := by
      intro i j k hij hjk hik
      simp only [q, mul_pow, div_pow, hv_sq i j hij, hv_sq j k hjk, hv_sq k i hik.symm]
      field_simp [hb_ne i, hb_ne j, hb_ne k]
    have hq_eq : ∀ σ i j, i ≠ j → ρ σ (q i j) = q (σ i) (σ j) := fun σ i j hij => by
      simp only [q, map_div₀, hv_eq σ i j hij, hb_eq σ j]
    obtain ⟨d, hd_ne, hd_eq, ε', hε'2, hd_ratio⟩ :=
      equivariant_cocycle_coboundary (by omega) ρ x hx_inj hx_eq q hq_ne hq_inv hq_tri hq_eq
    let C : N := b z0 / d z0 ^ 2
    have hC_ne : C ≠ 0 := div_ne_zero (hb_ne z0) (pow_ne_zero 2 (hd_ne z0))
    have hC_eq : ∀ i, b i = C * d i ^ 2 := by
      intro i
      by_cases hiz : i = z0
      · subst hiz; simp only [C]; field_simp [hd_ne z0]
      · have hrat := congrArg (fun z : N => z ^ 2) (hd_ratio i z0 hiz)
        rw [div_pow, mul_pow, hε'2, one_mul] at hrat
        simp only [q, div_pow, hv_sq i z0 hiz] at hrat
        simp only [C]
        have hnz1 : d z0 ^ 2 ≠ 0 := pow_ne_zero 2 (hd_ne z0)
        have hnz2 : b z0 ^ 2 ≠ 0 := pow_ne_zero 2 (hb_ne z0)
        have h1 : d i ^ 2 * b z0 ^ 2 = (b i * b z0) * d z0 ^ 2 :=
          (div_eq_div_iff hnz1 hnz2).mp hrat
        have h2 : d i ^ 2 * b z0 = b i * d z0 ^ 2 := by
          apply mul_right_cancel₀ (hb_ne z0)
          linear_combination h1
        field_simp [hd_ne z0]
        linear_combination -h2
    have hCK : C ∈ K := by
      apply hfixK
      intro σ
      simp only [C, map_div₀, map_pow, hb_eq, hd_eq]
      have h := hC_eq (σ z0)
      field_simp [hd_ne (σ z0)]
      linear_combination h
    refine ⟨C, hCK, hC_ne,
      ⟨t * c z0 * d z0, fun σ hσ => by
        have hσ' : σ z0 = z0 := hσ
        simp only [map_mul, ht_fix σ, hc_eq, hd_eq, hσ'], ?_⟩,
      ⟨d z0, fun σ hσ => by
        have hσ' : σ z0 = z0 := hσ
        rw [hd_eq, hσ'], hC_eq z0⟩⟩
    rw [hH_eq z0, hC_eq z0, ← ht_sq]
    ring
  · -- Case 2: `[H] = [δ]`; impossible for `e ≥ 5`, gives `e = 4` condition
    right
    have he4 : e = 4 := by
      by_contra hne4
      have he5 : 5 ≤ e := by omega
      let z3 : Fin e := ⟨3, by omega⟩
      let z4 : Fin e := ⟨4, by omega⟩
      have h34 : z3 ≠ z4 := by simp [z3, z4]
      let σ : Perm (Fin e) := swap z3 z4
      have hσ0 : σ z0 = z0 := swap_apply_of_ne_of_ne (by simp [z0, z3]) (by simp [z0, z4])
      have hσ1 : σ z1 = z1 := swap_apply_of_ne_of_ne (by simp [z1, z3]) (by simp [z1, z4])
      have hσ2 : σ z2 = z2 := swap_apply_of_ne_of_ne (by simp [z2, z3]) (by simp [z2, z4])
      have hfix_t : ρ σ t = t := by
        simp only [t, map_div₀, map_mul, hu_eq σ z0 z1 h01, hu_eq σ z1 z2 h12,
          hu_eq σ z2 z0 h02.symm, hH_fix σ, hb_eq, hσ0, hσ1, hσ2]
      have hneg_t : ρ σ t / t = -1 := by
        have h := hsign σ
        change ρ σ t / t = ((Perm.sign σ : ℤ) : N) at h
        rw [Perm.sign_swap h34] at h
        simpa using h
      rw [hfix_t, div_self ht_ne] at hneg_t
      have h2 : (2 : N) = 0 := by linear_combination hneg_t
      exact two_ne_zero h2
    have hsδ_ne : sδ ≠ 0 := fun h0 => hδ0 (by rw [← hsδ2, h0]; ring)
    let k : N := t / sδ
    have hk_ne : k ≠ 0 := div_ne_zero ht_ne hsδ_ne
    have hk_fix : ∀ σ, ρ σ k = k := by
      intro σ
      have hσt : ρ σ t = ((Perm.sign σ : ℤ) : N) * t := by
        have h := hsign σ
        change ρ σ t / t = ((Perm.sign σ : ℤ) : N) at h
        exact (div_eq_iff ht_ne).mp h
      simp only [k, map_div₀, hσt, hsδ_eq σ]
      have hsn : ((Perm.sign σ : ℤ) : N) ≠ 0 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      field_simp [hsn, hsδ_ne]
    refine ⟨he4, u z0 z1 / k, ?_, ?_⟩
    · intro σ hσ0 hσ1
      have h0' : σ z0 = z0 := hσ0
      have h1' : σ z1 = z1 := hσ1
      rw [map_div₀, hu_eq σ z0 z1 h01, h0', h1', hk_fix σ]
    · change (u z0 z1 / k) ^ 2 = δ * b z0 * b z1
      rw [div_pow, hu_sq z0 z1 h01]
      have hk2 : k ^ 2 = H / δ := by simp only [k, div_pow, ht_sq, hsδ2]
      rw [hk2]
      field_simp [hδ0, hH_ne]

end TwoSheetDescent

section DiagonalExchangeSign

/-- Abstract diagonal-exchange parity lemma (§5.3, lines 1296–1300):
If `N` embeds into `FractionRing (PowerSeries R)` (`R` a field of char 0) via `φ`,
an involution `τ` acts via the `X ↦ -X` series involution `negX`, and `v ∈ N`
satisfies `τ v = ±v` and `v^2 = b * τ b` where `φ b` is of the form `X^(2m) * unit`
(even valuation), then `τ v = v`! -/
theorem exchange_sign_positive_of_even_val {N R : Type} [Field N] [Field R] [CharZero R]
    (φ : N →+* FractionRing (PowerSeries R))
    (τ : N ≃+* N)
    (negX : PowerSeries R →+* PowerSeries R)
    (hnegX_const : ∀ r : R, negX (PowerSeries.C r) = PowerSeries.C r)
    (hnegX_X : negX PowerSeries.X = -PowerSeries.X)
    (hcomm : ∀ (z : N) (p q : PowerSeries R), q ≠ 0 →
      φ z = algebraMap (PowerSeries R) _ p / algebraMap (PowerSeries R) _ q →
      φ (τ z) = algebraMap (PowerSeries R) _ (negX p) / algebraMap (PowerSeries R) _ (negX q))
    {v b : N}
    (hv_sq : v ^ 2 = b * τ b) (hv_sign : τ v = v ∨ τ v = -v)
    {k : ℕ} {u₀ u₁ : PowerSeries R}
    (hu0 : PowerSeries.constantCoeff u₀ ≠ 0) (hu1 : PowerSeries.constantCoeff u₁ ≠ 0)
    (hval : φ b = algebraMap (PowerSeries R) _ (PowerSeries.X ^ (2 * k) * u₀) /
                  algebraMap (PowerSeries R) _ u₁) :
    τ v = v := by
  rcases hv_sign with h | h
  · exact h
  exfalso
  have hinj : Function.Injective (algebraMap (PowerSeries R) (FractionRing (PowerSeries R))) :=
    IsFractionRing.injective _ _
  have hu1_ne : u₁ ≠ 0 := fun h0 => hu1 (by rw [h0, map_zero])
  have hnegX_unit : ∀ s : PowerSeries R, PowerSeries.constantCoeff (negX s) = PowerSeries.constantCoeff s := by
    intro s
    have hdvd : PowerSeries.X ∣ s - PowerSeries.C (PowerSeries.constantCoeff s) := by
      rw [PowerSeries.X_dvd_iff]
      simp
    obtain ⟨t, ht⟩ := hdvd
    have hs : s = PowerSeries.C (PowerSeries.constantCoeff s) + PowerSeries.X * t :=
      eq_add_of_sub_eq' ht
    conv_lhs => rw [hs, map_add, hnegX_const, map_mul, hnegX_X]
    simp
  have hnegX_ne : negX u₁ ≠ 0 := fun h0 => hu1 (by rw [← hnegX_unit u₁, h0, map_zero])
  have hτb : φ (τ b) = algebraMap (PowerSeries R) _ (PowerSeries.X ^ (2 * k) * negX u₀) /
      algebraMap (PowerSeries R) _ (negX u₁) := by
    have h1 := hcomm b (PowerSeries.X ^ (2 * k) * u₀) u₁ hu1_ne hval
    rw [map_mul, map_pow, hnegX_X, neg_pow, (even_two.mul_right k).neg_one_pow, one_mul] at h1
    exact h1
  let rhs : PowerSeries R := u₀ * negX u₀ * u₁ * negX u₁
  have hXne : (PowerSeries.X : PowerSeries R) ≠ 0 := PowerSeries.X_ne_zero
  let z : FractionRing (PowerSeries R) :=
    φ v * algebraMap (PowerSeries R) _ (u₁ * negX u₁) / algebraMap (PowerSeries R) _ (PowerSeries.X ^ (2 * k))
  have hz2 : z ^ 2 = algebraMap (PowerSeries R) _ rhs := by
    have hφv2 : (φ v) ^ 2 = φ b * φ (τ b) := by rw [← map_pow, hv_sq, map_mul]
    simp only [z, div_pow, mul_pow, hφv2, hval, hτb, rhs, map_mul, map_pow]
    have hιu1 : algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) u₁ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hu1_ne
    have hιnu1 : algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) (negX u₁) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hnegX_ne
    have hιX : algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) PowerSeries.X ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hXne
    field_simp [hιu1, hιnu1, hιX]
  have hint : IsIntegral (PowerSeries R) z := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C rhs, Polynomial.monic_X_pow_sub_C rhs (by decide), ?_⟩
    simp [hz2]
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hφv : φ v = algebraMap (PowerSeries R) _ (PowerSeries.X ^ (2 * k) * s) /
      algebraMap (PowerSeries R) _ (u₁ * negX u₁) := by
    have h1 : algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) s =
        φ v * algebraMap (PowerSeries R) _ (u₁ * negX u₁) /
          algebraMap (PowerSeries R) _ (PowerSeries.X ^ (2 * k)) := hs
    have hιu : algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) (u₁ * negX u₁) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (mul_ne_zero hu1_ne hnegX_ne)
    have hιX : algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) (PowerSeries.X ^ (2 * k)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (pow_ne_zero _ hXne)
    rw [map_mul]
    field_simp [hιu, hιX] at h1 ⊢
    linear_combination -h1
  have hs_const : PowerSeries.constantCoeff s ≠ 0 := by
    intro h0
    have hs2 : s ^ 2 = rhs := hinj (by rw [map_pow, hs, hz2])
    have hc := congrArg PowerSeries.constantCoeff hs2
    simp only [map_pow, h0, zero_pow two_ne_zero, rhs, map_mul, hnegX_unit] at hc
    have hprod : PowerSeries.constantCoeff u₀ * PowerSeries.constantCoeff u₀ *
        PowerSeries.constantCoeff u₁ * PowerSeries.constantCoeff u₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hu0) hu1) hu1
    exact hprod hc.symm
  have hτv := hcomm v (PowerSeries.X ^ (2 * k) * s) (u₁ * negX u₁) (mul_ne_zero hu1_ne hnegX_ne) hφv
  rw [h, map_neg, hφv] at hτv
  have hneg_num : negX (PowerSeries.X ^ (2 * k) * s) = PowerSeries.X ^ (2 * k) * negX s := by
    rw [map_mul, map_pow, hnegX_X, neg_pow, (even_two.mul_right k).neg_one_pow, one_mul]
  rw [hneg_num] at hτv
  have hdn1 : algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) (u₁ * negX u₁) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (mul_ne_zero hu1_ne hnegX_ne)
  have hdn2 : algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) (negX (u₁ * negX u₁)) ≠ 0 := by
    apply (map_ne_zero_iff _ hinj).mpr
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    rw [hnegX_unit, map_mul, hnegX_unit, map_zero] at hc
    exact mul_ne_zero hu1 hu1 hc
  have hcross : -(PowerSeries.X ^ (2 * k) * s * negX (u₁ * negX u₁)) =
      PowerSeries.X ^ (2 * k) * negX s * (u₁ * negX u₁) := by
    apply hinj
    simp only [map_neg, map_mul]
    have h' := hτv
    field_simp [hdn1, hdn2] at h'
    simp only [map_mul] at h' ⊢
    linear_combination h'
  have hcancel : -(s * negX (u₁ * negX u₁)) = negX s * (u₁ * negX u₁) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * k) hXne)
    linear_combination hcross
  have hconst := congrArg PowerSeries.constantCoeff hcancel
  simp only [map_neg, map_mul, hnegX_unit] at hconst
  have h2c : (2 : R) * (PowerSeries.constantCoeff s *
      (PowerSeries.constantCoeff u₁ * PowerSeries.constantCoeff u₁)) = 0 := by
    linear_combination -hconst
  have hne : (2 : R) * (PowerSeries.constantCoeff s *
      (PowerSeries.constantCoeff u₁ * PowerSeries.constantCoeff u₁)) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero hs_const (mul_ne_zero hu1 hu1))
  exact hne h2c

end DiagonalExchangeSign

end Ivrii.Formal
