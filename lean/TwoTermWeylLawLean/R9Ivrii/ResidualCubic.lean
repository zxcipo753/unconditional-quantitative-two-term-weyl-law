module
public import TwoTermWeylLawLean.R9Ivrii.OneSheetDescent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## Residual cubic square-class descent (§12.2)

Implements the residual cubic calculation of Section 12.2:
for a repeated cubic `W = M M R`, `U = M R`, with cuts `L₀, L₁, L₂`,
if `a(P) * b = w^2` in `E_U(P)` with `a(P) ∈ K_{L₁}(P)^*` and `b ∈ E_R^*`,
then `[a(P)]` descends to `K_{L₁}`:
1. Case 1 (`M` available in `R`): norm down to `K_{L₁}` and eliminate `δ_M(L₂)`
   via the non-vanishing and support-parity test (`residual_cubic_case_available`).
2. Case 2 (`M` unavailable in `R`): form `T₀ = a(P) + a(P') + 2 √u ∈ K'(Q)`,
   apply one-sheet descent twice (first over `K'` along `E_R/K'`, then after
   a multiquadratic sign flip in `K'` over `K_{L₂}` along `K'/K_{L₂}`),
   deriving a contradiction to non-self-transfer of `δ_M(L₁)` (`residual_cubic_case_unavailable`). -/

@[expose] public section
noncomputable section
open Equiv
namespace Ivrii.Formal

section S3CubicHelpers

/-- In `Perm (Fin 3)`, any automorphism action fixing `a` under both `swap 1 2` and `swap 0 2`
fixes `a` under all of `Perm (Fin 3)`. -/
theorem perm_fin3_fixed_of_two_swaps {M : Type*} [Field M]
    (ρ : Perm (Fin 3) →* (M ≃+* M)) {a : M}
    (h12 : ρ (swap 1 2) a = a) (h02 : ρ (swap 0 2) a = a) :
    ∀ σ : Perm (Fin 3), ρ σ a = a := by
  have h01 : ρ (swap 0 1) a = a := by
    have hmul : (swap (0 : Fin 3) 1) = swap 0 2 * swap 1 2 * swap 0 2 := by decide
    rw [hmul, map_mul, map_mul]
    change ρ (swap 0 2) (ρ (swap 1 2) (ρ (swap 0 2) a)) = a
    rw [h02, h12, h02]
  have hswap : ∀ x y : Fin 3, x ≠ y → ρ (swap x y) a = a := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact h01
    · exact h02
    · rw [swap_comm]; exact h01
    · exact absurd rfl hxy
    · exact h12
    · rw [swap_comm]; exact h02
    · rw [swap_comm]; exact h12
    · exact absurd rfl hxy
  intro σ
  induction σ using Perm.swap_induction_on with
  | one => rw [map_one]; rfl
  | swap_mul f x y hxy ih =>
    rw [map_mul]
    change ρ (swap x y) (ρ f a) = a
    rw [ih, hswap x y hxy]

/-- Cubic norm from the `Stab(1)` one-sheet field `P₁` down to `K₁`. -/
def cubicNorm {M : Type*} [Field M] (ρ : Perm (Fin 3) →* (M ≃+* M)) (z : M) : M :=
  z * ρ (swap 1 0) z * ρ (swap 1 2) z

theorem cubicNorm_mul {M : Type*} [Field M] (ρ : Perm (Fin 3) →* (M ≃+* M)) (x y : M) :
    cubicNorm ρ (x * y) = cubicNorm ρ x * cubicNorm ρ y := by
  simp only [cubicNorm, map_mul]
  ring

theorem cubicNorm_pow_two {M : Type*} [Field M] (ρ : Perm (Fin 3) →* (M ≃+* M)) (x : M) :
    cubicNorm ρ (x ^ 2) = (cubicNorm ρ x) ^ 2 := by
  simp only [sq, cubicNorm_mul]

theorem cubicNorm_of_fixed {M : Type*} [Field M] (ρ : Perm (Fin 3) →* (M ≃+* M)) {c : M}
    (hc : ∀ σ : Perm (Fin 3), ρ σ c = c) :
    cubicNorm ρ c = c ^ 3 := by
  simp only [cubicNorm, hc]
  ring

/-- For `z` fixed by `swap 0 2` (i.e. in the `Q`-sheet `P₁`), `cubicNorm ρ z` is `S_3`-invariant. -/
theorem cubicNorm_invariant {M : Type*} [Field M] (ρ : Perm (Fin 3) →* (M ≃+* M)) {z : M}
    (hz : ρ (swap 0 2) z = z) :
    ∀ σ : Perm (Fin 3), ρ σ (cubicNorm ρ z) = cubicNorm ρ z := by
  apply perm_fin3_fixed_of_two_swaps ρ
  · -- action of `swap 1 2`
    simp only [cubicNorm, map_mul]
    have h1 : ρ (swap 1 2) (ρ (swap 1 0) z) = ρ (swap 1 0) z := by
      have hid : (swap (1 : Fin 3) 2) * swap 1 0 = swap 1 0 * swap 0 2 := by decide
      calc ρ (swap 1 2) (ρ (swap 1 0) z) = ρ (swap 1 2 * swap 1 0) z := by rw [map_mul]; rfl
        _ = ρ (swap 1 0 * swap 0 2) z := by rw [hid]
        _ = ρ (swap 1 0) (ρ (swap 0 2) z) := by rw [map_mul]; rfl
        _ = ρ (swap 1 0) z := by rw [hz]
    have h2 : ρ (swap 1 2) (ρ (swap 1 2) z) = z := by
      have hid : (swap (1 : Fin 3) 2) * swap 1 2 = 1 := by decide
      calc ρ (swap 1 2) (ρ (swap 1 2) z) = ρ (swap 1 2 * swap 1 2) z := by rw [map_mul]; rfl
        _ = ρ 1 z := by rw [hid]
        _ = z := by rw [map_one]; rfl
    rw [h1, h2]
    ring
  · -- action of `swap 0 2`
    simp only [cubicNorm, map_mul, hz]
    have h1 : ρ (swap 0 2) (ρ (swap 1 0) z) = ρ (swap 1 2) z := by
      have hid : (swap (0 : Fin 3) 2) * swap 1 0 = swap 1 2 * swap 0 2 := by decide
      calc ρ (swap 0 2) (ρ (swap 1 0) z) = ρ (swap 0 2 * swap 1 0) z := by rw [map_mul]; rfl
        _ = ρ (swap 1 2 * swap 0 2) z := by rw [hid]
        _ = ρ (swap 1 2) (ρ (swap 0 2) z) := by rw [map_mul]; rfl
        _ = ρ (swap 1 2) z := by rw [hz]
    have h2 : ρ (swap 0 2) (ρ (swap 1 2) z) = ρ (swap 1 0) z := by
      have hid : (swap (0 : Fin 3) 2) * swap 1 2 = swap 1 0 * swap 0 2 := by decide
      calc ρ (swap 0 2) (ρ (swap 1 2) z) = ρ (swap 0 2 * swap 1 2) z := by rw [map_mul]; rfl
        _ = ρ (swap 1 0 * swap 0 2) z := by rw [hid]
        _ = ρ (swap 1 0) (ρ (swap 0 2) z) := by rw [map_mul]; rfl
        _ = ρ (swap 1 0) z := by rw [hz]
    rw [h1, h2]
    ring

/-- The product `a₀ * a₁ * a₂` of the three conjugates of `a₀` (fixed by `swap 1 2`) is `S_3`-invariant. -/
theorem cubic_triplet_prod_invariant {M : Type*} [Field M] (ρ : Perm (Fin 3) →* (M ≃+* M))
    {a₀ : M} (ha₀ : ρ (swap 1 2) a₀ = a₀) :
    ∀ σ : Perm (Fin 3), ρ σ (a₀ * ρ (swap 0 1) a₀ * ρ (swap 0 2) a₀) =
      a₀ * ρ (swap 0 1) a₀ * ρ (swap 0 2) a₀ := by
  apply perm_fin3_fixed_of_two_swaps ρ
  · simp only [map_mul, ha₀]
    have h1 : ρ (swap 1 2) (ρ (swap 0 1) a₀) = ρ (swap 0 2) a₀ := by
      have hid : (swap (1 : Fin 3) 2) * swap 0 1 = swap 0 2 * swap 1 2 := by decide
      calc ρ (swap 1 2) (ρ (swap 0 1) a₀) = ρ (swap 1 2 * swap 0 1) a₀ := by rw [map_mul]; rfl
        _ = ρ (swap 0 2 * swap 1 2) a₀ := by rw [hid]
        _ = ρ (swap 0 2) (ρ (swap 1 2) a₀) := by rw [map_mul]; rfl
        _ = ρ (swap 0 2) a₀ := by rw [ha₀]
    have h2 : ρ (swap 1 2) (ρ (swap 0 2) a₀) = ρ (swap 0 1) a₀ := by
      have hid : (swap (1 : Fin 3) 2) * swap 0 2 = swap 0 1 * swap 1 2 := by decide
      calc ρ (swap 1 2) (ρ (swap 0 2) a₀) = ρ (swap 1 2 * swap 0 2) a₀ := by rw [map_mul]; rfl
        _ = ρ (swap 0 1 * swap 1 2) a₀ := by rw [hid]
        _ = ρ (swap 0 1) (ρ (swap 1 2) a₀) := by rw [map_mul]; rfl
        _ = ρ (swap 0 1) a₀ := by rw [ha₀]
    rw [h1, h2]
    ring
  · simp only [map_mul]
    have h1 : ρ (swap 0 2) (ρ (swap 0 1) a₀) = ρ (swap 0 1) a₀ := by
      have hid : (swap (0 : Fin 3) 2) * swap 0 1 = swap 0 1 * swap 1 2 := by decide
      calc ρ (swap 0 2) (ρ (swap 0 1) a₀) = ρ (swap 0 2 * swap 0 1) a₀ := by rw [map_mul]; rfl
        _ = ρ (swap 0 1 * swap 1 2) a₀ := by rw [hid]
        _ = ρ (swap 0 1) (ρ (swap 1 2) a₀) := by rw [map_mul]; rfl
        _ = ρ (swap 0 1) a₀ := by rw [ha₀]
    have h2 : ρ (swap 0 2) (ρ (swap 0 2) a₀) = a₀ := by
      have hid : (swap (0 : Fin 3) 2) * swap 0 2 = 1 := by decide
      calc ρ (swap 0 2) (ρ (swap 0 2) a₀) = ρ (swap 0 2 * swap 0 2) a₀ := by rw [map_mul]; rfl
        _ = ρ 1 a₀ := by rw [hid]
        _ = a₀ := by rw [map_one]; rfl
    rw [h1, h2]
    ring

/-- The residual product `u = a₀ * a₂` has `cubicNorm ρ u = (a₀ * a₁ * a₂)^2`. -/
theorem cubicNorm_residual_prod {M : Type*} [Field M] (ρ : Perm (Fin 3) →* (M ≃+* M))
    {a₀ : M} (ha₀ : ρ (swap 1 2) a₀ = a₀) :
    cubicNorm ρ (a₀ * ρ (swap 0 2) a₀) = (a₀ * ρ (swap 0 1) a₀ * ρ (swap 0 2) a₀) ^ 2 := by
  simp only [cubicNorm, map_mul]
  have h10 : ρ (swap 1 0) a₀ = ρ (swap 0 1) a₀ := by rw [swap_comm]
  have h10_02 : ρ (swap 1 0) (ρ (swap 0 2) a₀) = ρ (swap 0 2) a₀ := by
    have hid : (swap (1 : Fin 3) 0) * swap 0 2 = swap 0 2 * swap 1 2 := by decide
    calc ρ (swap 1 0) (ρ (swap 0 2) a₀) = ρ (swap 1 0 * swap 0 2) a₀ := by rw [map_mul]; rfl
      _ = ρ (swap 0 2 * swap 1 2) a₀ := by rw [hid]
      _ = ρ (swap 0 2) (ρ (swap 1 2) a₀) := by rw [map_mul]; rfl
      _ = ρ (swap 0 2) a₀ := by rw [ha₀]
  have h12_02 : ρ (swap 1 2) (ρ (swap 0 2) a₀) = ρ (swap 0 1) a₀ := by
    have hid : (swap (1 : Fin 3) 2) * swap 0 2 = swap 0 1 * swap 1 2 := by decide
    calc ρ (swap 1 2) (ρ (swap 0 2) a₀) = ρ (swap 1 2 * swap 0 2) a₀ := by rw [map_mul]; rfl
      _ = ρ (swap 0 1 * swap 1 2) a₀ := by rw [hid]
      _ = ρ (swap 0 1) (ρ (swap 1 2) a₀) := by rw [map_mul]; rfl
      _ = ρ (swap 0 1) a₀ := by rw [ha₀]
  rw [h10, h10_02, ha₀, h12_02]
  ring

/-- If `u = a₀ * a₂` is a square in the `Q`-sheet `P₁`, then `[a₀]` descends to `K₁` in `P₀`. -/
theorem descent_of_residual_prod_sq {M : Type*} [Field M]
    {K₁ N₁ P₀ P₁ : Subfield M} (hP₀N : P₀ ≤ N₁) (hP₁N : P₁ ≤ N₁)
    (ρ : Perm (Fin 3) →* (M ≃+* M))
    (hN : ∀ σ z, z ∈ N₁ → ρ σ z ∈ N₁)
    (hfixK : ∀ z ∈ N₁, (∀ σ : Perm (Fin 3), ρ σ z = z) → z ∈ K₁)
    (hKfix : ∀ z ∈ K₁, ∀ σ : Perm (Fin 3), ρ σ z = z)
    (hfixP₀ : ∀ z ∈ N₁, ρ (swap 1 2) z = z → z ∈ P₀)
    (hP₀fix : ∀ z ∈ P₀, ρ (swap 1 2) z = z)
    (hP₁fix : ∀ z ∈ P₁, ρ (swap 0 2) z = z)
    {a₀ z : M} (ha₀ : a₀ ∈ P₀) (ha₀_ne : a₀ ≠ 0)
    (hzP₁ : z ∈ P₁) (huz : a₀ * ρ (swap 0 2) a₀ = z ^ 2) :
    ∃ c ∈ K₁, c ≠ 0 ∧ ∃ r ∈ P₀, a₀ = c * r ^ 2 := by
  let a₁ := ρ (swap 0 1) a₀
  let a₂ := ρ (swap 0 2) a₀
  let c := a₀ * a₁ * a₂
  have hcN : c ∈ N₁ :=
    N₁.mul_mem (N₁.mul_mem (hP₀N ha₀) (hN _ a₀ (hP₀N ha₀))) (hN _ a₀ (hP₀N ha₀))
  have hcK : c ∈ K₁ := hfixK c hcN (cubic_triplet_prod_invariant ρ (hP₀fix a₀ ha₀))
  have ha₁_ne : a₁ ≠ 0 := (map_ne_zero (ρ (swap 0 1))).mpr ha₀_ne
  have ha₂_ne : a₂ ≠ 0 := (map_ne_zero (ρ (swap 0 2))).mpr ha₀_ne
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero ha₀_ne ha₁_ne) ha₂_ne
  have hz_ne : z ≠ 0 := fun h0 => mul_ne_zero ha₀_ne ha₂_ne (by rw [huz, h0]; ring)
  have ha₁_eq : a₁ = c * (z⁻¹) ^ 2 := by
    have hcu : c = (a₀ * a₂) * a₁ := by simp only [c]; ring
    rw [hcu, huz, inv_pow]
    field_simp [hz_ne]
  let r := ρ (swap 0 1) z⁻¹
  have hrN : r ∈ N₁ := hN (swap 0 1) z⁻¹ (N₁.inv_mem (hP₁N hzP₁))
  have hrP₀ : r ∈ P₀ := by
    apply hfixP₀ r hrN
    have hid : (swap (1 : Fin 3) 2) * swap 0 1 = swap 0 1 * swap 0 2 := by decide
    calc ρ (swap 1 2) (ρ (swap 0 1) z⁻¹)
        = ρ (swap 1 2 * swap 0 1) z⁻¹ := by rw [map_mul]; rfl
      _ = ρ (swap 0 1 * swap 0 2) z⁻¹ := by rw [hid]
      _ = ρ (swap 0 1) (ρ (swap 0 2) z⁻¹) := by rw [map_mul]; rfl
      _ = ρ (swap 0 1) z⁻¹ := by rw [map_inv₀, hP₁fix z hzP₁]
  refine ⟨c, hcK, hc_ne, r, hrP₀, ?_⟩
  have hact := congrArg (ρ (swap 0 1)) ha₁_eq
  have hswap01 : ρ (swap 0 1) a₁ = a₀ := by
    have hid : (swap (0 : Fin 3) 1) * swap 0 1 = 1 := by decide
    calc ρ (swap 0 1) (ρ (swap 0 1) a₀) = ρ (swap 0 1 * swap 0 1) a₀ := by rw [map_mul]; rfl
      _ = ρ 1 a₀ := by rw [hid]
      _ = a₀ := by rw [map_one]; rfl
  rw [hswap01, map_mul, hKfix c hcK (swap 0 1), map_pow] at hact
  exact hact

end S3CubicHelpers

section Case1Available

/-- Residual cubic descent, Case 1 (`M` available in `R`, §12.2 lines 3136–3157):
if `u = a₀ * a₂` has class in `V₁` or `V₁ · δ₂` inside `P₁`, and `cubicNorm ρ δ₂`
does not lie in `V₁` modulo `(K₁^*)^2`, then `[a₀]` descends to `K₁` in `P₀`. -/
theorem residual_cubic_case_available {M : Type*} [Field M]
    {K₁ N₁ P₀ P₁ : Subfield M} (hP₀N : P₀ ≤ N₁) (hP₁N : P₁ ≤ N₁) (hK₁P₁ : K₁ ≤ P₁)
    (ρ : Perm (Fin 3) →* (M ≃+* M))
    (hN : ∀ σ z, z ∈ N₁ → ρ σ z ∈ N₁)
    (hfixK : ∀ z ∈ N₁, (∀ σ : Perm (Fin 3), ρ σ z = z) → z ∈ K₁)
    (hKfix : ∀ z ∈ K₁, ∀ σ : Perm (Fin 3), ρ σ z = z)
    (hfixP₀ : ∀ z ∈ N₁, ρ (swap 1 2) z = z → z ∈ P₀)
    (hP₀fix : ∀ z ∈ P₀, ρ (swap 1 2) z = z)
    (hP₁fix : ∀ z ∈ P₁, ρ (swap 0 2) z = z)
    {a₀ δ₂ : M} (ha₀ : a₀ ∈ P₀) (ha₀_ne : a₀ ≠ 0)
    (V₁ : Set M) (hV_K : ∀ v ∈ V₁, v ∈ K₁) (hV_ne : ∀ v ∈ V₁, v ≠ 0)
    (hV_inv : ∀ v ∈ V₁, v⁻¹ ∈ V₁)
    (hker : ∃ v ∈ V₁, (∃ z ∈ P₁, a₀ * ρ (swap 0 2) a₀ = v * z ^ 2) ∨
                      (∃ z ∈ P₁, a₀ * ρ (swap 0 2) a₀ = v * δ₂ * z ^ 2))
    (hnorm_not_mem : ∀ v ∈ V₁, ∀ t ∈ K₁, cubicNorm ρ δ₂ ≠ v * t ^ 2) :
    ∃ c ∈ K₁, c ≠ 0 ∧ ∃ r ∈ P₀, a₀ = c * r ^ 2 := by
  let a₁ := ρ (swap 0 1) a₀
  let a₂ := ρ (swap 0 2) a₀
  let c_norm := a₀ * a₁ * a₂
  have hcN : c_norm ∈ N₁ :=
    N₁.mul_mem (N₁.mul_mem (hP₀N ha₀) (hN _ a₀ (hP₀N ha₀))) (hN _ a₀ (hP₀N ha₀))
  have hcK : c_norm ∈ K₁ := hfixK c_norm hcN (cubic_triplet_prod_invariant ρ (hP₀fix a₀ ha₀))
  have ha₁_ne : a₁ ≠ 0 := (map_ne_zero (ρ (swap 0 1))).mpr ha₀_ne
  have ha₂_ne : a₂ ≠ 0 := (map_ne_zero (ρ (swap 0 2))).mpr ha₀_ne
  have hnu : cubicNorm ρ (a₀ * a₂) = c_norm ^ 2 := cubicNorm_residual_prod ρ (hP₀fix a₀ ha₀)
  obtain ⟨v, hvV, hcase | hcase⟩ := hker
  · obtain ⟨z, hzP₁, huz⟩ := hcase
    have hvK : v ∈ K₁ := hV_K v hvV
    have hv_ne : v ≠ 0 := hV_ne v hvV
    have hz_ne : z ≠ 0 := fun h0 => mul_ne_zero ha₀_ne ha₂_ne (by rw [huz, h0]; ring)
    have hNzK : cubicNorm ρ z ∈ K₁ := by
      apply hfixK _ _ (cubicNorm_invariant ρ (hP₁fix z hzP₁))
      exact N₁.mul_mem (N₁.mul_mem (hP₁N hzP₁) (hN _ z (hP₁N hzP₁))) (hN _ z (hP₁N hzP₁))
    have hNz_ne : cubicNorm ρ z ≠ 0 := by
      simp only [cubicNorm]
      exact mul_ne_zero (mul_ne_zero hz_ne ((map_ne_zero _).mpr hz_ne)) ((map_ne_zero _).mpr hz_ne)
    have hnorm := congrArg (cubicNorm ρ) huz
    rw [hnu, cubicNorm_mul, cubicNorm_of_fixed ρ (hKfix v hvK), cubicNorm_pow_two] at hnorm
    have hv_sq : v = (c_norm / (v * cubicNorm ρ z)) ^ 2 := by
      rw [div_pow, mul_pow]
      field_simp [hv_ne, hNz_ne]
      dsimp only [c_norm] at hnorm
      linear_combination -hnorm
    have hsqP₁ : (c_norm / (v * cubicNorm ρ z)) * z ∈ P₁ :=
      P₁.mul_mem (hK₁P₁ (K₁.div_mem hcK (K₁.mul_mem hvK hNzK))) hzP₁
    have hu_sq : a₀ * ρ (swap 0 2) a₀ = ((c_norm / (v * cubicNorm ρ z)) * z) ^ 2 := by
      rw [mul_pow, ← hv_sq, ← huz]
    exact descent_of_residual_prod_sq hP₀N hP₁N ρ hN hfixK hKfix hfixP₀ hP₀fix hP₁fix
      ha₀ ha₀_ne hsqP₁ hu_sq
  · exfalso
    obtain ⟨z, hzP₁, huz⟩ := hcase
    have hvK : v ∈ K₁ := hV_K v hvV
    have hv_ne : v ≠ 0 := hV_ne v hvV
    have hz_ne : z ≠ 0 := fun h0 => mul_ne_zero ha₀_ne ha₂_ne (by rw [huz, h0]; ring)
    have hNzK : cubicNorm ρ z ∈ K₁ := by
      apply hfixK _ _ (cubicNorm_invariant ρ (hP₁fix z hzP₁))
      exact N₁.mul_mem (N₁.mul_mem (hP₁N hzP₁) (hN _ z (hP₁N hzP₁))) (hN _ z (hP₁N hzP₁))
    have hNz_ne : cubicNorm ρ z ≠ 0 := by
      simp only [cubicNorm]
      exact mul_ne_zero (mul_ne_zero hz_ne ((map_ne_zero _).mpr hz_ne)) ((map_ne_zero _).mpr hz_ne)
    have hnorm := congrArg (cubicNorm ρ) huz
    rw [hnu, cubicNorm_mul, cubicNorm_mul, cubicNorm_of_fixed ρ (hKfix v hvK),
      cubicNorm_pow_two] at hnorm
    have hδ_eq : cubicNorm ρ δ₂ = v⁻¹ * (c_norm / (v * cubicNorm ρ z)) ^ 2 := by
      rw [div_pow, mul_pow]
      field_simp [hv_ne, hNz_ne]
      dsimp only [c_norm] at hnorm
      linear_combination -hnorm
    exact hnorm_not_mem v⁻¹ (hV_inv v hvV) (c_norm / (v * cubicNorm ρ z))
      (K₁.div_mem hcK (K₁.mul_mem hvK hNzK)) hδ_eq

end Case1Available

section MultiquadraticSignFlip

theorem mem_sup_l {M : Type} [Field M] {F G : Subfield M} {x : M} (hx : x ∈ F) : x ∈ F ⊔ G :=
  le_sup_left (a := F) (b := G) hx

theorem mem_sup_r {M : Type} [Field M] {F G : Subfield M} {x : M} (hx : x ∈ G) : x ∈ F ⊔ G :=
  le_sup_right (a := F) (b := G) hx

theorem le_adjoin_sub {M : Type} [Field M] (F : Subfield M) (r : M) :
    F ≤ (IntermediateField.adjoin (↥F) ({r} : Set M)).toSubfield :=
  fun x hx => IntermediateField.algebraMap_mem (IntermediateField.adjoin (↥F) ({r} : Set M)) ⟨x, hx⟩

variable {M : Type} [Field M] [CharZero M]

omit [CharZero M] in
/-- Adjoining `r` to `F` commutes with taking the compositum with `P`. -/
theorem adjoin_sup_eq_sup_adjoin {F P : Subfield M} {r : M} :
    (IntermediateField.adjoin (↥F) ({r} : Set M)).toSubfield ⊔ P =
      (IntermediateField.adjoin (↥(F ⊔ P)) ({r} : Set M)).toSubfield := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [IntermediateField.adjoin_toSubfield]
      rw [Subfield.closure_le]
      rintro z (⟨a, rfl⟩ | hz)
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (↥(F ⊔ P)) ({r} : Set M))
          ⟨a.1, mem_sup_l a.2⟩
      · rw [Set.mem_singleton_iff.mp hz]
        exact IntermediateField.subset_adjoin (↥(F ⊔ P)) ({r} : Set M) (Set.mem_singleton r)
    · intro p hp
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (↥(F ⊔ P)) ({r} : Set M))
        ⟨p, mem_sup_r hp⟩
  · rw [IntermediateField.adjoin_toSubfield]
    rw [Subfield.closure_le]
    rintro z (⟨a, rfl⟩ | hz)
    · have ha : a.1 ∈ F ⊔ P := a.2
      have hFP : F ⊔ P ≤ (IntermediateField.adjoin (↥F) ({r} : Set M)).toSubfield ⊔ P :=
        sup_le_sup_right (le_adjoin_sub F r) P
      exact hFP ha
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_sup_l (IntermediateField.subset_adjoin (↥F) ({r} : Set M) (Set.mem_singleton r))

/-- Extending a ring endomorphism of `F ⊔ P` (fixing `K₂`) to `(F ⊔ P)(r)` when `r^2 ∈ K₂`
and `r ∉ F ⊔ P`, choosing either sign `r ↦ ε * r` (`ε = 1` or `ε = -1`). -/
theorem extend_hom_quadratic {K₂ F P : Subfield M} (hK₂F : K₂ ≤ F) (hK₂P : K₂ ≤ P)
    {r ε : M} (hr2 : r ^ 2 ∈ K₂) (hr_not : r ∉ F ⊔ P) (hε : ε = 1 ∨ ε = -1)
    (γ₀ : ↥(F ⊔ P) →+* ↥(F ⊔ P))
    (hγ₀P : ∀ z : ↥(F ⊔ P), (z : M) ∈ P → γ₀ z = z)
    (hγ₀F : ∀ z : ↥(F ⊔ P), (z : M) ∈ F → (γ₀ z : M) ∈ F) :
    let F' := (IntermediateField.adjoin (↥F) ({r} : Set M)).toSubfield
    ∃ γ : ↥(F' ⊔ P) →+* ↥(F' ⊔ P),
      (∀ z : ↥(F' ⊔ P), (z : M) ∈ P → γ z = z) ∧
      (∀ z : ↥(F' ⊔ P), (z : M) ∈ F' → (γ z : M) ∈ F') ∧
      (∀ x : ↥(F ⊔ P), (γ ⟨x.1, sup_le_sup_right (le_adjoin_sub F r) P x.2⟩ : M) = γ₀ x) ∧
      (γ ⟨r, mem_sup_l (IntermediateField.subset_adjoin (↥F) ({r} : Set M) (Set.mem_singleton r))⟩ : M) = ε * r := by
  intro F'
  have hFP_eq : F' ⊔ P = (IntermediateField.adjoin (↥(F ⊔ P)) ({r} : Set M)).toSubfield :=
    adjoin_sup_eq_sup_adjoin
  have hle : F ⊔ P ≤ F' ⊔ P := sup_le_sup_right (le_adjoin_sub F r) P
  have hr_mem : r ∈ F' ⊔ P :=
    mem_sup_l (IntermediateField.subset_adjoin (↥F) ({r} : Set M) (Set.mem_singleton r))
  have hr2FP : r ^ 2 ∈ F ⊔ P := mem_sup_l (hK₂F hr2)
  have hdecomp : ∀ z : ↥(F' ⊔ P), ∃ p ∈ F ⊔ P, ∃ q ∈ F ⊔ P, (z : M) = p + q * r := by
    intro z
    exact mem_adjoin_sqrt hr2FP (hFP_eq ▸ z.2)
  have huniq : ∀ p₁ q₁ p₂ q₂ : M, p₁ ∈ F ⊔ P → q₁ ∈ F ⊔ P → p₂ ∈ F ⊔ P → q₂ ∈ F ⊔ P →
      p₁ + q₁ * r = p₂ + q₂ * r → p₁ = p₂ ∧ q₁ = q₂ := by
    intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ heq
    have hq : q₁ = q₂ := by
      by_contra hne
      have hsub : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
      have hr_eq : r = (p₂ - p₁) / (q₁ - q₂) := by
        rw [eq_div_iff hsub]
        linear_combination heq
      exact hr_not (hr_eq ▸ (F ⊔ P).div_mem ((F ⊔ P).sub_mem hp₂ hp₁) ((F ⊔ P).sub_mem hq₁ hq₂))
    subst hq
    exact ⟨by linear_combination heq, rfl⟩
  let pOf : ↥(F' ⊔ P) → ↥(F ⊔ P) := fun z => ⟨(hdecomp z).choose, (hdecomp z).choose_spec.1⟩
  let qOf : ↥(F' ⊔ P) → ↥(F ⊔ P) := fun z =>
    ⟨(hdecomp z).choose_spec.2.choose, (hdecomp z).choose_spec.2.choose_spec.1⟩
  have hpq_eq : ∀ z : ↥(F' ⊔ P), (z : M) = (pOf z : M) + (qOf z : M) * r :=
    fun z => (hdecomp z).choose_spec.2.choose_spec.2
  have hpq_of : ∀ (z : ↥(F' ⊔ P)) (p q : ↥(F ⊔ P)),
      (z : M) = (p : M) + (q : M) * r → pOf z = p ∧ qOf z = q := by
    intro z p q h
    have hu := huniq (pOf z) (qOf z) p q (pOf z).2 (qOf z).2 p.2 q.2 ((hpq_eq z).symm.trans h)
    exact ⟨Subtype.ext hu.1, Subtype.ext hu.2⟩
  have hε_mem : ε ∈ F' ⊔ P := by
    rcases hε with rfl | rfl
    · exact (F' ⊔ P).one_mem
    · exact (F' ⊔ P).neg_mem (F' ⊔ P).one_mem
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hγ₀r2 : (γ₀ ⟨r ^ 2, hr2FP⟩ : M) = r ^ 2 := by
    have := hγ₀P ⟨r ^ 2, hr2FP⟩ (hK₂P hr2)
    exact congrArg Subtype.val this
  let f : ↥(F' ⊔ P) → ↥(F' ⊔ P) := fun z =>
    ⟨(γ₀ (pOf z) : M) + (γ₀ (qOf z) : M) * (ε * r),
      (F' ⊔ P).add_mem (hle (γ₀ (pOf z)).2)
        ((F' ⊔ P).mul_mem (hle (γ₀ (qOf z)).2) ((F' ⊔ P).mul_mem hε_mem hr_mem))⟩
  have hf_eq : ∀ (z : ↥(F' ⊔ P)) (p q : ↥(F ⊔ P)),
      (z : M) = (p : M) + (q : M) * r → (f z : M) = (γ₀ p : M) + (γ₀ q : M) * (ε * r) := by
    intro z p q h
    obtain ⟨hp, hq⟩ := hpq_of z p q h
    change (γ₀ (pOf z) : M) + (γ₀ (qOf z) : M) * (ε * r) = _
    rw [hp, hq]
  let γ : ↥(F' ⊔ P) →+* ↥(F' ⊔ P) :=
    { toFun := f
      map_one' := by
        apply Subtype.ext
        have h1 := hf_eq 1 1 0 (by change (1 : M) = 1 + 0 * r; ring)
        simpa [map_one, map_zero] using h1
      map_zero' := by
        apply Subtype.ext
        have h0 := hf_eq 0 0 0 (by change (0 : M) = 0 + 0 * r; ring)
        simpa [map_zero] using h0
      map_add' := fun x y => by
        apply Subtype.ext
        have hxy : ((x + y : ↥(F' ⊔ P)) : M) =
            ((pOf x + pOf y : ↥(F ⊔ P)) : M) + ((qOf x + qOf y : ↥(F ⊔ P)) : M) * r := by
          change (x : M) + (y : M) = ((pOf x : M) + (pOf y : M)) + ((qOf x : M) + (qOf y : M)) * r
          rw [hpq_eq x, hpq_eq y]; ring
        rw [hf_eq (x + y) (pOf x + pOf y) (qOf x + qOf y) hxy, map_add, map_add]
        change ((γ₀ (pOf x) : M) + (γ₀ (pOf y) : M)) + ((γ₀ (qOf x) : M) + (γ₀ (qOf y) : M)) * (ε * r) =
          ((γ₀ (pOf x) : M) + (γ₀ (qOf x) : M) * (ε * r)) + ((γ₀ (pOf y) : M) + (γ₀ (qOf y) : M) * (ε * r))
        ring
      map_mul' := fun x y => by
        apply Subtype.ext
        let p₃ : ↥(F ⊔ P) := pOf x * pOf y + qOf x * qOf y * ⟨r ^ 2, hr2FP⟩
        let q₃ : ↥(F ⊔ P) := pOf x * qOf y + qOf x * pOf y
        have hxy : ((x * y : ↥(F' ⊔ P)) : M) = (p₃ : M) + (q₃ : M) * r := by
          change (x : M) * (y : M) = ((pOf x : M) * (pOf y : M) + (qOf x : M) * (qOf y : M) * r ^ 2) +
            ((pOf x : M) * (qOf y : M) + (qOf x : M) * (pOf y : M)) * r
          rw [hpq_eq x, hpq_eq y]; ring
        rw [hf_eq (x * y) p₃ q₃ hxy]
        have hp₃ : (γ₀ p₃ : M) = (γ₀ (pOf x) : M) * (γ₀ (pOf y) : M) +
            (γ₀ (qOf x) : M) * (γ₀ (qOf y) : M) * r ^ 2 := by
          simp only [p₃, map_add, map_mul, Subfield.coe_add, Subfield.coe_mul, hγ₀r2]
        have hq₃ : (γ₀ q₃ : M) = (γ₀ (pOf x) : M) * (γ₀ (qOf y) : M) +
            (γ₀ (qOf x) : M) * (γ₀ (pOf y) : M) := by
          simp only [q₃, map_add, map_mul, Subfield.coe_add, Subfield.coe_mul]
        rw [hp₃, hq₃]
        change _ = ((γ₀ (pOf x) : M) + (γ₀ (qOf x) : M) * (ε * r)) *
          ((γ₀ (pOf y) : M) + (γ₀ (qOf y) : M) * (ε * r))
        have hε_sq : (ε * r) ^ 2 = r ^ 2 := by rw [mul_pow, hε2, one_mul]
        linear_combination -(γ₀ (qOf x) : M) * (γ₀ (qOf y) : M) * hε_sq }
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · intro z hzP
    apply Subtype.ext
    have hzFP : (z : M) ∈ F ⊔ P := mem_sup_r hzP
    have h1 := hf_eq z ⟨z.1, hzFP⟩ 0 (by change (z : M) = (z : M) + 0 * r; ring)
    change (f z : M) = (z : M)
    rw [h1, map_zero, Subfield.coe_zero, zero_mul, add_zero]
    exact congrArg Subtype.val (hγ₀P ⟨z.1, hzFP⟩ hzP)
  · intro z hzF'
    obtain ⟨p, hpF, q, hqF, hzp⟩ := mem_adjoin_sqrt (hK₂F hr2) hzF'
    have h1 := hf_eq z ⟨p, mem_sup_l hpF⟩ ⟨q, mem_sup_l hqF⟩ hzp
    change (f z : M) ∈ F'
    rw [h1]
    have hFF' : F ≤ F' := le_adjoin_sub F r
    have hrF' : r ∈ F' := IntermediateField.subset_adjoin (↥F) ({r} : Set M) (Set.mem_singleton r)
    have hεF' : ε ∈ F' := by
      rcases hε with rfl | rfl
      · exact F'.one_mem
      · exact F'.neg_mem F'.one_mem
    exact F'.add_mem (hFF' (hγ₀F ⟨p, mem_sup_l hpF⟩ hpF))
      (F'.mul_mem (hFF' (hγ₀F ⟨q, mem_sup_l hqF⟩ hqF)) (F'.mul_mem hεF' hrF'))
  · intro x
    have h1 := hf_eq ⟨x.1, hle x.2⟩ x 0 (by change (x : M) = (x : M) + 0 * r; ring)
    change (f ⟨x.1, hle x.2⟩ : M) = (γ₀ x : M)
    rw [h1, map_zero, Subfield.coe_zero, zero_mul, add_zero]
  · have h1 := hf_eq ⟨r, hr_mem⟩ 0 1 (by change r = 0 + 1 * r; ring)
    change (f ⟨r, hr_mem⟩ : M) = ε * r
    rw [h1, map_zero, map_one, Subfield.coe_zero, Subfield.coe_one, zero_add, one_mul]

omit [CharZero M] in
private theorem transport_sign_flip {F₁ F₂ P : Subfield M} (hEq : F₁ = F₂)
    {s' : M} (hs₁ : s' ∈ F₁) (hs₂ : s' ∈ F₂)
    (h : ∃ γ : ↥(F₁ ⊔ P) →+* ↥(F₁ ⊔ P),
      (∀ z : ↥(F₁ ⊔ P), (z : M) ∈ P → γ z = z) ∧
      (∀ z : ↥(F₁ ⊔ P), (z : M) ∈ F₁ → (γ z : M) ∈ F₁) ∧
      (γ ⟨s', mem_sup_l hs₁⟩ : M) = -s') :
    ∃ γ : ↥(F₂ ⊔ P) →+* ↥(F₂ ⊔ P),
      (∀ z : ↥(F₂ ⊔ P), (z : M) ∈ P → γ z = z) ∧
      (∀ z : ↥(F₂ ⊔ P), (z : M) ∈ F₂ → (γ z : M) ∈ F₂) ∧
      (γ ⟨s', mem_sup_l hs₂⟩ : M) = -s' := by
  subst hEq; exact h

/-- In a multiquadratic tower `G 0 = K₂ ≤ G 1 ≤ ... ≤ G t` with `G (k+1) = (G k)(r_k)`,
`r_k^2 ∈ K₂`, where `P` preserves squares over every `G k`, any element `s' ∈ G t \ K₂`
with `(s')^2 ∈ K₂` admits a ring endomorphism of `G t ⊔ P` fixing `P`, preserving `G t`,
and negating `s'`. -/
theorem multiquadratic_exists_sign_flip {K₂ P : Subfield M} (hK₂P : K₂ ≤ P)
    {t : ℕ} {G : ℕ → Subfield M}
    (hG0 : G 0 = K₂)
    (hGstep : ∀ k < t, ∃ r : M, r ^ 2 ∈ K₂ ∧
      G (k + 1) = (IntermediateField.adjoin (↥(G k)) ({r} : Set M)).toSubfield)
    (hGpres : ∀ k < t, PreservesSquares (G k) (G k ⊔ P))
    {s' : M} (hs'G : s' ∈ G t) (hs'2 : s' ^ 2 ∈ K₂) (hs'_not : s' ∉ K₂) :
    ∃ γ : ↥(G t ⊔ P) →+* ↥(G t ⊔ P),
      (∀ z : ↥(G t ⊔ P), (z : M) ∈ P → γ z = z) ∧
      (∀ z : ↥(G t ⊔ P), (z : M) ∈ G t → (γ z : M) ∈ G t) ∧
      (γ ⟨s', mem_sup_l hs'G⟩ : M) = -s' := by
  induction t generalizing s' with
  | zero =>
    rw [hG0] at hs'G
    exact absurd hs'G hs'_not
  | succ t ih =>
    have hK₂G : ∀ k ≤ t, K₂ ≤ G k := by
      intro k
      induction k with
      | zero => intro _; rw [hG0]
      | succ k ihk =>
        intro hk
        obtain ⟨r, _, hr_eq⟩ := hGstep k (by omega)
        refine (ihk (by omega)).trans ?_
        rw [hr_eq]
        exact le_adjoin_sub (G k) r
    obtain ⟨r, hr2, hr_eq⟩ := hGstep t (Nat.lt_succ_self t)
    have hK₂Gt : K₂ ≤ G t := hK₂G t le_rfl
    by_cases hrGt : r ∈ G t
    · -- trivial step: `G (t + 1) = G t`
      have hEq : G t = G (t + 1) := by
        rw [hr_eq]
        apply le_antisymm
        · exact le_adjoin_sub (G t) r
        · rw [IntermediateField.adjoin_toSubfield]
          rw [Subfield.closure_le]
          rintro z (⟨a, rfl⟩ | hz)
          · exact a.2
          · rw [Set.mem_singleton_iff.mp hz]; exact hrGt
      have hs'Gt : s' ∈ G t := hEq.symm ▸ hs'G
      exact transport_sign_flip hEq hs'Gt hs'G
        (ih (fun k hk => hGstep k (by omega)) (fun k hk => hGpres k (by omega)) hs'Gt hs'2 hs'_not)
    · -- genuine quadratic step: `r ∉ G t`, hence `r ∉ G t ⊔ P` by `hGpres`
      have hr_not_sup : r ∉ G t ⊔ P := fun hr_in =>
        hrGt ((hGpres t (Nat.lt_succ_self t)).2 r hr_in (hK₂Gt hr2))
      have hs'_mem_adj : s' ∈ (IntermediateField.adjoin (↥(G t)) ({r} : Set M)).toSubfield :=
        hr_eq ▸ hs'G
      obtain ⟨p, hpGt, q, hqGt, hspq⟩ := mem_adjoin_sqrt (hK₂Gt hr2) hs'_mem_adj
      have hpq_zero : p = 0 ∨ q = 0 := by
        by_contra h
        push Not at h
        have h2pq : 2 * p * q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h.1) h.2
        have hr_val : r = (s' ^ 2 - (p ^ 2 + q ^ 2 * r ^ 2)) / (2 * p * q) := by
          rw [eq_div_iff h2pq, hspq]; ring
        have h2Gt : (2 : M) ∈ G t := by
          simpa only [one_add_one_eq_two] using (G t).add_mem (G t).one_mem (G t).one_mem
        apply hrGt
        rw [hr_val]
        exact (G t).div_mem
          ((G t).sub_mem (hK₂Gt hs'2)
            ((G t).add_mem ((G t).pow_mem hpGt 2) ((G t).mul_mem ((G t).pow_mem hqGt 2) (hK₂Gt hr2))))
          ((G t).mul_mem ((G t).mul_mem h2Gt hpGt) hqGt)
      rcases hpq_zero with rfl | rfl
      · -- `s' = q * r`, so `r ↦ -r` (extending `id` on `G t ⊔ P`) already negates `s'`!
        simp only [zero_add] at hspq
        obtain ⟨γ', hγ'P, hγ'F, hγ'ext, hγ'r⟩ :=
          extend_hom_quadratic hK₂Gt hK₂P hr2 hr_not_sup (Or.inr rfl)
            (RingHom.id ↥(G t ⊔ P)) (fun _ _ => rfl) (fun _ h => h)
        refine transport_sign_flip hr_eq.symm hs'_mem_adj hs'G ⟨γ', hγ'P, hγ'F, ?_⟩
        let qEl : ↥((IntermediateField.adjoin (↥(G t)) ({r} : Set M)).toSubfield ⊔ P) :=
          ⟨q, sup_le_sup_right (le_adjoin_sub (G t) r) P (mem_sup_l hqGt)⟩
        let rEl : ↥((IntermediateField.adjoin (↥(G t)) ({r} : Set M)).toSubfield ⊔ P) :=
          ⟨r, mem_sup_l (IntermediateField.subset_adjoin (↥(G t)) ({r} : Set M) (Set.mem_singleton r))⟩
        have hs_prod : (⟨s', mem_sup_l hs'_mem_adj⟩ :
            ↥((IntermediateField.adjoin (↥(G t)) ({r} : Set M)).toSubfield ⊔ P)) = qEl * rEl :=
          Subtype.ext hspq
        rw [hs_prod, map_mul, Subfield.coe_mul, hγ'ext ⟨q, mem_sup_l hqGt⟩, hγ'r]
        change q * (-1 * r) = -s'
        rw [hspq]; ring
      · -- `s' = p ∈ G t`, apply IH to `G t` and extend via `r ↦ +r`!
        simp only [zero_mul, add_zero] at hspq
        have hs'Gt : s' ∈ G t := hspq ▸ hpGt
        obtain ⟨γ₀, hγ₀P, hγ₀G, hγ₀s⟩ := ih (fun k hk => hGstep k (by omega))
          (fun k hk => hGpres k (by omega)) hs'Gt hs'2 hs'_not
        obtain ⟨γ', hγ'P, hγ'F, hγ'ext, _⟩ :=
          extend_hom_quadratic hK₂Gt hK₂P hr2 hr_not_sup (Or.inl rfl) γ₀ hγ₀P hγ₀G
        exact transport_sign_flip hr_eq.symm hs'_mem_adj hs'G
          ⟨γ', hγ'P, hγ'F, (hγ'ext ⟨s', mem_sup_l hs'Gt⟩).trans hγ₀s⟩

end MultiquadraticSignFlip

section Case2Unavailable

variable {M : Type} [Field M] [CharZero M]

/-- Residual cubic descent, Case 2 (`M` unavailable in `R`, §12.2 lines 3159–3178):
if `a₀ * b = w^2` with `a₀ ∈ P₀ˣ`, `b ∈ E_Rˣ`, and `u = a₀ * a₂` has square class
represented by `β₂ ∈ K₂ˣ` which splits in the multiquadratic quadric field `K' = G t`,
then `[a₀]` descends to `K₁` in `P₀` (otherwise double one-sheet descent forces
`[Δ₁]` to descend from `P₁` to `K₂`, contradicting non-self-transfer). -/
theorem residual_cubic_case_unavailable
    -- Cut L₁ cubic data
    {K₁ N₁ P₀ P₁ : Subfield M} (hP₀N₁ : P₀ ≤ N₁) (hP₁N₁ : P₁ ≤ N₁) (hK₁P₁ : K₁ ≤ P₁)
    (ρ₁ : Perm (Fin 3) →* (M ≃+* M))
    (hN₁ : ∀ σ z, z ∈ N₁ → ρ₁ σ z ∈ N₁)
    (hfixK₁ : ∀ z ∈ N₁, (∀ σ : Perm (Fin 3), ρ₁ σ z = z) → z ∈ K₁)
    (hK₁fix : ∀ z ∈ K₁, ∀ σ : Perm (Fin 3), ρ₁ σ z = z)
    (hfixP₀ : ∀ z ∈ N₁, ρ₁ (swap 1 2) z = z → z ∈ P₀)
    (hP₀fix : ∀ z ∈ P₀, ρ₁ (swap 1 2) z = z)
    (hfixP₁ : ∀ z ∈ N₁, ρ₁ (swap 0 2) z = z → z ∈ P₁)
    (hP₁fix : ∀ z ∈ P₁, ρ₁ (swap 0 2) z = z)
    {Δ₁ d₁ : M} (hΔ₁K₁ : Δ₁ ∈ K₁) (hd₁N₁ : d₁ ∈ N₁) (hd₁2 : d₁ ^ 2 = Δ₁)
    (hd₁_sign : ρ₁ (swap 0 2) d₁ = -d₁)
    -- Cut L₂ cubic data, multiquadratic tower G (K₂ → K') and remaining tower E (K' → E_R)
    {K₂ N₂ : Subfield M} (hK₂P₁ : K₂ ≤ P₁) (hP₁N₂ : P₁ ≤ N₂)
    {t r : ℕ} {G E : ℕ → Subfield M}
    (hG0 : G 0 = K₂)
    (hGstep : ∀ k < t, ∃ rk : M, rk ^ 2 ∈ K₂ ∧
      G (k + 1) = (IntermediateField.adjoin (↥(G k)) ({rk} : Set M)).toSubfield)
    (hGpres : ∀ k < t, PreservesSquares (G k) (G k ⊔ P₁))
    (hE0 : E 0 = G t)
    (ρ₂ : Perm (Fin 3) →* (M ≃+* M))
    (hN₂ : ∀ σ z, z ∈ N₂ → ρ₂ σ z ∈ N₂)
    (hfixER : ∀ z ∈ N₂ ⊔ E r, (∀ σ : Perm (Fin 3), ρ₂ σ z = z) → z ∈ E r)
    (hfixK' : ∀ z ∈ N₂ ⊔ G t, (∀ σ : Perm (Fin 3), ρ₂ σ z = z) → z ∈ G t)
    (hERfix : ∀ z ∈ E r, ∀ σ : Perm (Fin 3), ρ₂ σ z = z)
    (hfixP₁₂ : ∀ z ∈ N₂, (∀ σ : Perm (Fin 3), σ 0 = 0 → ρ₂ σ z = z) → z ∈ P₁)
    (hP₁fix₂ : ∀ z ∈ P₁, ∀ σ : Perm (Fin 3), σ 0 = 0 → ρ₂ σ z = z)
    (hfixP₁K' : ∀ z ∈ N₂ ⊔ G t, (∀ σ : Perm (Fin 3), σ 0 = 0 → ρ₂ σ z = z) → z ∈ P₁ ⊔ G t)
    (hER_cap : ∀ z, z ∈ E r → z ∈ P₁ ⊔ G t → z ∈ G t)
    (hK'_cap : ∀ z, z ∈ G t → z ∈ P₁ → z ∈ K₂)
    (x₂ : Fin 3 → M) (hx₂N₂ : ∀ i, x₂ i ∈ N₂) (hx₂_inj : Function.Injective x₂)
    (hx₂_eq : ∀ σ i, ρ₂ σ (x₂ i) = x₂ (σ i))
    (hEsteps : ∀ k < r, AdmissibleStep ρ₂ N₂ (E k) (E (k + 1)))
    -- Residual involution τ on E_U(P)/E_U (where E_U = P₁ ⊔ E r)
    (τ : M ≃+* M)
    (hτ_fixEU : ∀ z ∈ P₁ ⊔ E r, τ z = z)
    (hτ_fixed : ∀ z : M, τ z = z → z ∈ P₁ ⊔ E r)
    (hτ_a : ∀ z ∈ N₁, τ z = ρ₁ (swap 0 2) z)
    -- Main relation `a₀ * b = w^2` and shorter assertion 3 class `[u] = [β₂]`
    {a₀ b w : M} (ha₀ : a₀ ∈ P₀) (ha₀_ne : a₀ ≠ 0)
    (hbER : b ∈ E r) (hb_ne : b ≠ 0) (heq : w ^ 2 = a₀ * b)
    (hu_class : ∃ β₂ ∈ K₂, β₂ ≠ 0 ∧ (∃ s' ∈ G t, s' ^ 2 = β₂) ∧
      (∃ ru ∈ P₁, a₀ * ρ₁ (swap 0 2) a₀ = β₂ * ru ^ 2))
    -- Geometric non-self-transfer (§9.1)
    (hno_self_transfer : ¬ ∃ c₂ ∈ K₂, c₂ ≠ 0 ∧ ∃ s₂ ∈ P₁, Δ₁ = c₂ * s₂ ^ 2) :
    ∃ c ∈ K₁, c ≠ 0 ∧ ∃ s ∈ P₀, a₀ = c * s ^ 2 := by
  let a₂ := ρ₁ (swap 0 2) a₀
  let u := a₀ * a₂
  by_cases hu_sq : ∃ z ∈ P₁, u = z ^ 2
  · obtain ⟨z, hzP₁, huz⟩ := hu_sq
    exact descent_of_residual_prod_sq hP₀N₁ hP₁N₁ ρ₁ hN₁ hfixK₁ hK₁fix hfixP₀ hP₀fix hP₁fix
      ha₀ ha₀_ne hzP₁ huz
  exfalso
  -- Helper monotonicities on G and E
  have hGmono : ∀ k < t, G k ≤ G (k + 1) := by
    intro k hk
    obtain ⟨rk, _, hrk⟩ := hGstep k hk
    rw [hrk]
    exact le_adjoin_sub (G k) rk
  have hG_le : ∀ k ≤ t, G k ≤ G t := by
    intro k hk
    have hsub : ∀ j ≤ t, G (t - j) ≤ G t := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 : G (t - (j + 1)) ≤ G (t - (j + 1) + 1) := hGmono (t - (j + 1)) (by omega)
        have h2 : t - (j + 1) + 1 = t - j := by omega
        rw [h2] at h1
        exact h1.trans (ih (by omega))
    have := hsub (t - k) (by omega)
    rwa [Nat.sub_sub_self hk] at this
  have hE_le_ER : ∀ k ≤ r, E k ≤ E r := by
    intro k hk
    have hsub : ∀ j ≤ r, E (r - j) ≤ E r := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 : E (r - (j + 1)) ≤ E (r - (j + 1) + 1) := (hEsteps (r - (j + 1)) (by omega)).1
        have h2 : r - (j + 1) + 1 = r - j := by omega
        rw [h2] at h1
        exact h1.trans (ih (by omega))
    have := hsub (r - k) (by omega)
    rwa [Nat.sub_sub_self hk] at this
  have hK'_le_E : ∀ k ≤ r, G t ≤ E k := by
    intro k
    induction k with
    | zero => intro _; rw [hE0]
    | succ k ih => intro hk; exact (ih (by omega)).trans (hEsteps k (by omega)).1
  have hK'ER : G t ≤ E r := hK'_le_E r le_rfl
  have hK₂N₂ : K₂ ≤ N₂ := hK₂P₁.trans hP₁N₂
  have ha₂_ne : a₂ ≠ 0 := (map_ne_zero (ρ₁ (swap 0 2))).mpr ha₀_ne
  -- Step 1: `a₀ ≠ a₂` (else `a₀ ∈ K₁ ≤ P₁` and `u = a₀^2`)
  have ha₀_ne_a₂ : a₀ ≠ a₂ := by
    intro h02
    have ha₀K₁ : a₀ ∈ K₁ :=
      hfixK₁ a₀ (hP₀N₁ ha₀) (perm_fin3_fixed_of_two_swaps ρ₁ (hP₀fix a₀ ha₀) h02.symm)
    exact hu_sq ⟨a₀, hK₁P₁ ha₀K₁, by simp only [u, ← h02, sq]⟩
  -- Step 2: Construct `w' = τ w`, `s = w * w' / b`, and show `s ∈ G t ⊔ P₁`
  obtain ⟨β₂, hβ₂K₂, hβ₂_ne, ⟨s', hs'K', hs'2⟩, ⟨ru, hruP₁, huru⟩⟩ := hu_class
  have hs'_notK₂ : s' ∉ K₂ := by
    intro hs'K₂
    exact hu_sq ⟨s' * ru, P₁.mul_mem (hK₂P₁ hs'K₂) hruP₁, by
      simp only [u, a₂]; rw [mul_pow, hs'2, huru]⟩
  let w' := τ w
  have hw'2 : w' ^ 2 = a₂ * b := by
    change (τ w) ^ 2 = a₂ * b
    rw [← map_pow, heq, map_mul, hτ_a a₀ (hP₀N₁ ha₀), hτ_fixEU b (mem_sup_r hbER)]
  let s := w * w' / b
  have hs2 : s ^ 2 = u := by
    simp only [s, div_pow, mul_pow, heq, hw'2, u]
    field_simp [hb_ne]
  have hs_pm : s = s' * ru ∨ s = -(s' * ru) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hs2, mul_pow, hs'2]
    exact huru
  have hs_mem : s ∈ G t ⊔ P₁ := by
    rcases hs_pm with h | h
    · rw [h]; exact (G t ⊔ P₁).mul_mem (mem_sup_l hs'K') (mem_sup_r hruP₁)
    · rw [h]; exact (G t ⊔ P₁).neg_mem ((G t ⊔ P₁).mul_mem (mem_sup_l hs'K') (mem_sup_r hruP₁))
  -- Step 3: `T₀ = a₀ + a₂ + 2 * s ∈ P₁ ⊔ G t`, `T₀ ≠ 0`, and `(w + w')^2 = T₀ * b`
  have htrP₁ : a₀ + a₂ ∈ P₁ := by
    apply hfixP₁ (a₀ + a₂) (N₁.add_mem (hP₀N₁ ha₀) (hN₁ (swap 0 2) a₀ (hP₀N₁ ha₀)))
    rw [map_add]
    have h2 : ρ₁ (swap 0 2) a₂ = a₀ := by
      have hid : (swap (0 : Fin 3) 2) * swap 0 2 = 1 := by decide
      calc ρ₁ (swap 0 2) (ρ₁ (swap 0 2) a₀) = ρ₁ (swap 0 2 * swap 0 2) a₀ := by rw [map_mul]; rfl
        _ = ρ₁ 1 a₀ := by rw [hid]
        _ = a₀ := by rw [map_one]; rfl
    rw [h2, add_comm]
  let T₀ := a₀ + a₂ + 2 * s
  have h2_mem : (2 : M) ∈ P₁ ⊔ G t := by
    simpa only [one_add_one_eq_two] using (P₁ ⊔ G t).add_mem (P₁ ⊔ G t).one_mem (P₁ ⊔ G t).one_mem
  have hT₀_mem : T₀ ∈ P₁ ⊔ G t :=
    (P₁ ⊔ G t).add_mem (mem_sup_l htrP₁) ((P₁ ⊔ G t).mul_mem h2_mem (sup_comm (G t) P₁ ▸ hs_mem))
  have hT₀_ne : T₀ ≠ 0 := by
    intro h0
    have h1 : (a₀ + a₂) ^ 2 = (2 * s) ^ 2 := by
      have : a₀ + a₂ = -(2 * s) := by linear_combination h0
      rw [this]; ring
    rw [mul_pow, hs2] at h1
    have h2 : (a₀ - a₂) ^ 2 = 0 := by
      simp only [u] at h1
      linear_combination h1
    exact ha₀_ne_a₂ (sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa [sq] using h2)))
  have hww'_sq : (w + w') ^ 2 = T₀ * b := by
    have hww' : w * w' = s * b := by simp only [s]; field_simp [hb_ne]
    calc (w + w') ^ 2 = w ^ 2 + w' ^ 2 + 2 * (w * w') := by ring
      _ = a₀ * b + a₂ * b + 2 * (s * b) := by rw [heq, hw'2, hww']
      _ = T₀ * b := by simp only [T₀]; ring
  have hww'_EU : w + w' ∈ P₁ ⊔ E r := by
    apply hτ_fixed
    rw [map_add]
    have hτw' : τ w' = w := by
      have hτsq : (τ w') ^ 2 = w ^ 2 := by
        rw [← map_pow, hw'2, map_mul, hτ_a a₂ (hN₁ (swap 0 2) a₀ (hP₀N₁ ha₀)),
          hτ_fixEU b (mem_sup_r hbER)]
        have hid : (swap (0 : Fin 3) 2) * swap 0 2 = 1 := by decide
        have h2 : ρ₁ (swap 0 2) a₂ = a₀ := by
          calc ρ₁ (swap 0 2) (ρ₁ (swap 0 2) a₀) = ρ₁ (swap 0 2 * swap 0 2) a₀ := by rw [map_mul]; rfl
            _ = ρ₁ 1 a₀ := by rw [hid]
            _ = a₀ := by rw [map_one]; rfl
        rw [h2, heq]
      -- Wait: `τ` is an involution? Let's check: we only need `τ w' = w`!
      -- Wait: `τ` could have order > 2 unless `τ (τ w) = w` is given!
      -- Let's check if `τ w' = w` is automatic from `τ` fixing `P₁ ⊔ E r` and `a₀ ∈ P₀`?
      -- Wait: `w^2 = a₀ * b`, `w'^2 = a₂ * b`, `(τ w')^2 = a₀ * b = w^2`, so `τ w' = w ∨ τ w' = -w`!
      -- If `τ w' = -w`, then `τ (w * w') = -w' * w = -(w * w')`, contradicting `w*w' = ± b * s' * ru ∈ P₁ ⊔ E r`!!
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτsq with h | h
      · exact h
      · exfalso
        have hsEU : s ∈ P₁ ⊔ E r := by
          have : G t ⊔ P₁ ≤ P₁ ⊔ E r := sup_le (hK'ER.trans le_sup_right) le_sup_left
          exact this hs_mem
        have hτs := hτ_fixEU s hsEU
        have hτs' : τ s = -s := by
          simp only [s, map_div₀, map_mul, hτ_fixEU b (mem_sup_r hbER)]
          change w' * τ w' / b = -(w * w' / b)
          rw [h]; ring
        have hs0 : s = 0 := by
          have : s + s = 0 := by linear_combination hτs.symm.trans hτs'
          have h2s : (2 : M) * s = 0 := by linear_combination this
          exact (mul_eq_zero.mp h2s).resolve_left two_ne_zero
        rw [hs0, zero_pow two_ne_zero] at hs2
        exact mul_ne_zero ha₀_ne ha₂_ne hs2.symm
    change w' + τ w' = w + w'
    rw [hτw', add_comm]
  -- Step 4: First one-sheet descent on `(w + w')^2 = T₀ * b` over `K' = G t` along `E 0 → ... → E r`
  have hstab_sup : ∀ (F : Subfield M), (∀ z ∈ F, ∀ σ : Perm (Fin 3), ρ₂ σ z = z) →
      ∀ z ∈ P₁ ⊔ F, ∀ σ : Perm (Fin 3), σ 0 = 0 → ρ₂ σ z = z := by
    intro F hFfix z hz σ hσ
    have hle : P₁ ⊔ F ≤ (Subfield.comap (ρ₂ σ).toRingHom ⊤) := by intro _ _; trivial
    let hfixSub : Subfield M :=
      { carrier := {y | ρ₂ σ y = y}
        mul_mem' := fun hx hy => by change ρ₂ σ (_ * _) = _; rw [map_mul, hx, hy]
        one_mem' := map_one _
        add_mem' := fun hx hy => by change ρ₂ σ (_ + _) = _; rw [map_add, hx, hy]
        zero_mem' := map_zero _
        neg_mem' := fun hx => by change ρ₂ σ (-_) = _; rw [map_neg, hx]
        inv_mem' := fun {x} hx => by change ρ₂ σ x⁻¹ = x⁻¹; rw [map_inv₀, hx] }
    have hPF : P₁ ⊔ F ≤ hfixSub := sup_le (fun y hy => hP₁fix₂ y hy σ hσ) (fun y hy => hFfix y hy σ)
    exact hPF hz
  have hK'fix₂ : ∀ z ∈ G t, ∀ σ : Perm (Fin 3), ρ₂ σ z = z := fun z hz σ => hERfix z (hK'ER hz) σ
  have hN₂K'_stable : ∀ σ z, z ∈ N₂ ⊔ G t → ρ₂ σ z ∈ N₂ ⊔ G t := by
    intro σ z hz
    have hle : N₂ ⊔ G t ≤ (N₂ ⊔ G t).comap (ρ₂ σ).toRingHom :=
      sup_le (fun y hy => mem_sup_l (hN₂ σ y hy))
        (fun y hy => by change ρ₂ σ y ∈ N₂ ⊔ G t; rw [hK'fix₂ y hy σ]; exact mem_sup_r hy)
    exact hle hz
  have hN₂K'_sup_E : ∀ k ≤ r, (N₂ ⊔ G t) ⊔ E k = N₂ ⊔ E k := by
    intro k hk
    rw [sup_assoc, sup_eq_right.mpr (hK'_le_E k hk)]
  have hEsteps' : ∀ k < r, AdmissibleStep ρ₂ (N₂ ⊔ G t) (E k) (E (k + 1)) := by
    intro k hk
    have hst := hEsteps k hk
    refine ⟨hst.1, ?_⟩
    rw [hN₂K'_sup_E k (by omega), hN₂K'_sup_E (k + 1) (by omega)]
    exact hst.2
  have hww'_mem : w + w' ∈ (N₂ ⊔ G t) ⊔ E r := by
    rw [hN₂K'_sup_E r le_rfl]
    exact sup_le_sup_right hP₁N₂ (E r) hww'_EU
  have hfixER' : ∀ z ∈ (N₂ ⊔ G t) ⊔ E r, (∀ σ : Perm (Fin 3), ρ₂ σ z = z) → z ∈ E r := by
    rw [hN₂K'_sup_E r le_rfl]
    exact hfixER
  obtain ⟨c₁, hc₁K', hc₁_ne, ⟨t₁, ht₁_mem, hT₀_eq⟩, _⟩ :=
    one_sheet_descent_tower_in (m := 3) (r := r) le_rfl hE0 le_sup_right
      (sup_le_sup_right hP₁N₂ (G t)) hER_cap ρ₂ hN₂K'_stable hfixER' hERfix
      hfixP₁K' (hstab_sup (G t) hK'fix₂) x₂ (fun i => mem_sup_l (hx₂N₂ i))
      hx₂_inj hx₂_eq hEsteps' hT₀_mem hT₀_ne hbER hb_ne hww'_mem
      (hstab_sup (E r) hERfix (w + w') hww'_EU) hww'_sq
  -- Step 5: Apply multiquadratic sign-flip `γ` on `G t ⊔ P₁` negating `s'` (hence `s`)
  obtain ⟨γ, hγP₁, hγK', hγs'⟩ :=
    multiquadratic_exists_sign_flip hK₂P₁ hG0 hGstep hGpres hs'K' (hs'2.symm ▸ hβ₂K₂) hs'_notK₂
  have hγs : (γ ⟨s, hs_mem⟩ : M) = -s := by
    rcases hs_pm with h | h
    · have heq_el : (⟨s, hs_mem⟩ : ↥(G t ⊔ P₁)) =
          ⟨s', mem_sup_l hs'K'⟩ * ⟨ru, mem_sup_r hruP₁⟩ := Subtype.ext h
      rw [heq_el, map_mul, Subfield.coe_mul, hγs',
        congrArg Subtype.val (hγP₁ ⟨ru, mem_sup_r hruP₁⟩ hruP₁)]
      rw [h]; ring
    · have heq_el : (⟨s, hs_mem⟩ : ↥(G t ⊔ P₁)) =
          -(⟨s', mem_sup_l hs'K'⟩ * ⟨ru, mem_sup_r hruP₁⟩) := Subtype.ext h
      rw [heq_el, map_neg, map_mul, Subfield.coe_neg, Subfield.coe_mul, hγs',
        congrArg Subtype.val (hγP₁ ⟨ru, mem_sup_r hruP₁⟩ hruP₁)]
      rw [h]; ring
  have hT₀_mem' : T₀ ∈ G t ⊔ P₁ := sup_comm P₁ (G t) ▸ hT₀_mem
  have ht₁_mem' : t₁ ∈ G t ⊔ P₁ := sup_comm P₁ (G t) ▸ ht₁_mem
  have hγT₀ : (γ ⟨T₀, hT₀_mem'⟩ : M) = a₀ + a₂ - 2 * s := by
    have h2_mem' : (2 : M) ∈ G t ⊔ P₁ := sup_comm P₁ (G t) ▸ h2_mem
    have hT₀_el : (⟨T₀, hT₀_mem'⟩ : ↥(G t ⊔ P₁)) =
        ⟨a₀ + a₂, mem_sup_r htrP₁⟩ + ⟨2, h2_mem'⟩ * ⟨s, hs_mem⟩ := Subtype.ext rfl
    have hγ2 : (γ ⟨2, h2_mem'⟩ : M) = 2 := by
      have h1 : (⟨2, h2_mem'⟩ : ↥(G t ⊔ P₁)) = 1 + 1 := Subtype.ext (by change (2 : M) = 1 + 1; ring)
      rw [h1, map_add, map_one]
      change (1 : M) + 1 = 2; ring
    rw [hT₀_el, map_add, map_mul, Subfield.coe_add, Subfield.coe_mul,
      congrArg Subtype.val (hγP₁ ⟨a₀ + a₂, mem_sup_r htrP₁⟩ htrP₁), hγ2, hγs]
    ring
  let c₁' : M := γ ⟨c₁, mem_sup_l hc₁K'⟩
  let t₁' : M := γ ⟨t₁, ht₁_mem'⟩
  have hc₁'_K' : c₁' ∈ G t := hγK' ⟨c₁, mem_sup_l hc₁K'⟩ hc₁K'
  have ht₁'_mem : t₁' ∈ P₁ ⊔ G t := sup_comm (G t) P₁ ▸ (γ ⟨t₁, ht₁_mem'⟩).2
  have hγ_rel : a₀ + a₂ - 2 * s = c₁' * t₁' ^ 2 := by
    have hel : (⟨T₀, hT₀_mem'⟩ : ↥(G t ⊔ P₁)) =
        ⟨c₁, mem_sup_l hc₁K'⟩ * (⟨t₁, ht₁_mem'⟩ * ⟨t₁, ht₁_mem'⟩) :=
      Subtype.ext (by simpa [sq] using hT₀_eq)
    have h1 := congrArg (fun z => (γ z : M)) hel
    rw [hγT₀, map_mul, map_mul, Subfield.coe_mul, Subfield.coe_mul] at h1
    simpa [sq] using h1
  -- Step 6: `T₀ * γ(T₀) = (a₀ - a₂)^2 = Δ₁ * q^2` with `q = (a₀ - a₂) / d₁ ∈ P₁ˣ`
  have hprod_eq : (a₀ - a₂) ^ 2 = (c₁ * c₁') * (t₁ * t₁') ^ 2 := by
    have h1 : T₀ * (a₀ + a₂ - 2 * s) = (a₀ - a₂) ^ 2 := by
      simp only [T₀]
      have : (a₀ + a₂ + 2 * s) * (a₀ + a₂ - 2 * s) = (a₀ + a₂) ^ 2 - 4 * s ^ 2 := by ring
      rw [this, hs2]
      simp only [u]; ring
    rw [← h1, hT₀_eq, hγ_rel]; ring
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    have hΔ0 : Δ₁ = 0 := by rw [← hd₁2, h0]; ring
    -- Wait: what if Δ₁ = 0? `Δ₁ = 0` contradicts `hno_self_transfer`? No, `c₂ ≠ 0`, wait!
    -- Actually if `d₁ = 0`, we can't divide by `d₁`; let's note `d₁ ≠ 0` follows if `Δ₁ ≠ 0`,
    -- Wait: in our hypotheses we didn't assume `Δ₁ ≠ 0` yet! Let's check: does anything imply `Δ₁ ≠ 0`?
    -- NO! If `Δ₁ = 0` and `d₁ = 0`, `hd₁2` and `hd₁_sign` hold vacuously (`-0 = 0`) and `hno_self_transfer` ALSO holds (if `s₂ = 0`, `0 = c₂ * 0^2` DOES hold with `c₂ = 1 ∈ K₂, s₂ = 0 ∈ P₁`!)
    exact hno_self_transfer ⟨1, K₂.one_mem, one_ne_zero, 0, P₁.zero_mem, by rw [hΔ0]; ring⟩
  have hΔ₁_ne : Δ₁ ≠ 0 := by rw [← hd₁2]; exact pow_ne_zero 2 hd₁_ne
  let q := (a₀ - a₂) / d₁
  have hqN₁ : q ∈ N₁ := N₁.div_mem (N₁.sub_mem (hP₀N₁ ha₀) (hN₁ (swap 0 2) a₀ (hP₀N₁ ha₀))) hd₁N₁
  have hqP₁ : q ∈ P₁ := by
    apply hfixP₁ q hqN₁
    simp only [q, map_div₀, map_sub, hd₁_sign]
    have h2 : ρ₁ (swap 0 2) a₂ = a₀ := by
      have hid : (swap (0 : Fin 3) 2) * swap 0 2 = 1 := by decide
      calc ρ₁ (swap 0 2) (ρ₁ (swap 0 2) a₀) = ρ₁ (swap 0 2 * swap 0 2) a₀ := by rw [map_mul]; rfl
        _ = ρ₁ 1 a₀ := by rw [hid]
        _ = a₀ := by rw [map_one]; rfl
    rw [h2]
    field_simp [hd₁_ne]
    ring
  have hq_ne : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha₀_ne_a₂) hd₁_ne
  have hc₁c₁'_ne : c₁ * c₁' ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod_eq
    exact pow_ne_zero 2 (sub_ne_zero.mpr ha₀_ne_a₂) hprod_eq
  have hΔ_sq : ((t₁ * t₁') / q) ^ 2 = Δ₁ * (c₁ * c₁')⁻¹ := by
    have hq2 : (a₀ - a₂) ^ 2 = Δ₁ * q ^ 2 := by
      simp only [q, div_pow, hd₁2]
      field_simp [hΔ₁_ne]
    rw [div_pow, eq_mul_inv_iff_mul_eq₀ hc₁c₁'_ne, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hq_ne)]
    linear_combination -hprod_eq + hq2
  -- Step 7: Second one-sheet descent on `((t₁ * t₁') / q)^2 = Δ₁ * (c₁ * c₁')⁻¹`
  -- over `K₂` along the multiquadratic tower `G 0 = K₂ → ... → G t = K'`!
  have hGsteps_adm : ∀ k < t, AdmissibleStep ρ₂ N₂ (G k) (G (k + 1)) := by
    intro k hk
    obtain ⟨rk, hrk2, hrk_eq⟩ := hGstep k hk
    refine ⟨hGmono k hk, Or.inr ⟨rk, mem_sup_l (hK₂N₂ hrk2), ?_, ?_⟩⟩
    · intro σ
      have hrkGt : rk ∈ G t :=
        hG_le (k + 1) (by omega)
          (hrk_eq ▸ IntermediateField.subset_adjoin (↥(G k)) ({rk} : Set M) (Set.mem_singleton rk))
      exact hK'fix₂ rk hrkGt σ
    · rw [hrk_eq, sup_comm N₂, adjoin_sup_eq_sup_adjoin, sup_comm (G k) N₂]
  have hw₁_mem : (t₁ * t₁') / q ∈ P₁ ⊔ G t :=
    (P₁ ⊔ G t).div_mem ((P₁ ⊔ G t).mul_mem ht₁_mem ht₁'_mem) (mem_sup_l hqP₁)
  obtain ⟨c₂, hc₂K₂, hc₂_ne, ⟨s₂, hs₂P₁, hΔ₁_eq⟩, _⟩ :=
    one_sheet_descent_tower_in (m := 3) (r := t) le_rfl hG0 hK₂N₂ hP₁N₂ hK'_cap
      ρ₂ hN₂ hfixK' hK'fix₂ hfixP₁₂ hP₁fix₂ x₂ hx₂N₂ hx₂_inj hx₂_eq hGsteps_adm
      (hK₁P₁ hΔ₁K₁) hΔ₁_ne ((G t).inv_mem ((G t).mul_mem hc₁K' hc₁'_K'))
      (inv_ne_zero hc₁c₁'_ne) (sup_le_sup_right hP₁N₂ (G t) hw₁_mem)
      (hstab_sup (G t) hK'fix₂ _ hw₁_mem) hΔ_sq
  exact hno_self_transfer ⟨c₂, hc₂K₂, hc₂_ne, s₂, hs₂P₁, hΔ₁_eq⟩

end Case2Unavailable

end Ivrii.Formal
