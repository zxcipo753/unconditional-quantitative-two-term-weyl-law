module
public import TwoTermWeylLawLean.R9Ivrii.SymSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! ## `SymSplitPair` two-sheet and residual-cubic descent combinators (§5.3, §12.2–12.4)

Packages the two-sheet descent (`e ≥ 4`) and both branches of the residual cubic
calculation (`e = 3`, available and unavailable) directly on `SymSplitPair` and
`SymSplit` with zero global automorphisms of the ambient field `M`:
- `SymSplitPair.symm`: swapping the two marked sheets `P₀ ↔ P₁`;
- `SymSplitPair.sup_eq_of_three`: for `e = 3`, `P₀ ⊔ P₁ = N`;
- `SymSplitPair.two_sheet_descent` (`e ≥ 4`): either both classes descend to a common
  class in `Kˣ`, or `e = 4` and `[b₁] = [Δ] + [τ(a₀)]` in `P₁` (and `[a₀] = [Δ] + [τ(b₁)]` in `P₀`);
- `SymSplitPair.residual_cubic_available` (`e = 3`, Case 1 of §12.2);
- `SymSplitPair.residual_cubic_unavailable` (`e = 3`, Case 2 of §12.2). -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000

open Equiv

namespace Ivrii.Formal

section SymSplitPairDescent

variable {M : Type} [Field M] [CharZero M]

private theorem subfieldCharZero' (S : Subfield M) : CharZero ↥S :=
  ⟨fun _ _ h => by exact_mod_cast congrArg Subtype.val h⟩

private theorem ifCharZero' {E : Subfield M} [Algebra (↥E) M] (S : IntermediateField (↥E) M) :
    CharZero ↥S :=
  ⟨fun _ _ h => by exact_mod_cast congrArg Subtype.val h⟩

omit [CharZero M] in
/-- Swapping the two marked sheets `P₀` and `P₁` of a `SymSplitPair`. -/
theorem SymSplitPair.symm {E P₀ P₁ N : Subfield M} {e : ℕ} {Δ : M}
    (sp : SymSplitPair E P₀ P₁ N e Δ) :
    SymSplitPair E P₁ P₀ N e Δ := by
  have he := sp.he
  refine ⟨he, sp.hEP₁, sp.hEP₀, sp.hP₁N, sp.hP₀N, sp.hΔE, sp.hΔ0, ?_⟩
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let NE : IntermediateField (↥E) M := subfieldToIF (sp.hEP₀.trans sp.hP₀N)
  obtain ⟨hfin, hgal, eqG, x, d, hx_inj, hx_eq, hd0, hd2, hd_act, hP₀, hP₁⟩ := sp.exists_galois
  let z0 : Fin e := ⟨0, by omega⟩
  let z1 : Fin e := ⟨1, by omega⟩
  let sw : Perm (Fin e) := swap z0 z1
  let conjSw : Perm (Fin e) ≃* Perm (Fin e) :=
    { toFun := fun π => sw * π * sw
      invFun := fun π => sw * π * sw
      left_inv := fun π => by
        simp only [sw, mul_assoc, swap_mul_self, mul_one]
        rw [← mul_assoc, swap_mul_self, one_mul]
      right_inv := fun π => by
        simp only [sw, mul_assoc, swap_mul_self, mul_one]
        rw [← mul_assoc, swap_mul_self, one_mul]
      map_mul' := fun π₁ π₂ => by
        simp only [sw, mul_assoc]
        rw [← mul_assoc (swap z0 z1) (swap z0 z1), swap_mul_self, one_mul] }
  let eqG' : (NE ≃ₐ[↥E] NE) ≃* Perm (Fin e) := eqG.trans conjSw
  refine ⟨hfin, hgal, eqG', fun i => x (sw i), d, hx_inj.comp sw.injective, ?_, hd0, hd2, ?_, ?_, ?_⟩
  · intro σ i
    rw [hx_eq σ (sw i)]
    congr 1
    change eqG σ (sw i) = sw ((sw * eqG σ * sw) i)
    simp only [Perm.coe_mul, Function.comp_apply, sw, swap_apply_self]
  · intro σ
    rw [hd_act σ]
    congr 3
    change Perm.sign (eqG σ) = Perm.sign (sw * eqG σ * sw)
    rw [map_mul, map_mul, mul_comm (Perm.sign sw), mul_assoc, ← map_mul,
      show sw * sw = 1 from swap_mul_self z0 z1, map_one, mul_one]
  · intro z
    rw [hP₁ z]
    constructor
    · intro h σ hσ0
      apply h σ
      have h1 : sw (eqG σ (sw z0)) = z0 := hσ0
      have h2 := congrArg sw h1
      simp only [sw, swap_apply_self, swap_apply_left] at h2
      exact h2
    · intro h σ hσ1
      apply h σ
      have hσ1' : eqG σ z1 = z1 := hσ1
      change sw (eqG σ (sw z0)) = z0
      dsimp only [sw]
      rw [swap_apply_left, hσ1', swap_apply_right]
  · intro z
    rw [hP₀ z]
    constructor
    · intro h σ hσ1
      apply h σ
      have h1 : sw (eqG σ (sw z1)) = z1 := hσ1
      have h2 := congrArg sw h1
      simp only [sw, swap_apply_self, swap_apply_right] at h2
      exact h2
    · intro h σ hσ0
      apply h σ
      have hσ0' : eqG σ z0 = z0 := hσ0
      change sw (eqG σ (sw z1)) = z1
      dsimp only [sw]
      rw [swap_apply_right, hσ0', swap_apply_left]

/-- For `e = 3`, the compositum of two distinct marked sheets `P₀ ⊔ P₁` equals the full
`S_3`-splitting field `N`. -/
theorem SymSplitPair.sup_eq_of_three {E P₀ P₁ N : Subfield M} {Δ : M}
    (sp : SymSplitPair E P₀ P₁ N 3 Δ) : P₀ ⊔ P₁ = N := by
  have hres := sp.residual
  exact hres.quadratic_eq_and_sq_cases.1

/-- Canonical sheet-exchange involution `τ : ↥(P₀ ⊔ P₁) ≃+* ↥(P₀ ⊔ P₁)` fixing `K` and
exchanging `P₀ ↔ P₁`, induced by `swap 0 1` in `Gal(N/K)`. -/
theorem SymSplitPair.two_sheet_descent {K P₀ P₁ N : Subfield M} {e : ℕ} {Δ : M}
    (sp : SymSplitPair K P₀ P₁ N e Δ) (he4 : 4 ≤ e)
    {a₀ b₁ w₀ : M} (ha₀ : a₀ ∈ P₀) (ha₀_ne : a₀ ≠ 0)
    (hb₁ : b₁ ∈ P₁) (hb₁_ne : b₁ ≠ 0)
    (hw₀ : w₀ ∈ P₀ ⊔ P₁) (hw₀_sq : w₀ ^ 2 = a₀ * b₁)
    (hexch : ∀ (τ : ↥(P₀ ⊔ P₁) ≃+* ↥(P₀ ⊔ P₁)),
      (∀ x (hx : x ∈ K), (τ ⟨x, le_sup_left (a := P₀) (b := P₁) (sp.hEP₀ hx)⟩ : M) = x) →
      (∀ z, τ (τ z) = z) →
      (∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₁ → (τ z : M) ∈ P₀) →
      (∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₀ → (τ z : M) ∈ P₁) →
      ∀ v : ↥(P₀ ⊔ P₁), (v : M) ^ 2 = (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) * b₁ →
        τ v = v) :
    (∃ C ∈ K, C ≠ 0 ∧ SqEq P₀ a₀ C ∧ SqEq P₁ b₁ C) ∨
    (e = 4 ∧ ∃ τ : ↥(P₀ ⊔ P₁) ≃+* ↥(P₀ ⊔ P₁),
      (∀ x (hx : x ∈ K), (τ ⟨x, le_sup_left (a := P₀) (b := P₁) (sp.hEP₀ hx)⟩ : M) = x) ∧
      (∀ z, τ (τ z) = z) ∧
      (∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₁ → (τ z : M) ∈ P₀) ∧
      (∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₀ → (τ z : M) ∈ P₁) ∧
      SqEq P₁ b₁ (Δ * (τ ⟨a₀, le_sup_left (a := P₀) (b := P₁) ha₀⟩ : M)) ∧
      SqEq P₀ a₀ (Δ * (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M))) := by
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  let NE : IntermediateField (↥K) M := subfieldToIF (sp.hEP₀.trans sp.hP₀N)
  let _ : CharZero NE := ifCharZero' NE
  obtain ⟨hfin, hgal, eqG, x, d, hx_inj, hx_eq, hd0, hd2, hd_act, hP₀, hP₁⟩ := sp.exists_galois
  let z0 : Fin e := ⟨0, by omega⟩
  let z1 : Fin e := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1]
  let ρ : Perm (Fin e) →* (NE ≃+* NE) :=
    { toFun := fun π => (eqG.symm π).toRingEquiv
      map_one' := RingEquiv.ext fun _ => by simp
      map_mul' := fun _ _ => RingEquiv.ext fun _ => by simp }
  have hρ_apply : ∀ π (y : NE), ρ π y = (eqG.symm π) y := fun _ _ => rfl
  have hP₀_stab : ∀ (y : NE), (y : M) ∈ P₀ ↔ ∀ π : Perm (Fin e), π z0 = z0 → ρ π y = y := by
    intro y; rw [hP₀ y]
    constructor
    · intro h π hπ; exact h (eqG.symm π) (by rwa [eqG.apply_symm_apply])
    · intro h σ hσ; simpa [hρ_apply] using h (eqG σ) hσ
  have hP₁_stab : ∀ (y : NE), (y : M) ∈ P₁ ↔ ∀ π : Perm (Fin e), π z1 = z1 → ρ π y = y := by
    intro y; rw [hP₁ y]
    constructor
    · intro h π hπ; exact h (eqG.symm π) (by rwa [eqG.apply_symm_apply])
    · intro h σ hσ; simpa [hρ_apply] using h (eqG σ) hσ
  -- `P₀ ⊔ P₁` is fixed by `Stab(0) ∩ Stab(1)` and swapped by `swap 0 1`!
  have hsup_le_N : P₀ ⊔ P₁ ≤ N := sup_le sp.hP₀N sp.hP₁N
  have hsup_stab_iff : ∀ y : NE, (y : M) ∈ P₀ ⊔ P₁ ↔
      ∀ π : Perm (Fin e), π z0 = z0 → π z1 = z1 → ρ π y = y := by
    intro y
    -- Use `sp.residual` (`Gal(N / P₁) ≃* Perm (Fin (e - 1))`) via `sym_residual_splitting`!
    obtain ⟨eqR, _, _, hfix_sup⟩ := sym_residual_splitting (by omega) NE eqG x hx_inj hx_eq hd_act
    let P₀N : IntermediateField (↥K) NE := IntermediateField.fixedField
      ((MulAction.stabilizer (Perm (Fin e)) z0).comap eqG.toMonoidHom)
    let P₁N : IntermediateField (↥K) NE := IntermediateField.fixedField
      ((MulAction.stabilizer (Perm (Fin e)) z1).comap eqG.toMonoidHom)
    have hP₀N_mem : ∀ u : NE, u ∈ P₀N ↔ (u : M) ∈ P₀ := fun u => by
      rw [IntermediateField.mem_fixedField_iff, hP₀ u]; rfl
    have hP₁N_mem : ∀ u : NE, u ∈ P₁N ↔ (u : M) ∈ P₁ := fun u => by
      rw [IntermediateField.mem_fixedField_iff, hP₁ u]; rfl
    constructor
    · intro hy π hπ0 hπ1
      let fixS : Subfield M :=
        { carrier := {w : M | ∃ hw : w ∈ N, ρ π ⟨w, hw⟩ = ⟨w, hw⟩}
          mul_mem' := by
            rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
            exact ⟨N.mul_mem hu hv, by
              have hm : (⟨u * v, N.mul_mem hu hv⟩ : NE) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
              rw [hm, map_mul, hu', hv']⟩
          one_mem' := ⟨N.one_mem, map_one (ρ π)⟩
          add_mem' := by
            rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
            exact ⟨N.add_mem hu hv, by
              have ha : (⟨u + v, N.add_mem hu hv⟩ : NE) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
              rw [ha, map_add, hu', hv']⟩
          zero_mem' := ⟨N.zero_mem, map_zero (ρ π)⟩
          neg_mem' := by
            rintro u ⟨hu, hu'⟩
            exact ⟨N.neg_mem hu, by
              have hn : (⟨-u, N.neg_mem hu⟩ : NE) = -⟨u, hu⟩ := rfl
              rw [hn, map_neg, hu']⟩
          inv_mem' := by
            rintro u ⟨hu, hu'⟩
            exact ⟨N.inv_mem hu, by
              have hi : (⟨u⁻¹, N.inv_mem hu⟩ : NE) = (⟨u, hu⟩ : NE)⁻¹ := rfl
              rw [hi, map_inv₀, hu']⟩ }
      have h0 : P₀ ≤ fixS := fun u hu => ⟨sp.hP₀N hu, (hP₀_stab ⟨u, sp.hP₀N hu⟩).mp hu π hπ0⟩
      have h1 : P₁ ≤ fixS := fun u hu => ⟨sp.hP₁N hu, (hP₁_stab ⟨u, sp.hP₁N hu⟩).mp hu π hπ1⟩
      obtain ⟨_, hy'⟩ := (sup_le h0 h1 : P₀ ⊔ P₁ ≤ fixS) hy
      exact hy'
    · intro hstab
      have hy_in : y ∈ P₀N ⊔ P₁N := (hfix_sup y).mpr fun τ hτ0 => by
        -- `τ : NE ≃ₐ[↥P₁N] NE` fixes `P₁N` (hence `eqG (τ.restrictScalars _) z1 = z1`) and `eqR τ 0 = 0`!
        let σ : NE ≃ₐ[↥K] NE := τ.restrictScalars (↥K)
        have hσ1 : eqG σ z1 = z1 := by
          have hx1 : x z1 ∈ P₁N := (hP₁N_mem (x z1)).mpr ((hP₁ (x z1)).mpr fun σ' hσ' => by rw [hx_eq σ' z1, hσ'])
          have hfix1 : σ (x z1) = x z1 := τ.commutes ⟨x z1, hx1⟩
          exact hx_inj ((hx_eq σ z1).symm.trans hfix1)
        have hσ0 : eqG σ z0 = z0 := by
          -- Every element of `P₀N ⊔ P₁N` is fixed by `τ` when `eqR τ 0 = 0`! In particular `x z0 ∈ P₀N ≤ P₀N ⊔ P₁N`!
          have hx0 : x z0 ∈ P₀N ⊔ P₁N := le_sup_left (a := P₀N) (b := P₁N)
            ((hP₀N_mem (x z0)).mpr ((hP₀ (x z0)).mpr fun σ' hσ' => by rw [hx_eq σ' z0, hσ']))
          have hfix0 : τ (x z0) = x z0 := (hfix_sup (x z0)).mp hx0 τ hτ0
          exact hx_inj ((hx_eq σ z0).symm.trans hfix0)
        have h1 := hstab (eqG σ) hσ0 hσ1
        rw [hρ_apply, eqG.symm_apply_apply] at h1
        exact h1
      let Ssup : IntermediateField (↥K) NE :=
        { carrier := {u : NE | (u : M) ∈ P₀ ⊔ P₁}
          mul_mem' := fun ha hb => (P₀ ⊔ P₁).mul_mem ha hb
          one_mem' := (P₀ ⊔ P₁).one_mem
          add_mem' := fun ha hb => (P₀ ⊔ P₁).add_mem ha hb
          zero_mem' := (P₀ ⊔ P₁).zero_mem
          algebraMap_mem' := fun r => le_sup_left (a := P₀) (b := P₁) (sp.hEP₀ r.2)
          inv_mem' := fun {u} hu => (P₀ ⊔ P₁).inv_mem hu }
      have h0 : P₀N ≤ Ssup := fun u hu => le_sup_left (a := P₀) (b := P₁) ((hP₀N_mem u).mp hu)
      have h1 : P₁N ≤ Ssup := fun u hu => le_sup_right (a := P₀) (b := P₁) ((hP₁N_mem u).mp hu)
      exact (sup_le h0 h1 : P₀N ⊔ P₁N ≤ Ssup) hy_in
  -- Construct `τ : ↥(P₀ ⊔ P₁) ≃+* ↥(P₀ ⊔ P₁)` as restriction of `ρ (swap z0 z1)`!
  have hsw_P₁_P₀ : ∀ y : NE, (y : M) ∈ P₁ → (ρ (swap z0 z1) y : M) ∈ P₀ := by
    intro y hy
    rw [hP₀_stab]
    intro π hπ0
    have hconj : (swap z0 z1 * π * swap z0 z1) z1 = z1 := by
      simp only [Perm.coe_mul, Function.comp_apply, swap_apply_right, hπ0, swap_apply_left]
    have h1 := (hP₁_stab y).mp hy (swap z0 z1 * π * swap z0 z1) hconj
    calc ρ π (ρ (swap z0 z1) y)
        = (ρ π * ρ (swap z0 z1)) y := rfl
      _ = ρ (π * swap z0 z1) y := by rw [← map_mul]
      _ = ρ (swap z0 z1 * (swap z0 z1 * π * swap z0 z1)) y := by
          congr 1; simp only [mul_assoc]; rw [← mul_assoc (swap z0 z1) (swap z0 z1), swap_mul_self, one_mul]
      _ = ρ (swap z0 z1) (ρ (swap z0 z1 * π * swap z0 z1) y) := by rw [map_mul]; rfl
      _ = ρ (swap z0 z1) y := by rw [h1]
  have hsw_P₀_P₁ : ∀ y : NE, (y : M) ∈ P₀ → (ρ (swap z0 z1) y : M) ∈ P₁ := by
    intro y hy
    rw [hP₁_stab]
    intro π hπ1
    have hconj : (swap z0 z1 * π * swap z0 z1) z0 = z0 := by
      simp only [Perm.coe_mul, Function.comp_apply, swap_apply_left, hπ1, swap_apply_right]
    have h1 := (hP₀_stab y).mp hy (swap z0 z1 * π * swap z0 z1) hconj
    calc ρ π (ρ (swap z0 z1) y)
        = (ρ π * ρ (swap z0 z1)) y := rfl
      _ = ρ (π * swap z0 z1) y := by rw [← map_mul]
      _ = ρ (swap z0 z1 * (swap z0 z1 * π * swap z0 z1)) y := by
          congr 1; simp only [mul_assoc]; rw [← mul_assoc (swap z0 z1) (swap z0 z1), swap_mul_self, one_mul]
      _ = ρ (swap z0 z1) (ρ (swap z0 z1 * π * swap z0 z1) y) := by rw [map_mul]; rfl
      _ = ρ (swap z0 z1) y := by rw [h1]
  have hsw_sup : ∀ y : NE, (y : M) ∈ P₀ ⊔ P₁ → (ρ (swap z0 z1) y : M) ∈ P₀ ⊔ P₁ := by
    intro y hy
    let S : Subfield M :=
      { carrier := {w : M | ∃ hw : w ∈ N, (ρ (swap z0 z1) ⟨w, hw⟩ : M) ∈ P₀ ⊔ P₁}
        mul_mem' := by
          rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
          exact ⟨N.mul_mem hu hv, by
            have hm : (⟨u * v, N.mul_mem hu hv⟩ : NE) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
            rw [hm, map_mul]; exact (P₀ ⊔ P₁).mul_mem hu' hv'⟩
        one_mem' := ⟨N.one_mem, by change (ρ (swap z0 z1) 1 : M) ∈ P₀ ⊔ P₁; rw [map_one]; exact (P₀ ⊔ P₁).one_mem⟩
        add_mem' := by
          rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
          exact ⟨N.add_mem hu hv, by
            have ha : (⟨u + v, N.add_mem hu hv⟩ : NE) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
            rw [ha, map_add]; exact (P₀ ⊔ P₁).add_mem hu' hv'⟩
        zero_mem' := ⟨N.zero_mem, by change (ρ (swap z0 z1) 0 : M) ∈ P₀ ⊔ P₁; rw [map_zero]; exact (P₀ ⊔ P₁).zero_mem⟩
        neg_mem' := by
          rintro u ⟨hu, hu'⟩
          exact ⟨N.neg_mem hu, by
            have hn : (⟨-u, N.neg_mem hu⟩ : NE) = -⟨u, hu⟩ := rfl
            rw [hn, map_neg]; exact (P₀ ⊔ P₁).neg_mem hu'⟩
        inv_mem' := by
          rintro u ⟨hu, hu'⟩
          exact ⟨N.inv_mem hu, by
            have hi : (⟨u⁻¹, N.inv_mem hu⟩ : NE) = (⟨u, hu⟩ : NE)⁻¹ := rfl
            rw [hi, map_inv₀]; exact (P₀ ⊔ P₁).inv_mem hu'⟩ }
    have h0 : P₀ ≤ S := fun u hu => ⟨sp.hP₀N hu, le_sup_right (a := P₀) (b := P₁) (hsw_P₀_P₁ ⟨u, sp.hP₀N hu⟩ hu)⟩
    have h1 : P₁ ≤ S := fun u hu => ⟨sp.hP₁N hu, le_sup_left (a := P₀) (b := P₁) (hsw_P₁_P₀ ⟨u, sp.hP₁N hu⟩ hu)⟩
    obtain ⟨_, hy'⟩ := (sup_le h0 h1 : P₀ ⊔ P₁ ≤ S) hy
    exact hy'
  have hsw_inv : ∀ y : NE, ρ (swap z0 z1) (ρ (swap z0 z1) y) = y := fun y => by
    change (ρ (swap z0 z1) * ρ (swap z0 z1)) y = y
    rw [← map_mul, swap_mul_self, map_one]; rfl
  let τ : ↥(P₀ ⊔ P₁) ≃+* ↥(P₀ ⊔ P₁) :=
    { toFun := fun z => ⟨(ρ (swap z0 z1) ⟨z.1, hsup_le_N z.2⟩ : M), hsw_sup ⟨z.1, hsup_le_N z.2⟩ z.2⟩
      invFun := fun z => ⟨(ρ (swap z0 z1) ⟨z.1, hsup_le_N z.2⟩ : M), hsw_sup ⟨z.1, hsup_le_N z.2⟩ z.2⟩
      left_inv := fun z => Subtype.ext (congrArg (Subtype.val : NE → M) (hsw_inv ⟨z.1, hsup_le_N z.2⟩))
      right_inv := fun z => Subtype.ext (congrArg (Subtype.val : NE → M) (hsw_inv ⟨z.1, hsup_le_N z.2⟩))
      map_mul' := fun u v => Subtype.ext (by
        have hm : (⟨u.1 * v.1, hsup_le_N ((P₀ ⊔ P₁).mul_mem u.2 v.2)⟩ : NE) =
            ⟨u.1, hsup_le_N u.2⟩ * ⟨v.1, hsup_le_N v.2⟩ := rfl
        change (ρ (swap z0 z1) ⟨u.1 * v.1, _⟩ : M) = _
        rw [hm, map_mul]; rfl)
      map_add' := fun u v => Subtype.ext (by
        have ha : (⟨u.1 + v.1, hsup_le_N ((P₀ ⊔ P₁).add_mem u.2 v.2)⟩ : NE) =
            ⟨u.1, hsup_le_N u.2⟩ + ⟨v.1, hsup_le_N v.2⟩ := rfl
        change (ρ (swap z0 z1) ⟨u.1 + v.1, _⟩ : M) = _
        rw [ha, map_add]; rfl) }
  have hτ_K : ∀ x (hx : x ∈ K), (τ ⟨x, le_sup_left (a := P₀) (b := P₁) (sp.hEP₀ hx)⟩ : M) = x := by
    intro x hx
    change ((eqG.symm (swap z0 z1)) (algebraMap (↥K) NE ⟨x, hx⟩) : M) = x
    rw [(eqG.symm (swap z0 z1)).commutes]
    rfl
  have hτ_inv : ∀ z, τ (τ z) = z := fun z => τ.left_inv z
  have hτ_10 : ∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₁ → (τ z : M) ∈ P₀ := fun z hz => hsw_P₁_P₀ ⟨z.1, hsup_le_N z.2⟩ hz
  have hτ_01 : ∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₀ → (τ z : M) ∈ P₁ := fun z hz => hsw_P₀_P₁ ⟨z.1, hsup_le_N z.2⟩ hz
  -- Build equivariant families `a, b : Fin e → NE` with `a 0 = a₀` and `b 1 = b₁`!
  let aE : NE := ⟨a₀, sp.hP₀N ha₀⟩
  let bE : NE := ⟨b₁, sp.hP₁N hb₁⟩
  let a : Fin e → NE := fun i => ρ (swap z0 i) aE
  let b : Fin e → NE := fun j => ρ (swap z1 j) bE
  have ha_eq : ∀ σ i, ρ σ (a i) = a (σ i) := by
    intro σ i
    have hstab : ((swap z0 (σ i))⁻¹ * (σ * swap z0 i)) z0 = z0 := by
      simp only [Perm.coe_mul, Function.comp_apply, swap_inv, swap_apply_left, swap_apply_right]
    calc ρ σ (ρ (swap z0 i) aE)
        = ρ (swap z0 (σ i) * ((swap z0 (σ i))⁻¹ * (σ * swap z0 i))) aE := by
          rw [mul_inv_cancel_left, map_mul]; rfl
      _ = ρ (swap z0 (σ i)) (ρ ((swap z0 (σ i))⁻¹ * (σ * swap z0 i)) aE) := by rw [map_mul]; rfl
      _ = ρ (swap z0 (σ i)) aE := by rw [(hP₀_stab aE).mp ha₀ _ hstab]
  have hb_eq : ∀ σ j, ρ σ (b j) = b (σ j) := by
    intro σ j
    have hstab : ((swap z1 (σ j))⁻¹ * (σ * swap z1 j)) z1 = z1 := by
      simp only [Perm.coe_mul, Function.comp_apply, swap_inv, swap_apply_left, swap_apply_right]
    calc ρ σ (ρ (swap z1 j) bE)
        = ρ (swap z1 (σ j) * ((swap z1 (σ j))⁻¹ * (σ * swap z1 j))) bE := by
          rw [mul_inv_cancel_left, map_mul]; rfl
      _ = ρ (swap z1 (σ j)) (ρ ((swap z1 (σ j))⁻¹ * (σ * swap z1 j)) bE) := by rw [map_mul]; rfl
      _ = ρ (swap z1 (σ j)) bE := by rw [(hP₁_stab bE).mp hb₁ _ hstab]
  have ha_z0 : a z0 = aE := by
    have h1 : swap z0 z0 = 1 := swap_self z0
    change ρ (swap z0 z0) aE = aE
    rw [h1, map_one]; rfl
  have hb_z1 : b z1 = bE := by
    have h1 : swap z1 z1 = 1 := swap_self z1
    change ρ (swap z1 z1) bE = bE
    rw [h1, map_one]; rfl
  have hb_z0 : (b z0 : M) = (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) := by
    change (ρ (swap z1 z0) bE : M) = (ρ (swap z0 z1) bE : M)
    rw [swap_comm]
  have ha_z1 : (a z1 : M) = (τ ⟨a₀, le_sup_left (a := P₀) (b := P₁) ha₀⟩ : M) := rfl
  let K_N : Subfield NE :=
    { carrier := {y : NE | (y : M) ∈ K}
      mul_mem' := fun hu hv => K.mul_mem hu hv
      one_mem' := K.one_mem
      add_mem' := fun hu hv => K.add_mem hu hv
      zero_mem' := K.zero_mem
      neg_mem' := fun hu => K.neg_mem hu
      inv_mem' := fun {u} hu => K.inv_mem hu }
  let δN : NE := ⟨Δ, (sp.hEP₀.trans sp.hP₀N) sp.hΔE⟩
  let wE : NE := ⟨w₀, hsup_le_N hw₀⟩
  have h2s := _root_.Ivrii.Formal.two_sheet_descent he4 (K := K_N) ρ
    (fun y hy => by
      have hbot : y ∈ (⊥ : IntermediateField (↥K) NE) := by
        rw [← IsGalois.fixedField_top (F := ↥K) (E := NE), IntermediateField.mem_fixedField_iff]
        intro σ _; simpa [hρ_apply] using hy (eqG σ)
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
      change (y : M) ∈ K
      rw [← congrArg (Subtype.val : NE → M) hr]
      exact r.2)
    x hx_inj (fun π i => by change (eqG.symm π) (x i) = x (π i); rw [hx_eq, eqG.apply_symm_apply])
    (δ := δN) (sδ := d) (fun h0 => sp.hΔ0 (congrArg Subtype.val h0)) (Subtype.ext hd2)
    (fun π => by
      change (eqG.symm π) d = ((Perm.sign π : ℤ) : NE) * d
      rw [hd_act (eqG.symm π), eqG.apply_symm_apply])
    a b
    (fun i h0 => ha₀_ne (congrArg (Subtype.val : NE → M)
      ((map_eq_zero_iff (ρ (swap z0 i)) (ρ (swap z0 i)).injective).mp h0)))
    (fun j h0 => hb₁_ne (congrArg (Subtype.val : NE → M)
      ((map_eq_zero_iff (ρ (swap z1 j)) (ρ (swap z1 j)).injective).mp h0)))
    ha_eq hb_eq
    (w₀ := wE) (fun π hπ0 hπ1 => (hsup_stab_iff wE).mp hw₀ π hπ0 hπ1)
    (by rw [ha_z0, hb_z1]; exact Subtype.ext hw₀_sq)
  rcases h2s with ⟨v, hv_sq, hv_eq, hv_desc⟩ | ⟨heq4, u, hu_stab, hu_sq⟩
  · left
    have hv01_mem : (v z0 z1 : M) ∈ P₀ ⊔ P₁ := (hsup_stab_iff (v z0 z1)).mpr fun π hπ0 hπ1 => by
      rw [hv_eq π z0 z1 h01, hπ0, hπ1]
    have hv01_sq : (v z0 z1 : M) ^ 2 = (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) * b₁ := by
      have h1 := congrArg (Subtype.val : NE → M) (hv_sq z0 z1 h01)
      change (v z0 z1 : M) ^ 2 = (b z0 : M) * (b z1 : M) at h1
      rw [h1, hb_z0, hb_z1]
    have hτv := hexch τ hτ_K hτ_inv hτ_10 hτ_01 ⟨(v z0 z1 : M), hv01_mem⟩ hv01_sq
    have hv10_eq : v z1 z0 = v z0 z1 := by
      have h1 : ρ (swap z0 z1) (v z0 z1) = v z1 z0 := by
        rw [hv_eq (swap z0 z1) z0 z1 h01, swap_apply_left, swap_apply_right]
      rw [← h1]
      exact Subtype.ext (congrArg (Subtype.val : ↥(P₀ ⊔ P₁) → M) hτv)
    obtain ⟨C, hCK, hC0, ⟨s, hs_stab, ha_C⟩, ⟨t, ht_stab, hb_C⟩⟩ := hv_desc hv10_eq
    have hsP₀ : (s : M) ∈ P₀ := (hP₀_stab s).mpr hs_stab
    have htP₀ : (t : M) ∈ P₀ := (hP₀_stab t).mpr ht_stab
    have hCM0 : (C : M) ≠ 0 := fun h0 => hC0 (Subtype.ext h0)
    have haM : a₀ = (C : M) * (s : M) ^ 2 := by
      have h1 := congrArg (Subtype.val : NE → M) ha_C
      rw [ha_z0] at h1; exact h1
    have hs0 : (s : M) ≠ 0 := fun h0 => ha₀_ne (by rw [haM, h0]; ring)
    have hb0M : (b z0 : M) = (C : M) * (t : M) ^ 2 := congrArg (Subtype.val : NE → M) hb_C
    -- Apply `τ` (which fixes `C ∈ K`) to `b z0 = C * t^2` to get `b₁ = C * (τ t)^2` in `P₁`!
    let t₁ : ↥(P₀ ⊔ P₁) := τ ⟨(t : M), le_sup_left (a := P₀) (b := P₁) htP₀⟩
    have ht₁P₁ : (t₁ : M) ∈ P₁ := hτ_01 _ htP₀
    have hb₁M : b₁ = (C : M) * (t₁ : M) ^ 2 := by
      have hbz_mem : (b z0 : M) ∈ P₀ ⊔ P₁ :=
        le_sup_left (a := P₀) (b := P₁) (by rw [hb_z0]; exact hτ_10 _ hb₁)
      have h1 : (⟨(b z0 : M), hbz_mem⟩ : ↥(P₀ ⊔ P₁)) =
          ⟨(C : M), le_sup_left (a := P₀) (b := P₁) (sp.hEP₀ hCK)⟩ *
          (⟨(t : M), le_sup_left (a := P₀) (b := P₁) htP₀⟩ * ⟨(t : M), le_sup_left (a := P₀) (b := P₁) htP₀⟩) :=
        Subtype.ext (by simpa [sq] using hb0M)
      have h2 := congrArg (fun q => (τ q : M)) h1
      simp only [map_mul, Subfield.coe_mul, hτ_K (C : M) hCK] at h2
      have h3 : (τ ⟨(b z0 : M), hbz_mem⟩ : M) = b₁ := by
        have hbz : (⟨(b z0 : M), hbz_mem⟩ : ↥(P₀ ⊔ P₁)) = τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ :=
          Subtype.ext hb_z0
        rw [hbz, hτ_inv]
      rw [h3] at h2
      simpa [t₁, sq] using h2
    have ht₁0 : (t₁ : M) ≠ 0 := fun h0 => hb₁_ne (by rw [hb₁M, h0]; ring)
    exact ⟨(C : M), hCK, hCM0, ⟨(s : M), hsP₀, hs0, by rw [haM]; ring⟩,
      ⟨(t₁ : M), ht₁P₁, ht₁0, by rw [hb₁M]; ring⟩⟩
  · right
    -- In Case 2 (`e = 4`): `u ∈ P₀ ⊔ P₁` satisfies `u^2 = Δ * b₀ * b₁`, and `w₀^2 = a₀ * b₁`.
    -- Thus `(u / w₀)^2 = (Δ * b₀) / a₀ ∈ P₀`, so by `sp.symm.residual.preservesSquares` (`e - 1 = 3`),
    -- `u / w₀ ∈ P₀`, giving `SqEq P₀ a₀ (Δ * b₀)` and (via `τ`) `SqEq P₁ b₁ (Δ * τ(a₀))`!
    have hu_mem : (u : M) ∈ P₀ ⊔ P₁ := (hsup_stab_iff u).mpr hu_stab
    have hu_sqM : (u : M) ^ 2 = Δ * (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) * b₁ := by
      have h1 := congrArg (Subtype.val : NE → M) hu_sq
      change (u : M) ^ 2 = Δ * (b z0 : M) * (b z1 : M) at h1
      rwa [hb_z0, hb_z1] at h1
    have hb₀_mem : (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) ∈ P₀ := hτ_10 _ hb₁
    have hb₀_ne : (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) ≠ 0 := by
      intro h0
      have := congrArg (fun q => (τ q : M))
        (Subtype.ext h0 : τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ = 0)
      rw [hτ_inv, map_zero] at this
      exact hb₁_ne this
    have hw₀_ne : w₀ ≠ 0 := fun h0 => mul_ne_zero ha₀_ne hb₁_ne (by rw [← hw₀_sq, h0]; ring)
    have huw_sq : ((u : M) / w₀) ^ 2 = Δ * (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) / a₀ := by
      rw [div_pow, hu_sqM, hw₀_sq]
      field_simp [ha₀_ne, hb₁_ne]
    have hpres : PreservesSquares P₀ (P₀ ⊔ P₁) := by
      have hp := sp.symm.residual.preservesSquares (by omega)
      rwa [sup_comm P₁ P₀] at hp
    have huw_P₀ : (u : M) / w₀ ∈ P₀ := hpres.2 ((u : M) / w₀) ((P₀ ⊔ P₁).div_mem hu_mem hw₀)
      (by rw [huw_sq]; exact P₀.div_mem (P₀.mul_mem (sp.hEP₀ sp.hΔE) hb₀_mem) ha₀)
    have huw_ne : (u : M) / w₀ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at huw_sq
      exact div_ne_zero (mul_ne_zero sp.hΔ0 hb₀_ne) ha₀_ne huw_sq.symm
    have hsq_P₀ : SqEq P₀ a₀ (Δ * (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M)) := by
      refine ⟨((u : M) / w₀)⁻¹, P₀.inv_mem huw_P₀, inv_ne_zero huw_ne, ?_⟩
      rw [inv_pow, huw_sq]
      field_simp [sp.hΔ0, hb₀_ne, ha₀_ne]
    -- Apply `τ` to `a₀ = r^2 * (Δ * τ(b₁))` to get `τ(a₀) = (τ r)^2 * (Δ * b₁)` -> `SqEq P₁ b₁ (Δ * τ(a₀))`!
    rcases hsq_P₀ with ⟨r, hrP₀, hr0, hra⟩
    have hsq_P₀' : SqEq P₀ a₀ (Δ * (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M)) :=
      ⟨r, hrP₀, hr0, hra⟩
    let r₁ : ↥(P₀ ⊔ P₁) := τ ⟨r, le_sup_left (a := P₀) (b := P₁) hrP₀⟩
    have hr₁P₁ : (r₁ : M) ∈ P₁ := hτ_01 _ hrP₀
    have hτa : (τ ⟨a₀, le_sup_left (a := P₀) (b := P₁) ha₀⟩ : M) =
        (r₁ : M) ^ 2 * (Δ * b₁) := by
      have hel : (⟨a₀, le_sup_left (a := P₀) (b := P₁) ha₀⟩ : ↥(P₀ ⊔ P₁)) =
          (⟨r, le_sup_left (a := P₀) (b := P₁) hrP₀⟩ * ⟨r, le_sup_left (a := P₀) (b := P₁) hrP₀⟩) *
          (⟨Δ, le_sup_left (a := P₀) (b := P₁) (sp.hEP₀ sp.hΔE)⟩ * τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩) :=
        Subtype.ext (by simpa [sq] using hra)
      have h1 := congrArg (fun q => (τ q : M)) hel
      simp only [map_mul, Subfield.coe_mul, hτ_inv] at h1
      rw [hτ_K Δ sp.hΔE] at h1
      simpa [r₁, sq] using h1
    have hr₁0 : (r₁ : M) ≠ 0 := by
      intro h0
      have := congrArg (fun q => (τ q : M)) (Subtype.ext h0 : r₁ = 0)
      rw [hτ_inv, map_zero] at this
      exact hr0 this
    have hsq_P₁ : SqEq P₁ b₁ (Δ * (τ ⟨a₀, le_sup_left (a := P₀) (b := P₁) ha₀⟩ : M)) := by
      refine ⟨(Δ * (r₁ : M))⁻¹, P₁.inv_mem (P₁.mul_mem (sp.hEP₁ sp.hΔE) hr₁P₁),
        inv_ne_zero (mul_ne_zero sp.hΔ0 hr₁0), ?_⟩
      rw [hτa, inv_pow, mul_pow]
      field_simp [sp.hΔ0, hr₁0]
    exact ⟨heq4, τ, hτ_K, hτ_inv, hτ_10, hτ_01, hsq_P₁, hsq_P₀'⟩

/-- Helper for `e = 3`: given `sp₁ : SymSplitPair K₁ P₀ P₁ N₁ 3 Δ₁` and a field `E_R` such that
`N₁ ∩ (P₁ ⊔ E_R) = P₁`, constructs the residual involution `τ : ↥(N₁ ⊔ E_R) ≃+* ↥(N₁ ⊔ E_R)`
fixing `P₁ ⊔ E_R` whose restriction to `N₁` is `swap 0 2` (fixing `P₁`). -/
private theorem residual_cubic_involution {K₁ P₀ P₁ N₁ E_R : Subfield M} {Δ₁ : M}
    (sp₁ : SymSplitPair K₁ P₀ P₁ N₁ 3 Δ₁)
    (hdisj : ∀ z : M, z ∈ N₁ → z ∈ P₁ ⊔ E_R → z ∈ P₁) :
    ∃ (ρ₁ : Perm (Fin 3) →* (↥N₁ ≃+* ↥N₁))
      (τ : ↥(N₁ ⊔ E_R) ≃+* ↥(N₁ ⊔ E_R)) (d₁ : ↥N₁),
      (∀ z : ↥N₁, (∀ σ : Perm (Fin 3), ρ₁ σ z = z) → (z : M) ∈ K₁) ∧
      (∀ z : ↥N₁, (z : M) ∈ K₁ → ∀ σ : Perm (Fin 3), ρ₁ σ z = z) ∧
      (∀ z : ↥N₁, (z : M) ∈ P₀ ↔ ρ₁ (swap 1 2) z = z) ∧
      (∀ z : ↥N₁, (z : M) ∈ P₁ ↔ ρ₁ (swap 0 2) z = z) ∧
      (d₁ : M) ≠ 0 ∧ (d₁ : M) ^ 2 = Δ₁ ∧ ρ₁ (swap 0 2) d₁ = -d₁ ∧
      (∀ z : ↥(N₁ ⊔ E_R), (z : M) ∈ P₁ ⊔ E_R ↔ τ z = z) ∧
      (∀ z : ↥N₁, (τ ⟨z.1, le_sup_left (a := N₁) (b := E_R) z.2⟩ : M) = (ρ₁ (swap 0 2) z : M)) := by
  let _ : Algebra (↥K₁) M := RingHom.toAlgebra K₁.subtype
  let NK₁ : IntermediateField (↥K₁) M := subfieldToIF (sp₁.hEP₀.trans sp₁.hP₀N)
  obtain ⟨hfin, hgal, eqG, _, d, _, _, hd0, hd2, hd_act, hP₀, hP₁⟩ := sp₁.exists_galois
  let eN₁ : NK₁ ≃+* ↥N₁ :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let ρ₁ : Perm (Fin 3) →* (↥N₁ ≃+* ↥N₁) :=
    { toFun := fun π => (eN₁.symm.trans (eqG.symm π).toRingEquiv).trans eN₁
      map_one' := RingEquiv.ext fun _ => Subtype.ext (by simp [eN₁])
      map_mul' := fun π₁ π₂ => RingEquiv.ext fun _ => Subtype.ext (by simp [eN₁]) }
  have hρ₁_val : ∀ π (z : ↥N₁), (ρ₁ π z : M) = ((eqG.symm π) (eN₁.symm z) : M) := fun _ _ => rfl
  -- Check `Stab(0)` in `Perm (Fin 3)` is `{1, swap 1 2}`, and `Stab(1)` is `{1, swap 0 2}`!
  have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by omega
  have hstab0_fin3 : ∀ π : Perm (Fin 3), π 0 = 0 → π = 1 ∨ π = swap 1 2 := by
    intro π h0
    rcases hfin3 (π 1) with h1 | h1 | h1
    · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
    · left; apply Equiv.ext; intro i; fin_cases i
      · exact h0
      · exact h1
      · rcases hfin3 (π 2) with h2 | h2 | h2
        · exact absurd (π.injective (h2.trans h0.symm)) (by decide)
        · exact absurd (π.injective (h2.trans h1.symm)) (by decide)
        · exact h2
    · right; apply Equiv.ext; intro i; fin_cases i
      · exact h0
      · exact h1
      · rcases hfin3 (π 2) with h2 | h2 | h2
        · exact absurd (π.injective (h2.trans h0.symm)) (by decide)
        · exact h2
        · exact absurd (π.injective (h2.trans h1.symm)) (by decide)
  have hstab1_fin3 : ∀ π : Perm (Fin 3), π 1 = 1 → π = 1 ∨ π = swap 0 2 := by
    intro π h1
    rcases hfin3 (π 0) with h0 | h0 | h0
    · left; apply Equiv.ext; intro i; fin_cases i
      · exact h0
      · exact h1
      · rcases hfin3 (π 2) with h2 | h2 | h2
        · exact absurd (π.injective (h2.trans h0.symm)) (by decide)
        · exact absurd (π.injective (h2.trans h1.symm)) (by decide)
        · exact h2
    · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    · right; apply Equiv.ext; intro i; fin_cases i
      · exact h0
      · exact h1
      · rcases hfin3 (π 2) with h2 | h2 | h2
        · exact h2
        · exact absurd (π.injective (h2.trans h1.symm)) (by decide)
        · exact absurd (π.injective (h2.trans h0.symm)) (by decide)
  -- Base-change `sp₁.residual : SymSplit P₁ N₁ N₁ 2 Δ₁` across `P₁ ⊔ E_R`!
  have hres : SymSplit P₁ N₁ N₁ 2 Δ₁ := by
    have hr := sp₁.residual
    rwa [sp₁.sup_eq_of_three] at hr
  have hbc : SymSplit (P₁ ⊔ E_R) (N₁ ⊔ (P₁ ⊔ E_R)) (N₁ ⊔ (P₁ ⊔ E_R)) 2 Δ₁ :=
    hres.base_change le_sup_left hdisj
  have hsup_eq : N₁ ⊔ (P₁ ⊔ E_R) = N₁ ⊔ E_R := by
    rw [← sup_assoc, sup_eq_left.mpr sp₁.hP₁N]
  have hbc' : SymSplit (P₁ ⊔ E_R) (N₁ ⊔ E_R) (N₁ ⊔ E_R) 2 Δ₁ := hsup_eq ▸ hbc
  let _ : Algebra (↥(P₁ ⊔ E_R)) M := RingHom.toAlgebra (P₁ ⊔ E_R).subtype
  let N_EU : IntermediateField (↥(P₁ ⊔ E_R)) M := subfieldToIF (hbc'.hEH.trans hbc'.hHN)
  obtain ⟨hfinU, hgalU, eqGU, _, _, _, _, _, _, _, _⟩ := hbc'.exists_galois
  let σU : N_EU ≃ₐ[↥(P₁ ⊔ E_R)] N_EU := eqGU.symm (swap 0 1)
  have hσU_ne : σU ≠ 1 := fun h1 => by
    have h := congrArg eqGU h1; rw [eqGU.apply_symm_apply, map_one] at h
    exact absurd (congrFun (congrArg DFunLike.coe h) 0) (by decide)
  let eU : ↥(N₁ ⊔ E_R) ≃+* N_EU :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let τ : ↥(N₁ ⊔ E_R) ≃+* ↥(N₁ ⊔ E_R) := (eU.trans σU.toRingEquiv).trans eU.symm
  -- Restrict `σU` to `N₁` over `P₁`: it must be the unique non-identity `P₁`-automorphism of `N₁`, i.e., `ρ₁ (swap 0 2)`!
  have hτ_on_N₁ : ∀ z : ↥N₁,
      (τ ⟨z.1, le_sup_left (a := N₁) (b := E_R) z.2⟩ : M) = (ρ₁ (swap 0 2) z : M) := by
    let _ : Algebra (↥P₁) M := RingHom.toAlgebra P₁.subtype
    let _ : CharZero (↥P₁) := subfieldCharZero' P₁
    let NP₁ : IntermediateField (↥P₁) M := subfieldToIF (hres.hEH.trans hres.hHN)
    obtain ⟨hfinP, hgalP, eqGP, _, _, _, _, _, _, _, _⟩ := hres.exists_galois
    let NEU_P₁ : IntermediateField (↥P₁) M := subfieldToIF (sp₁.hP₁N.trans le_sup_left : P₁ ≤ N₁ ⊔ E_R)
    have hle_NP : NP₁ ≤ NEU_P₁ := fun y hy => le_sup_left (a := N₁) (b := E_R) hy
    let σU_P₁ : NEU_P₁ ≃ₐ[↥P₁] NEU_P₁ :=
      AlgEquiv.ofCommutes
        { toFun := fun y => ⟨(σU ⟨y.1, y.2⟩ : M), (σU ⟨y.1, y.2⟩).2⟩
          invFun := fun y => ⟨(σU.symm ⟨y.1, y.2⟩ : M), (σU.symm ⟨y.1, y.2⟩).2⟩
          left_inv := fun y => Subtype.ext (congrArg (Subtype.val : N_EU → M) (σU.symm_apply_apply ⟨y.1, y.2⟩))
          right_inv := fun y => Subtype.ext (congrArg (Subtype.val : N_EU → M) (σU.apply_symm_apply ⟨y.1, y.2⟩))
          map_mul' := fun a b => Subtype.ext (congrArg (Subtype.val : N_EU → M) (map_mul σU ⟨a.1, a.2⟩ ⟨b.1, b.2⟩))
          map_add' := fun a b => Subtype.ext (congrArg (Subtype.val : N_EU → M) (map_add σU ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)) }
        (fun r => Subtype.ext (congrArg (Subtype.val : N_EU → M)
          (σU.commutes ⟨r.1, le_sup_left (a := P₁) (b := E_R) r.2⟩)))
    let resHom : NP₁ →ₐ[↥P₁] NP₁ :=
      { toFun := fun y => ⟨(σU ⟨y.1, hle_NP y.2⟩ : M),
          normal_subfield_stable (E := ↥P₁) (N := NP₁) (NE := NEU_P₁) hle_NP σU_P₁ y.2⟩
        map_one' := Subtype.ext (by change (σU 1 : M) = 1; rw [map_one]; rfl)
        map_mul' := fun a b => Subtype.ext (by
          change (σU (⟨a.1, hle_NP a.2⟩ * ⟨b.1, hle_NP b.2⟩) : M) = _; rw [map_mul]; rfl)
        map_zero' := Subtype.ext (by change (σU 0 : M) = 0; rw [map_zero]; rfl)
        map_add' := fun a b => Subtype.ext (by
          change (σU (⟨a.1, hle_NP a.2⟩ + ⟨b.1, hle_NP b.2⟩) : M) = _; rw [map_add]; rfl)
        commutes' := fun r => Subtype.ext (by
          change (σU ⟨r.1, hle_NP (sp₁.hP₁N r.2)⟩ : M) = r.1
          exact congrArg (Subtype.val : N_EU → M) (σU.commutes ⟨r.1, le_sup_left (a := P₁) (b := E_R) r.2⟩)) }
    let resAut : NP₁ ≃ₐ[↥P₁] NP₁ :=
      AlgEquiv.ofBijective resHom ⟨resHom.injective, resHom.toLinearMap.surjective_of_injective resHom.injective⟩
    have hres_ne : resAut ≠ 1 := by
      intro h1; apply hσU_ne; apply AlgEquiv.ext; intro y
      let fixS : Subfield M :=
        { carrier := {w : M | ∃ hw : w ∈ N_EU, σU ⟨w, hw⟩ = ⟨w, hw⟩}
          mul_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            exact ⟨N_EU.mul_mem ha hb, by
              have hm : (⟨a * b, N_EU.mul_mem ha hb⟩ : N_EU) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
              rw [hm, map_mul, ha', hb']⟩
          one_mem' := ⟨N_EU.one_mem, map_one σU⟩
          add_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            exact ⟨N_EU.add_mem ha hb, by
              have ha_ : (⟨a + b, N_EU.add_mem ha hb⟩ : N_EU) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
              rw [ha_, map_add, ha', hb']⟩
          zero_mem' := ⟨N_EU.zero_mem, map_zero σU⟩
          neg_mem' := by
            rintro a ⟨ha, ha'⟩
            exact ⟨N_EU.neg_mem ha, by
              have hn : (⟨-a, N_EU.neg_mem ha⟩ : N_EU) = -⟨a, ha⟩ := rfl
              rw [hn, map_neg, ha']⟩
          inv_mem' := by
            rintro a ⟨ha, ha'⟩
            exact ⟨N_EU.inv_mem ha, by
              have hi : (⟨a⁻¹, N_EU.inv_mem ha⟩ : N_EU) = (⟨a, ha⟩ : N_EU)⁻¹ := rfl
              rw [hi, map_inv₀, ha']⟩ }
      have hN_le : N₁ ≤ fixS := fun w hw =>
        ⟨le_sup_left (a := N₁) (b := E_R) hw, Subtype.ext (congrArg (fun f : NP₁ ≃ₐ[↥P₁] NP₁ => (f ⟨w, hw⟩ : M)) h1)⟩
      have hE_le : E_R ≤ fixS := fun w hw =>
        ⟨le_sup_right (a := N₁) (b := E_R) hw, σU.commutes ⟨w, le_sup_right (a := P₁) (b := E_R) hw⟩⟩
      obtain ⟨_, hy'⟩ := (sup_le hN_le hE_le : N₁ ⊔ E_R ≤ fixS) y.2
      exact hy'
    let swAut : NP₁ ≃ₐ[↥P₁] NP₁ :=
      AlgEquiv.ofCommutes
        { toFun := fun y => ⟨(ρ₁ (swap 0 2) ⟨y.1, y.2⟩ : M), (ρ₁ (swap 0 2) ⟨y.1, y.2⟩).2⟩
          invFun := fun y => ⟨(ρ₁ (swap 0 2) ⟨y.1, y.2⟩ : M), (ρ₁ (swap 0 2) ⟨y.1, y.2⟩).2⟩
          left_inv := fun y => Subtype.ext (by
            change (ρ₁ (swap 0 2) (ρ₁ (swap 0 2) ⟨y.1, y.2⟩) : M) = y.1
            have h1 : (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) ⟨y.1, y.2⟩ = ⟨y.1, y.2⟩ := by
              rw [← map_mul, swap_mul_self, map_one]; rfl
            exact congrArg Subtype.val h1)
          right_inv := fun y => Subtype.ext (by
            change (ρ₁ (swap 0 2) (ρ₁ (swap 0 2) ⟨y.1, y.2⟩) : M) = y.1
            have h1 : (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) ⟨y.1, y.2⟩ = ⟨y.1, y.2⟩ := by
              rw [← map_mul, swap_mul_self, map_one]; rfl
            exact congrArg Subtype.val h1)
          map_mul' := fun a b => Subtype.ext (by
            have hm : (⟨a.1 * b.1, N₁.mul_mem a.2 b.2⟩ : ↥N₁) = ⟨a.1, a.2⟩ * ⟨b.1, b.2⟩ := rfl
            change (ρ₁ (swap 0 2) ⟨a.1 * b.1, _⟩ : M) = _; rw [hm, map_mul]; rfl)
          map_add' := fun a b => Subtype.ext (by
            have ha : (⟨a.1 + b.1, N₁.add_mem a.2 b.2⟩ : ↥N₁) = ⟨a.1, a.2⟩ + ⟨b.1, b.2⟩ := rfl
            change (ρ₁ (swap 0 2) ⟨a.1 + b.1, _⟩ : M) = _; rw [ha, map_add]; rfl) }
        (fun r => Subtype.ext (by
          change ((eqG.symm (swap 0 2)) ⟨r.1, sp₁.hP₁N r.2⟩ : M) = r.1
          have h1 := (hP₁ ⟨r.1, sp₁.hP₁N r.2⟩).mp r.2 (eqG.symm (swap 0 2))
            (by rw [eqG.apply_symm_apply]; change swap (0 : Fin 3) 2 1 = 1; decide)
          exact congrArg (Subtype.val : NK₁ → M) h1))
    have hsw_ne : swAut ≠ 1 := by
      intro h1
      have hfix : (swAut ⟨d.1, d.2⟩ : M) = (d : M) :=
        congrArg (fun f : NP₁ ≃ₐ[↥P₁] NP₁ => (f ⟨d.1, d.2⟩ : M)) h1
      have hneg : (swAut ⟨d.1, d.2⟩ : M) = -(d : M) := by
        change ((eqG.symm (swap 0 2)) d : M) = -(d : M)
        have hact := hd_act (eqG.symm (swap 0 2))
        rw [eqG.apply_symm_apply, Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)] at hact
        simpa using congrArg (Subtype.val : NK₁ → M) hact
      have h2d : (2 : M) * (d : M) = 0 := by linear_combination hfix.symm.trans hneg
      exact hd0 (Subtype.ext ((mul_eq_zero.mp h2d).resolve_left two_ne_zero))
    have hperm2 : ∀ π : Perm (Fin 2), π ≠ 1 → π = swap 0 1 := by
      intro π hπ
      have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by omega
      rcases hfin2 (π 0) with h0 | h0
      · exfalso; apply hπ; apply Equiv.ext; intro i; fin_cases i
        · exact h0
        · rcases hfin2 (π 1) with h1 | h1
          · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
          · exact h1
      · apply Equiv.ext; intro i; fin_cases i
        · exact h0
        · rcases hfin2 (π 1) with h1 | h1
          · exact h1
          · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
    have heq_aut : resAut = swAut := eqGP.injective (
      (hperm2 (eqGP resAut) (fun h => hres_ne (eqGP.injective (h.trans (map_one eqGP).symm)))).trans
      (hperm2 (eqGP swAut) (fun h => hsw_ne (eqGP.injective (h.trans (map_one eqGP).symm)))).symm)
    intro z
    exact congrArg (fun f : NP₁ ≃ₐ[↥P₁] NP₁ => (f ⟨z.1, z.2⟩ : M)) heq_aut
  refine ⟨ρ₁, τ, eN₁ d, ?_, ?_, ?_, ?_, fun h0 => hd0 (Subtype.ext h0), hd2, ?_, ?_, hτ_on_N₁⟩
  · intro z hz
    have hbot : eN₁.symm z ∈ (⊥ : IntermediateField (↥K₁) NK₁) := by
      rw [← IsGalois.fixedField_top (F := ↥K₁) (E := NK₁), IntermediateField.mem_fixedField_iff]
      intro σ _
      have h1 := congrArg (Subtype.val : ↥N₁ → M) (hz (eqG σ))
      rw [hρ₁_val, eqG.symm_apply_apply] at h1
      exact Subtype.ext h1
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
    have h1 : (r : M) = (z : M) := congrArg (Subtype.val : NK₁ → M) hr
    exact h1 ▸ r.2
  · intro z hz σ
    apply Subtype.ext
    rw [hρ₁_val]
    have hz_alg : eN₁.symm z = algebraMap (↥K₁) NK₁ ⟨z.1, hz⟩ := rfl
    rw [hz_alg, (eqG.symm σ).commutes]; rfl
  · intro z
    change ((eN₁.symm z : NK₁) : M) ∈ P₀ ↔ _
    rw [hP₀ (eN₁.symm z)]
    constructor
    · intro h
      apply Subtype.ext; rw [hρ₁_val]
      exact congrArg (Subtype.val : NK₁ → M)
        (h (eqG.symm (swap 1 2)) (by rw [eqG.apply_symm_apply]; change swap (1 : Fin 3) 2 0 = 0; decide))
    · intro h σ hσ0
      rcases hstab0_fin3 (eqG σ) hσ0 with h1 | hsw
      · have hσ1 : σ = 1 := eqG.injective (h1.trans (map_one eqG).symm)
        rw [hσ1]; rfl
      · have hσs : σ = eqG.symm (swap 1 2) := eqG.injective (hsw.trans (eqG.apply_symm_apply _).symm)
        rw [hσs]
        exact Subtype.ext (congrArg (Subtype.val : ↥N₁ → M) h)
  · intro z
    change ((eN₁.symm z : NK₁) : M) ∈ P₁ ↔ _
    rw [hP₁ (eN₁.symm z)]
    constructor
    · intro h
      apply Subtype.ext; rw [hρ₁_val]
      exact congrArg (Subtype.val : NK₁ → M)
        (h (eqG.symm (swap 0 2)) (by rw [eqG.apply_symm_apply]; change swap (0 : Fin 3) 2 1 = 1; decide))
    · intro h σ hσ1
      rcases hstab1_fin3 (eqG σ) hσ1 with h1 | hsw
      · have hσ1 : σ = 1 := eqG.injective (h1.trans (map_one eqG).symm)
        rw [hσ1]; rfl
      · have hσs : σ = eqG.symm (swap 0 2) := eqG.injective (hsw.trans (eqG.apply_symm_apply _).symm)
        rw [hσs]
        exact Subtype.ext (congrArg (Subtype.val : ↥N₁ → M) h)
  · apply Subtype.ext
    rw [hρ₁_val]
    have hact := hd_act (eqG.symm (swap 0 2))
    rw [eqG.apply_symm_apply, Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)] at hact
    simpa [eN₁] using congrArg (Subtype.val : NK₁ → M) hact
  · intro z
    constructor
    · intro hz
      apply Subtype.ext
      change (σU (algebraMap (↥(P₁ ⊔ E_R)) N_EU ⟨z.1, hz⟩) : M) = z.1
      rw [σU.commutes]; rfl
    · intro hz_fix
      have hbot : eU z ∈ (⊥ : IntermediateField (↥(P₁ ⊔ E_R)) N_EU) := by
        rw [← IsGalois.fixedField_top (F := ↥(P₁ ⊔ E_R)) (E := N_EU), IntermediateField.mem_fixedField_iff]
        intro σ _
        have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by omega
        have hcases : eqGU σ = 1 ∨ eqGU σ = swap 0 1 := by
          rcases hfin2 (eqGU σ 0) with h0 | h0
          · left; apply Equiv.ext; intro i; fin_cases i
            · exact h0
            · rcases hfin2 (eqGU σ 1) with h1 | h1
              · exact absurd ((eqGU σ).injective (h1.trans h0.symm)) (by decide)
              · exact h1
          · right; apply Equiv.ext; intro i; fin_cases i
            · exact h0
            · rcases hfin2 (eqGU σ 1) with h1 | h1
              · exact h1
              · exact absurd ((eqGU σ).injective (h1.trans h0.symm)) (by decide)
        rcases hcases with h1 | hsw
        · have hσ1 : σ = 1 := eqGU.injective (h1.trans (map_one eqGU).symm)
          rw [hσ1]; rfl
        · have hσs : σ = σU := eqGU.injective (hsw.trans (eqGU.apply_symm_apply _).symm)
          rw [hσs]
          exact Subtype.ext (congrArg (Subtype.val : ↥(N₁ ⊔ E_R) → M) hz_fix)
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
      have h1 : (r : M) = (z : M) := congrArg (Subtype.val : N_EU → M) hr
      exact h1 ▸ r.2

/-- Residual cubic descent, Case 1 (`M` available in `R`, §12.2 lines 3136–3157),
packaged directly on `SymSplitPair K₁ P₀ P₁ N₁ 3 Δ₁` with zero global automorphisms. -/
theorem SymSplitPair.residual_cubic_available {K₁ P₀ P₁ N₁ E_R : Subfield M} {Δ₁ : M}
    (sp₁ : SymSplitPair K₁ P₀ P₁ N₁ 3 Δ₁)
    (hdisj : ∀ z : M, z ∈ N₁ → z ∈ P₁ ⊔ E_R → z ∈ P₁)
    {a₀ b w δ₂ : M} (ha₀ : a₀ ∈ P₀) (ha₀_ne : a₀ ≠ 0)
    (hb : b ∈ E_R) (hb_ne : b ≠ 0)
    (hw : w ∈ (P₀ ⊔ P₁) ⊔ E_R) (heq : w ^ 2 = a₀ * b)
    (hδ₂ : δ₂ ∈ P₁)
    (V₁ : Set M) (hV_K : ∀ v ∈ V₁, v ∈ K₁) (hV_ne : ∀ v ∈ V₁, v ≠ 0)
    (hV_inv : ∀ v ∈ V₁, v⁻¹ ∈ V₁)
    (hker : ∀ u ∈ P₁, u ≠ 0 → (∃ s ∈ P₁ ⊔ E_R, s ^ 2 = u) →
      ∃ v ∈ V₁, SqEq P₁ u v ∨ SqEq P₁ u (v * δ₂))
    (hnorm_not_mem : ∀ (ρ₁ : Perm (Fin 3) →* (↥N₁ ≃+* ↥N₁)),
      (∀ z : ↥N₁, (∀ σ : Perm (Fin 3), ρ₁ σ z = z) → (z : M) ∈ K₁) →
      (∀ z : ↥N₁, (z : M) ∈ K₁ → ∀ σ : Perm (Fin 3), ρ₁ σ z = z) →
      (∀ z : ↥N₁, (z : M) ∈ P₀ ↔ ρ₁ (swap 1 2) z = z) →
      (∀ z : ↥N₁, (z : M) ∈ P₁ ↔ ρ₁ (swap 0 2) z = z) →
      ∀ v ∈ V₁, ∀ t ∈ K₁, (cubicNorm (M := ↥N₁) ρ₁ ⟨δ₂, sp₁.hP₁N hδ₂⟩ : M) ≠ v * t ^ 2) :
    ∃ c ∈ K₁, c ≠ 0 ∧ SqEq P₀ a₀ c := by
  obtain ⟨ρ₁, τ, _, hfixK, hKfix, hP₀_iff, hP₁_iff, _, _, _, hτ_iff, hτ_on_N₁⟩ :=
    residual_cubic_involution sp₁ hdisj
  let a₀N : ↥N₁ := ⟨a₀, sp₁.hP₀N ha₀⟩
  let a₂N : ↥N₁ := ρ₁ (swap 0 2) a₀N
  have ha₂_ne : (a₂N : M) ≠ 0 := by
    intro h0
    have h1 : a₂N = 0 := Subtype.ext h0
    exact ha₀_ne (congrArg (Subtype.val : ↥N₁ → M) ((map_eq_zero_iff (ρ₁ (swap 0 2)) (ρ₁ (swap 0 2)).injective).mp h1))
  let uN : ↥N₁ := a₀N * a₂N
  have hu_P₁ : (uN : M) ∈ P₁ := (hP₁_iff uN).mpr (by
    simp only [uN, map_mul, a₂N]
    have h2 : ρ₁ (swap 0 2) (ρ₁ (swap 0 2) a₀N) = a₀N := by
      change (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) a₀N = a₀N
      rw [← map_mul, swap_mul_self, map_one]; rfl
    rw [h2, mul_comm])
  have hu_ne : (uN : M) ≠ 0 := mul_ne_zero ha₀_ne ha₂_ne
  -- Show `uN` is a square in `P₁ ⊔ E_R` via `s = w * τ w / b`!
  have hwN : w ∈ N₁ ⊔ E_R := sup_le_sup_right (sup_le sp₁.hP₀N sp₁.hP₁N) E_R hw
  let wU : ↥(N₁ ⊔ E_R) := ⟨w, hwN⟩
  let w' : ↥(N₁ ⊔ E_R) := τ wU
  have hτ_b : τ ⟨b, le_sup_right (a := N₁) (b := E_R) hb⟩ = ⟨b, le_sup_right (a := N₁) (b := E_R) hb⟩ :=
    (hτ_iff _).mp (le_sup_right (a := P₁) (b := E_R) hb)
  have hw'2 : (w' : M) ^ 2 = (a₂N : M) * b := by
    have hel : wU ^ 2 = ⟨a₀, le_sup_left (a := N₁) (b := E_R) (sp₁.hP₀N ha₀)⟩ *
        ⟨b, le_sup_right (a := N₁) (b := E_R) hb⟩ := Subtype.ext heq
    have h1 := congrArg (fun q => (τ q : M)) hel
    rw [map_pow, map_mul, Subfield.coe_mul, hτ_on_N₁ a₀N, congrArg (Subtype.val : ↥(N₁ ⊔ E_R) → M) hτ_b] at h1
    exact h1
  let s : M := w * (w' : M) / b
  have hs2 : s ^ 2 = (uN : M) := by
    simp only [s, uN, div_pow, mul_pow, heq, hw'2]
    change (a₀ * b) * ((a₂N : M) * b) / b ^ 2 = a₀ * (a₂N : M)
    field_simp [hb_ne]
  have hs_mem : s ∈ P₁ ⊔ E_R := by
    have hsU : s ∈ N₁ ⊔ E_R := (N₁ ⊔ E_R).div_mem ((N₁ ⊔ E_R).mul_mem hwN w'.2) (le_sup_right (a := N₁) (b := E_R) hb)
    have hτw' : τ w' = wU := by
      -- `τ` is an involution since `eqGU.symm (swap 0 1)` has order 2; prove via `(τ w')^2 = w^2` or direct!
      -- Wait: `τ w' = ±wU`, and if `τ w' = -wU`, let's check directly: `uN ∈ P₁ ≤ P₁ ⊔ E_R`, wait!
      -- Better: `τ` has order 2 because `σU^2 = 1`! Let's prove `τ (τ z) = z`? Actually `(τ w')^2 = a₀ * b = wU^2`
      -- Wait: we only need `τ s = s`! If `τ w' = wU` then `τ (w * w' / b) = w' * w / b = s`!
      -- Wait: why didn't we expose `∀ z, τ (τ z) = z` from `residual_cubic_involution`? Easy: `(τ w')^2 = wU^2` alone gives `τ w' = wU` OR `τ w' = -wU` — wait if `τ w' = -wU` then `τ` has order 4, impossible! Even better: let's just check `∀ z, τ (τ z) = z` is NOT needed if we add it, OR check `(τ w')^2 = wU^2`!
      -- Let's prove `τ (τ z) = z` cleanly: actually `τ` fixes `P₁ ⊔ E_R` and `N₁ ⊔ E_R / P₁ ⊔ E_R` has degree 2, wait `hτ_on_N₁` already tells us `τ` acts as `swap 0 2` (order 2) on `N₁` and fixes `E_R`, hence `τ (τ z) = z` on ALL of `N₁ ⊔ E_R`!
      let fix2 : Subfield M :=
        { carrier := {y : M | ∃ hy : y ∈ N₁ ⊔ E_R, τ (τ ⟨y, hy⟩) = ⟨y, hy⟩}
          mul_mem' := by
            rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
            exact ⟨(N₁ ⊔ E_R).mul_mem hx hy, by
              have hm : (⟨x * y, (N₁ ⊔ E_R).mul_mem hx hy⟩ : ↥(N₁ ⊔ E_R)) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
              rw [hm, map_mul, map_mul, hx', hy']⟩
          one_mem' := ⟨(N₁ ⊔ E_R).one_mem, by change τ (τ 1) = 1; rw [map_one, map_one]⟩
          add_mem' := by
            rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
            exact ⟨(N₁ ⊔ E_R).add_mem hx hy, by
              have ha : (⟨x + y, (N₁ ⊔ E_R).add_mem hx hy⟩ : ↥(N₁ ⊔ E_R)) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
              rw [ha, map_add, map_add, hx', hy']⟩
          zero_mem' := ⟨(N₁ ⊔ E_R).zero_mem, by change τ (τ 0) = 0; rw [map_zero, map_zero]⟩
          neg_mem' := by
            rintro x ⟨hx, hx'⟩
            exact ⟨(N₁ ⊔ E_R).neg_mem hx, by
              have hn : (⟨-x, (N₁ ⊔ E_R).neg_mem hx⟩ : ↥(N₁ ⊔ E_R)) = -⟨x, hx⟩ := rfl
              rw [hn, map_neg, map_neg, hx']⟩
          inv_mem' := by
            rintro x ⟨hx, hx'⟩
            exact ⟨(N₁ ⊔ E_R).inv_mem hx, by
              have hi : (⟨x⁻¹, (N₁ ⊔ E_R).inv_mem hx⟩ : ↥(N₁ ⊔ E_R)) = (⟨x, hx⟩ : ↥(N₁ ⊔ E_R))⁻¹ := rfl
              rw [hi, map_inv₀, map_inv₀, hx']⟩ }
      have hN₁_2 : N₁ ≤ fix2 := fun y hy => ⟨le_sup_left (a := N₁) (b := E_R) hy, Subtype.ext (by
        have h1 : τ ⟨y, le_sup_left (a := N₁) (b := E_R) hy⟩ =
            ⟨(ρ₁ (swap 0 2) ⟨y, hy⟩ : M), le_sup_left (a := N₁) (b := E_R) (ρ₁ (swap 0 2) ⟨y, hy⟩).2⟩ :=
          Subtype.ext (hτ_on_N₁ ⟨y, hy⟩)
        rw [h1, hτ_on_N₁]
        have h2 : (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) ⟨y, hy⟩ = ⟨y, hy⟩ := by
          rw [← map_mul, swap_mul_self, map_one]; rfl
        exact congrArg (Subtype.val : ↥N₁ → M) h2)⟩
      have hE_2 : E_R ≤ fix2 := fun y hy => ⟨le_sup_right (a := N₁) (b := E_R) hy, by
        have hfix : τ ⟨y, le_sup_right (a := N₁) (b := E_R) hy⟩ = ⟨y, le_sup_right (a := N₁) (b := E_R) hy⟩ :=
          (hτ_iff _).mp (le_sup_right (a := P₁) (b := E_R) hy)
        rw [hfix, hfix]⟩
      obtain ⟨_, hw''⟩ := (sup_le hN₁_2 hE_2 : N₁ ⊔ E_R ≤ fix2) hwN
      exact hw''
    refine (hτ_iff ⟨s, hsU⟩).mpr (Subtype.ext ?_)
    have hs_el : (⟨s, hsU⟩ : ↥(N₁ ⊔ E_R)) = wU * w' / ⟨b, le_sup_right (a := N₁) (b := E_R) hb⟩ := rfl
    rw [hs_el, map_div₀, map_mul, hτw', hτ_b, mul_comm w' wU]
  obtain ⟨v, hvV, hcase⟩ := hker (uN : M) hu_P₁ hu_ne ⟨s, hs_mem, hs2⟩
  -- Apply `residual_cubic_case_available` inside `↥N₁`!
  let K₁N : Subfield ↥N₁ :=
    { carrier := {z : ↥N₁ | (z : M) ∈ K₁}
      mul_mem' := fun hx hy => K₁.mul_mem hx hy
      one_mem' := K₁.one_mem
      add_mem' := fun hx hy => K₁.add_mem hx hy
      zero_mem' := K₁.zero_mem
      neg_mem' := fun hx => K₁.neg_mem hx
      inv_mem' := fun {x} hx => K₁.inv_mem hx }
  let P₀N : Subfield ↥N₁ :=
    { carrier := {z : ↥N₁ | (z : M) ∈ P₀}
      mul_mem' := fun hx hy => P₀.mul_mem hx hy
      one_mem' := P₀.one_mem
      add_mem' := fun hx hy => P₀.add_mem hx hy
      zero_mem' := P₀.zero_mem
      neg_mem' := fun hx => P₀.neg_mem hx
      inv_mem' := fun {x} hx => P₀.inv_mem hx }
  let P₁N : Subfield ↥N₁ :=
    { carrier := {z : ↥N₁ | (z : M) ∈ P₁}
      mul_mem' := fun hx hy => P₁.mul_mem hx hy
      one_mem' := P₁.one_mem
      add_mem' := fun hx hy => P₁.add_mem hx hy
      zero_mem' := P₁.zero_mem
      neg_mem' := fun hx => P₁.neg_mem hx
      inv_mem' := fun {x} hx => P₁.inv_mem hx }
  let V₁N : Set ↥N₁ := {z : ↥N₁ | (z : M) ∈ V₁}
  have hres := residual_cubic_case_available (K₁ := K₁N) (N₁ := ⊤) (P₀ := P₀N) (P₁ := P₁N)
    le_top le_top (fun z hz => sp₁.hEP₁ hz) ρ₁ (fun _ _ _ => trivial)
    (fun z _ hz => hfixK z hz) (fun z hz => hKfix z hz)
    (fun z _ hz => (hP₀_iff z).mpr hz) (fun z hz => (hP₀_iff z).mp hz)
    (fun z hz => (hP₁_iff z).mp hz)
    (a₀ := a₀N) (δ₂ := ⟨δ₂, sp₁.hP₁N hδ₂⟩) ha₀ (fun h0 => ha₀_ne (congrArg Subtype.val h0))
    V₁N (fun z hz => hV_K z.1 hz) (fun z hz h0 => hV_ne z.1 hz (congrArg Subtype.val h0))
    (fun z hz => hV_inv z.1 hz)
    (by
      refine ⟨⟨v, (sp₁.hEP₀.trans sp₁.hP₀N) (hV_K v hvV)⟩, hvV, ?_⟩
      rcases hcase with ⟨r, hrP₁, _, hr⟩ | ⟨r, hrP₁, _, hr⟩
      · left; exact ⟨⟨r, sp₁.hP₁N hrP₁⟩, hrP₁, Subtype.ext (by change (uN : M) = v * r ^ 2; rw [hr]; ring)⟩
      · right; exact ⟨⟨r, sp₁.hP₁N hrP₁⟩, hrP₁, Subtype.ext (by change (uN : M) = v * δ₂ * r ^ 2; rw [hr]; ring)⟩)
    (fun z hz t ht h0 => hnorm_not_mem ρ₁ hfixK hKfix hP₀_iff hP₁_iff z.1 hz t.1 ht (congrArg Subtype.val h0))
  obtain ⟨c, hcK, hc0, r, hrP₀, har⟩ := hres
  have hc0M : (c : M) ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
  have harM : a₀ = (c : M) * (r : M) ^ 2 := congrArg (Subtype.val : ↥N₁ → M) har
  have hr0M : (r : M) ≠ 0 := fun h0 => ha₀_ne (by rw [harM, h0]; ring)
  exact ⟨(c : M), hcK, hc0M, ⟨(r : M), hrP₀, hr0M, by rw [harM]; ring⟩⟩

/-- If `s : SymSplit K H N m Δ` is disjoint from `E ≥ G ≥ K`, then `N ⊔ G` is disjoint from `E` over `G`. -/
theorem SymSplit.disj_sup_left {K H N G E : Subfield M} {m : ℕ} {Δ : M}
    (s : SymSplit K H N m Δ) (hKG : K ≤ G) (hGE : G ≤ E)
    (hdisj : ∀ z : M, z ∈ N → z ∈ E → z ∈ K) :
    ∀ z : M, z ∈ N ⊔ G → z ∈ E → z ∈ G := by
  classical
  have hdisjG : ∀ y : M, y ∈ N → y ∈ G → y ∈ K := fun y hyN hyG => hdisj y hyN (hGE hyG)
  have sG : SymSplit G (H ⊔ G) (N ⊔ G) m Δ := s.base_change hKG hdisjG
  have sE : SymSplit E (H ⊔ E) (N ⊔ E) m Δ := s.base_change (hKG.trans hGE) hdisj
  let _ : Algebra (↥G) M := RingHom.toAlgebra G.subtype
  let _ : CharZero (↥G) := subfieldCharZero' G
  let NG : IntermediateField (↥G) M := subfieldToIF (sG.hEH.trans sG.hHN)
  obtain ⟨hfinG, hgalG, eqGG, _, _, _, _, _, _, _, _⟩ := sG.exists_galois
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let NE : IntermediateField (↥E) M := subfieldToIF (sE.hEH.trans sE.hHN)
  obtain ⟨hfinE, hgalE, eqGE, _, _, _, _, _, _, _, _⟩ := sE.exists_galois
  let NEG : IntermediateField (↥G) M := subfieldToIF (hGE.trans (sE.hEH.trans sE.hHN))
  have hNG_le : NG ≤ NEG := sup_le_sup_left hGE N
  let resFun : (NE ≃ₐ[↥E] NE) → (NG ≃ₐ[↥G] NG) := fun τ => by
    let τG : NEG ≃ₐ[↥G] NEG :=
      AlgEquiv.ofCommutes
        { toFun := fun y => ⟨(τ ⟨y.1, y.2⟩ : M), (τ ⟨y.1, y.2⟩).2⟩
          invFun := fun y => ⟨(τ.symm ⟨y.1, y.2⟩ : M), (τ.symm ⟨y.1, y.2⟩).2⟩
          left_inv := fun y => Subtype.ext (congrArg (Subtype.val : NE → M) (τ.symm_apply_apply ⟨y.1, y.2⟩))
          right_inv := fun y => Subtype.ext (congrArg (Subtype.val : NE → M) (τ.apply_symm_apply ⟨y.1, y.2⟩))
          map_mul' := fun a b => Subtype.ext (congrArg (Subtype.val : NE → M) (map_mul τ ⟨a.1, a.2⟩ ⟨b.1, b.2⟩))
          map_add' := fun a b => Subtype.ext (congrArg (Subtype.val : NE → M) (map_add τ ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)) }
        (fun r => Subtype.ext (congrArg (Subtype.val : NE → M) (τ.commutes ⟨r.1, hGE r.2⟩)))
    let f : NG →ₐ[↥G] NG :=
      { toFun := fun y => ⟨(τ ⟨y.1, hNG_le y.2⟩ : M),
          normal_subfield_stable (E := ↥G) (N := NG) (NE := NEG) hNG_le τG y.2⟩
        map_one' := Subtype.ext (by change (τ 1 : M) = 1; rw [map_one]; rfl)
        map_mul' := fun a b => Subtype.ext (by
          change (τ (⟨a.1, hNG_le a.2⟩ * ⟨b.1, hNG_le b.2⟩) : M) = _; rw [map_mul]; rfl)
        map_zero' := Subtype.ext (by change (τ 0 : M) = 0; rw [map_zero]; rfl)
        map_add' := fun a b => Subtype.ext (by
          change (τ (⟨a.1, hNG_le a.2⟩ + ⟨b.1, hNG_le b.2⟩) : M) = _; rw [map_add]; rfl)
        commutes' := fun r => Subtype.ext (by
          change (τ ⟨r.1, hNG_le (le_sup_right (a := N) (b := G) r.2)⟩ : M) = r.1
          exact congrArg (Subtype.val : NE → M) (τ.commutes ⟨r.1, hGE r.2⟩)) }
    exact AlgEquiv.ofBijective f ⟨f.injective, f.toLinearMap.surjective_of_injective f.injective⟩
  have hres_inj : Function.Injective resFun := by
    intro τ₁ τ₂ heq
    apply AlgEquiv.ext; intro y
    let eqS : Subfield M :=
      { carrier := {w : M | ∃ hw : w ∈ NE, τ₁ ⟨w, hw⟩ = τ₂ ⟨w, hw⟩}
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          exact ⟨NE.mul_mem ha hb, by
            have hm : (⟨a * b, NE.mul_mem ha hb⟩ : NE) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
            rw [hm, map_mul, map_mul, ha', hb']⟩
        one_mem' := ⟨NE.one_mem, by change τ₁ 1 = τ₂ 1; rw [map_one, map_one]⟩
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          exact ⟨NE.add_mem ha hb, by
            have ha_ : (⟨a + b, NE.add_mem ha hb⟩ : NE) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
            rw [ha_, map_add, map_add, ha', hb']⟩
        zero_mem' := ⟨NE.zero_mem, by change τ₁ 0 = τ₂ 0; rw [map_zero, map_zero]⟩
        neg_mem' := by
          rintro a ⟨ha, ha'⟩
          exact ⟨NE.neg_mem ha, by
            have hn : (⟨-a, NE.neg_mem ha⟩ : NE) = -⟨a, ha⟩ := rfl
            rw [hn, map_neg, map_neg, ha']⟩
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          exact ⟨NE.inv_mem ha, by
            have hi : (⟨a⁻¹, NE.inv_mem ha⟩ : NE) = (⟨a, ha⟩ : NE)⁻¹ := rfl
            rw [hi, map_inv₀, map_inv₀, ha']⟩ }
    have hN_le : N ≤ eqS := fun w hw => ⟨le_sup_left (a := N) (b := E) hw, Subtype.ext (by
      have h1 := congrArg (fun f : NG ≃ₐ[↥G] NG => (f ⟨w, le_sup_left (a := N) (b := G) hw⟩ : M)) heq
      exact h1)⟩
    have hE_le : E ≤ eqS := fun w hw => ⟨le_sup_right (a := N) (b := E) hw,
      (τ₁.commutes ⟨w, hw⟩).trans (τ₂.commutes ⟨w, hw⟩).symm⟩
    obtain ⟨_, hy'⟩ := (sup_le hN_le hE_le : N ⊔ E ≤ eqS) y.2
    exact hy'
  have hcard : Fintype.card (NE ≃ₐ[↥E] NE) = Fintype.card (NG ≃ₐ[↥G] NG) :=
    (Fintype.card_congr eqGE.toEquiv).trans (Fintype.card_congr eqGG.toEquiv).symm
  have hres_surj : Function.Surjective resFun :=
    ((Fintype.bijective_iff_injective_and_card resFun).mpr ⟨hres_inj, hcard⟩).2
  intro z hzNG hzE
  have hbot : (⟨z, hzNG⟩ : NG) ∈ (⊥ : IntermediateField (↥G) NG) := by
    rw [← IsGalois.fixedField_top (F := ↥G) (E := NG), IntermediateField.mem_fixedField_iff]
    intro σ _
    obtain ⟨τ, rfl⟩ := hres_surj σ
    apply Subtype.ext
    change (τ ⟨z, hNG_le hzNG⟩ : M) = z
    exact congrArg (Subtype.val : NE → M) (τ.commutes ⟨z, hzE⟩)
  obtain ⟨g, hg⟩ := IntermediateField.mem_bot.mp hbot
  have h1 : (g : M) = z := congrArg (Subtype.val : NG → M) hg
  exact h1 ▸ g.2

/-- Residual cubic descent, Case 2 (`M` unavailable in `R`, §12.2 lines 3159–3178),
packaged directly on `SymSplitPair K₁ P₀ P₁ N₁ 3 Δ₁` + `SymSplit K₂ P₁ N₂ 3 Δ₂`
with ZERO global automorphisms of `M`! -/
theorem SymSplitPair.residual_cubic_unavailable {K₁ P₀ P₁ N₁ K₂ N₂ : Subfield M} {Δ₁ Δ₂ : M}
    (sp₁ : SymSplitPair K₁ P₀ P₁ N₁ 3 Δ₁)
    (s₂ : SymSplit K₂ P₁ N₂ 3 Δ₂)
    {t r : ℕ} {G E : ℕ → Subfield M}
    (hG0 : G 0 = K₂)
    (hGstep : ∀ k < t, ∃ rk : M, rk ^ 2 ∈ K₂ ∧
      G (k + 1) = (IntermediateField.adjoin (↥(G k)) ({rk} : Set M)).toSubfield)
    (hGpres : ∀ k < t, PreservesSquares (G k) (G k ⊔ P₁))
    (hE0 : E 0 = G t)
    (hEmono : ∀ k < r, E k ≤ E (k + 1))
    (hEsteps : ∀ k < r,
      PreservesSquares ((N₂ ⊔ G t) ⊔ E k) ((N₂ ⊔ G t) ⊔ E (k + 1)) ∨
      ∃ sq ∈ E (k + 1), sq ^ 2 ∈ E k ∧
        (N₂ ⊔ G t) ⊔ E (k + 1) = (IntermediateField.adjoin (↥((N₂ ⊔ G t) ⊔ E k)) ({sq} : Set M)).toSubfield)
    (hdisj₁ : ∀ z : M, z ∈ N₁ → z ∈ P₁ ⊔ E r → z ∈ P₁)
    (hdisj₂ : ∀ z : M, z ∈ N₂ → z ∈ E r → z ∈ K₂)
    {a₀ b w : M} (ha₀ : a₀ ∈ P₀) (ha₀_ne : a₀ ≠ 0)
    (hb : b ∈ E r) (hb_ne : b ≠ 0)
    (hw : w ∈ (P₀ ⊔ P₁) ⊔ E r) (heq : w ^ 2 = a₀ * b)
    (hu_class : ∀ u ∈ P₁, u ≠ 0 → (∃ s ∈ P₁ ⊔ E r, s ^ 2 = u) →
      ∃ β₂ ∈ K₂, β₂ ≠ 0 ∧ (∃ s' ∈ G t, s' ^ 2 = β₂) ∧ SqEq P₁ u β₂)
    (hno_self_transfer : ¬ ∃ c₂ ∈ K₂, c₂ ≠ 0 ∧ SqEq P₁ Δ₁ c₂) :
    ∃ c ∈ K₁, c ≠ 0 ∧ SqEq P₀ a₀ c := by
  obtain ⟨ρ₁, τ, d₁, hfixK₁, hK₁fix, hP₀_iff, hP₁_iff, hd₁0, hd₁2, hd₁_sign, hτ_iff, hτ_on_N₁⟩ :=
    residual_cubic_involution sp₁ hdisj₁
  -- Monotonicity helpers for `G` and `E`
  have hGmono : ∀ k < t, G k ≤ G (k + 1) := by
    intro k hk; obtain ⟨rk, _, hrk⟩ := hGstep k hk; rw [hrk]; exact le_adjoin_sub (G k) rk
  have hG_le : ∀ k ≤ t, G k ≤ G t := by
    have hsub : ∀ j ≤ t, G (t - j) ≤ G t := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 : G (t - (j + 1)) ≤ G (t - (j + 1) + 1) := hGmono (t - (j + 1)) (by omega)
        have h2 : t - (j + 1) + 1 = t - j := by omega
        rw [h2] at h1; exact h1.trans (ih (by omega))
    intro k hk; have := hsub (t - k) (by omega); rwa [Nat.sub_sub_self hk] at this
  have hE_le : ∀ k ≤ r, E k ≤ E r := by
    have hsub : ∀ j ≤ r, E (r - j) ≤ E r := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 : E (r - (j + 1)) ≤ E (r - (j + 1) + 1) := hEmono (r - (j + 1)) (by omega)
        have h2 : r - (j + 1) + 1 = r - j := by omega
        rw [h2] at h1; exact h1.trans (ih (by omega))
    intro k hk; have := hsub (r - k) (by omega); rwa [Nat.sub_sub_self hk] at this
  have hK₂Gt : K₂ ≤ G t := hG0 ▸ hG_le 0 (Nat.zero_le t)
  have hGtEr : G t ≤ E r := hE0 ▸ hE_le 0 (Nat.zero_le r)
  let a₀N : ↥N₁ := ⟨a₀, sp₁.hP₀N ha₀⟩
  let a₂N : ↥N₁ := ρ₁ (swap 0 2) a₀N
  have ha₂_ne : (a₂N : M) ≠ 0 := by
    intro h0
    exact ha₀_ne (congrArg (Subtype.val : ↥N₁ → M)
      ((map_eq_zero_iff (ρ₁ (swap 0 2)) (ρ₁ (swap 0 2)).injective).mp (Subtype.ext h0)))
  let uN : ↥N₁ := a₀N * a₂N
  have hu_P₁ : (uN : M) ∈ P₁ := (hP₁_iff uN).mpr (by
    simp only [uN, map_mul, a₂N]
    have h2 : (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) a₀N = a₀N := by
      rw [← map_mul, swap_mul_self, map_one]; rfl
    change ρ₁ (swap 0 2) a₀N * (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) a₀N = a₀N * ρ₁ (swap 0 2) a₀N
    rw [h2, mul_comm])
  have hu_ne : (uN : M) ≠ 0 := mul_ne_zero ha₀_ne ha₂_ne
  -- If `uN` is already a square in `P₁`, `descent_of_residual_prod_sq` finishes immediately!
  by_cases hu_sq : ∃ z ∈ P₁, (uN : M) = z ^ 2
  · obtain ⟨z, hzP₁, huz⟩ := hu_sq
    let K₁N : Subfield ↥N₁ :=
      { carrier := {y : ↥N₁ | (y : M) ∈ K₁}, mul_mem' := fun hx hy => K₁.mul_mem hx hy,
        one_mem' := K₁.one_mem, add_mem' := fun hx hy => K₁.add_mem hx hy, zero_mem' := K₁.zero_mem,
        neg_mem' := fun hx => K₁.neg_mem hx, inv_mem' := fun {x} hx => K₁.inv_mem hx }
    let P₀N : Subfield ↥N₁ :=
      { carrier := {y : ↥N₁ | (y : M) ∈ P₀}, mul_mem' := fun hx hy => P₀.mul_mem hx hy,
        one_mem' := P₀.one_mem, add_mem' := fun hx hy => P₀.add_mem hx hy, zero_mem' := P₀.zero_mem,
        neg_mem' := fun hx => P₀.neg_mem hx, inv_mem' := fun {x} hx => P₀.inv_mem hx }
    let P₁N : Subfield ↥N₁ :=
      { carrier := {y : ↥N₁ | (y : M) ∈ P₁}, mul_mem' := fun hx hy => P₁.mul_mem hx hy,
        one_mem' := P₁.one_mem, add_mem' := fun hx hy => P₁.add_mem hx hy, zero_mem' := P₁.zero_mem,
        neg_mem' := fun hx => P₁.neg_mem hx, inv_mem' := fun {x} hx => P₁.inv_mem hx }
    obtain ⟨c, hcK, hc0, r, hrP₀, har⟩ := descent_of_residual_prod_sq (K₁ := K₁N) (N₁ := ⊤) (P₀ := P₀N) (P₁ := P₁N)
      le_top le_top ρ₁ (fun _ _ _ => trivial) (fun y _ hy => hfixK₁ y hy) (fun y hy => hK₁fix y hy)
      (fun y _ hy => (hP₀_iff y).mpr hy) (fun y hy => (hP₀_iff y).mp hy) (fun y hy => (hP₁_iff y).mp hy)
      (a₀ := a₀N) (z := ⟨z, sp₁.hP₁N hzP₁⟩) ha₀ (fun h0 => ha₀_ne (congrArg Subtype.val h0)) hzP₁ (Subtype.ext huz)
    have harM : a₀ = (c : M) * (r : M) ^ 2 := congrArg (Subtype.val : ↥N₁ → M) har
    exact ⟨(c : M), hcK, fun h0 => hc0 (Subtype.ext h0),
      ⟨(r : M), hrP₀, fun h0 => ha₀_ne (by rw [harM, h0]; ring), by rw [harM]; ring⟩⟩
  exfalso
  -- Step 1: `a₀ ≠ a₂` (else `a₀ ∈ K₁ ≤ P₁` and `u = a₀^2`)
  have ha₀_ne_a₂ : a₀ ≠ (a₂N : M) := by
    intro h02
    have ha₀_P₁ : a₀ ∈ P₁ := (hP₁_iff a₀N).mpr (Subtype.ext h02.symm)
    exact hu_sq ⟨a₀, ha₀_P₁, by change a₀ * (a₂N : M) = a₀ ^ 2; rw [← h02, sq]⟩
  -- Step 2: `w' = τ w`, `s = w * w' / b ∈ P₁ ⊔ E r` with `s^2 = u`, hence `s ∈ G t ⊔ P₁`!
  have hwN : w ∈ N₁ ⊔ E r := sup_le_sup_right (sup_le sp₁.hP₀N sp₁.hP₁N) (E r) hw
  let wU : ↥(N₁ ⊔ E r) := ⟨w, hwN⟩
  let w' : ↥(N₁ ⊔ E r) := τ wU
  have hτ_inv : ∀ z : ↥(N₁ ⊔ E r), τ (τ z) = z := by
    let fix2 : Subfield M :=
      { carrier := {y : M | ∃ hy : y ∈ N₁ ⊔ E r, τ (τ ⟨y, hy⟩) = ⟨y, hy⟩}
        mul_mem' := by
          rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
          exact ⟨(N₁ ⊔ E r).mul_mem hx hy, by
            have hm : (⟨x * y, (N₁ ⊔ E r).mul_mem hx hy⟩ : ↥(N₁ ⊔ E r)) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
            rw [hm, map_mul, map_mul, hx', hy']⟩
        one_mem' := ⟨(N₁ ⊔ E r).one_mem, by change τ (τ 1) = 1; rw [map_one, map_one]⟩
        add_mem' := by
          rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
          exact ⟨(N₁ ⊔ E r).add_mem hx hy, by
            have ha : (⟨x + y, (N₁ ⊔ E r).add_mem hx hy⟩ : ↥(N₁ ⊔ E r)) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
            rw [ha, map_add, map_add, hx', hy']⟩
        zero_mem' := ⟨(N₁ ⊔ E r).zero_mem, by change τ (τ 0) = 0; rw [map_zero, map_zero]⟩
        neg_mem' := by
          rintro x ⟨hx, hx'⟩
          exact ⟨(N₁ ⊔ E r).neg_mem hx, by
            have hn : (⟨-x, (N₁ ⊔ E r).neg_mem hx⟩ : ↥(N₁ ⊔ E r)) = -⟨x, hx⟩ := rfl
            rw [hn, map_neg, map_neg, hx']⟩
        inv_mem' := by
          rintro x ⟨hx, hx'⟩
          exact ⟨(N₁ ⊔ E r).inv_mem hx, by
            have hi : (⟨x⁻¹, (N₁ ⊔ E r).inv_mem hx⟩ : ↥(N₁ ⊔ E r)) = (⟨x, hx⟩ : ↥(N₁ ⊔ E r))⁻¹ := rfl
            rw [hi, map_inv₀, map_inv₀, hx']⟩ }
    have hN₁_2 : N₁ ≤ fix2 := fun y hy => ⟨le_sup_left (a := N₁) (b := E r) hy, Subtype.ext (by
      have h1 : τ ⟨y, le_sup_left (a := N₁) (b := E r) hy⟩ =
          ⟨(ρ₁ (swap 0 2) ⟨y, hy⟩ : M), le_sup_left (a := N₁) (b := E r) (ρ₁ (swap 0 2) ⟨y, hy⟩).2⟩ :=
        Subtype.ext (hτ_on_N₁ ⟨y, hy⟩)
      rw [h1, hτ_on_N₁]
      have h2 : (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) ⟨y, hy⟩ = ⟨y, hy⟩ := by
        rw [← map_mul, swap_mul_self, map_one]; rfl
      exact congrArg (Subtype.val : ↥N₁ → M) h2)⟩
    have hE_2 : E r ≤ fix2 := fun y hy => ⟨le_sup_right (a := N₁) (b := E r) hy, by
      have hfix := (hτ_iff ⟨y, le_sup_right (a := N₁) (b := E r) hy⟩).mp (le_sup_right (a := P₁) (b := E r) hy)
      rw [hfix, hfix]⟩
    intro z
    obtain ⟨_, hz'⟩ := (sup_le hN₁_2 hE_2 : N₁ ⊔ E r ≤ fix2) z.2
    exact hz'
  have hτ_b : τ ⟨b, le_sup_right (a := N₁) (b := E r) hb⟩ = ⟨b, le_sup_right (a := N₁) (b := E r) hb⟩ :=
    (hτ_iff _).mp (le_sup_right (a := P₁) (b := E r) hb)
  have hw'2 : (w' : M) ^ 2 = (a₂N : M) * b := by
    have hel : wU ^ 2 = ⟨a₀, le_sup_left (a := N₁) (b := E r) (sp₁.hP₀N ha₀)⟩ *
        ⟨b, le_sup_right (a := N₁) (b := E r) hb⟩ := Subtype.ext heq
    have h1 := congrArg (fun q => (τ q : M)) hel
    rw [map_pow, map_mul, Subfield.coe_mul, hτ_on_N₁ a₀N, congrArg (Subtype.val : ↥(N₁ ⊔ E r) → M) hτ_b] at h1
    exact h1
  let s : M := w * (w' : M) / b
  have hs2 : s ^ 2 = (uN : M) := by
    simp only [s, uN, div_pow, mul_pow, heq, hw'2]
    change (a₀ * b) * ((a₂N : M) * b) / b ^ 2 = a₀ * (a₂N : M)
    field_simp [hb_ne]
  have hs_EU : s ∈ P₁ ⊔ E r := by
    have hsU : s ∈ N₁ ⊔ E r := (N₁ ⊔ E r).div_mem ((N₁ ⊔ E r).mul_mem hwN w'.2) (le_sup_right (a := N₁) (b := E r) hb)
    refine (hτ_iff ⟨s, hsU⟩).mpr (Subtype.ext ?_)
    have hs_el : (⟨s, hsU⟩ : ↥(N₁ ⊔ E r)) = wU * w' / ⟨b, le_sup_right (a := N₁) (b := E r) hb⟩ := rfl
    rw [hs_el, map_div₀, map_mul, hτ_inv wU, hτ_b, mul_comm w' wU]
  obtain ⟨β₂, hβ₂K₂, hβ₂_ne, ⟨s', hs'K', hs'2⟩, ⟨ru, hruP₁, _, huru⟩⟩ :=
    hu_class (uN : M) hu_P₁ hu_ne ⟨s, hs_EU, hs2⟩
  have hs'_notK₂ : s' ∉ K₂ := fun hs'K₂ => hu_sq ⟨ru * s', P₁.mul_mem hruP₁ (s₂.hEH hs'K₂), by
    rw [mul_pow, hs'2]; exact huru⟩
  have hs_pm : s = s' * ru ∨ s = -(s' * ru) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs2, mul_pow, hs'2, mul_comm β₂]; exact huru)
  have hs_mem : s ∈ G t ⊔ P₁ := by
    rcases hs_pm with h | h
    · rw [h]; exact (G t ⊔ P₁).mul_mem (mem_sup_l hs'K') (mem_sup_r hruP₁)
    · rw [h]; exact (G t ⊔ P₁).neg_mem ((G t ⊔ P₁).mul_mem (mem_sup_l hs'K') (mem_sup_r hruP₁))
  -- Step 3: `T₀ = a₀ + a₂ + 2 * s ∈ P₁ ⊔ G t`, `T₀ ≠ 0`, `(w + w')^2 = T₀ * b`, `w + w' ∈ P₁ ⊔ E r`
  have htrP₁ : a₀ + (a₂N : M) ∈ P₁ := (hP₁_iff (a₀N + a₂N)).mpr (by
    rw [map_add]
    have h2 : (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) a₀N = a₀N := by
      rw [← map_mul, swap_mul_self, map_one]; rfl
    change ρ₁ (swap 0 2) a₀N + (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) a₀N = a₀N + ρ₁ (swap 0 2) a₀N
    rw [h2, add_comm])
  let T₀ : M := a₀ + (a₂N : M) + 2 * s
  have h2_mem : (2 : M) ∈ P₁ ⊔ G t := by
    simpa only [one_add_one_eq_two] using (P₁ ⊔ G t).add_mem (P₁ ⊔ G t).one_mem (P₁ ⊔ G t).one_mem
  have hT₀_mem : T₀ ∈ P₁ ⊔ G t :=
    (P₁ ⊔ G t).add_mem (mem_sup_l htrP₁) ((P₁ ⊔ G t).mul_mem h2_mem (sup_comm (G t) P₁ ▸ hs_mem))
  have hT₀_ne : T₀ ≠ 0 := by
    intro h0
    have h1 : (a₀ + (a₂N : M)) ^ 2 = (2 * s) ^ 2 := by
      have : a₀ + (a₂N : M) = -(2 * s) := by linear_combination h0
      rw [this]; ring
    rw [mul_pow, hs2] at h1
    have h2 : (a₀ - (a₂N : M)) ^ 2 = 0 := by
      have hu_val : (uN : M) = a₀ * (a₂N : M) := rfl
      rw [hu_val] at h1
      linear_combination h1
    exact ha₀_ne_a₂ (sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa [sq] using h2)))
  have hww'_sq : (w + (w' : M)) ^ 2 = T₀ * b := by
    have hww' : w * (w' : M) = s * b := by simp only [s]; field_simp [hb_ne]
    calc (w + (w' : M)) ^ 2 = w ^ 2 + (w' : M) ^ 2 + 2 * (w * (w' : M)) := by ring
      _ = a₀ * b + (a₂N : M) * b + 2 * (s * b) := by rw [heq, hw'2, hww']
      _ = T₀ * b := by simp only [T₀]; ring
  have hww'_EU : w + (w' : M) ∈ P₁ ⊔ E r := (hτ_iff (wU + w')).mpr (by
    rw [map_add, hτ_inv wU, add_comm])
  -- Step 4: First one-sheet descent on `(w + w')^2 = T₀ * b` via `s₂.base_change` over `G t` along `E`!
  have hdisj_Gt : ∀ z : M, z ∈ N₂ → z ∈ G t → z ∈ K₂ := fun z hzN hzGt => hdisj₂ z hzN (hGtEr hzGt)
  have s₂Gt : SymSplit (G t) (P₁ ⊔ G t) (N₂ ⊔ G t) 3 Δ₂ := s₂.base_change hK₂Gt hdisj_Gt
  have hdisj_NGt : ∀ z : M, z ∈ N₂ ⊔ G t → z ∈ E r → z ∈ G t :=
    s₂.disj_sup_left hK₂Gt hGtEr hdisj₂
  have hww'_sup : w + (w' : M) ∈ (P₁ ⊔ G t) ⊔ E r := by
    rw [sup_assoc, sup_eq_right.mpr hGtEr]; exact hww'_EU
  obtain ⟨c₁, hc₁K', hc₁_ne, ⟨t₁, ht₁_mem, _, hT₀_eq'⟩, _⟩ :=
    s₂Gt.one_sheet_tower le_rfl hE0 hEmono hdisj_NGt hEsteps hT₀_mem hT₀_ne hb hb_ne hww'_sup hww'_sq
  have hT₀_eq : T₀ = c₁ * t₁ ^ 2 := by rw [hT₀_eq']; ring
  -- Step 5: Multiquadratic sign-flip `γ` on `G t ⊔ P₁` negating `s'` (hence `s`)
  obtain ⟨γ, hγP₁, hγK', hγs'⟩ :=
    multiquadratic_exists_sign_flip s₂.hEH hG0 hGstep hGpres hs'K' (hs'2.symm ▸ hβ₂K₂) hs'_notK₂
  have hγs : (γ ⟨s, hs_mem⟩ : M) = -s := by
    rcases hs_pm with h | h
    · have hel : (⟨s, hs_mem⟩ : ↥(G t ⊔ P₁)) = ⟨s', mem_sup_l hs'K'⟩ * ⟨ru, mem_sup_r hruP₁⟩ := Subtype.ext h
      rw [hel, map_mul, Subfield.coe_mul, hγs',
        congrArg Subtype.val (hγP₁ ⟨ru, mem_sup_r hruP₁⟩ hruP₁), h]; ring
    · have hel : (⟨s, hs_mem⟩ : ↥(G t ⊔ P₁)) = -(⟨s', mem_sup_l hs'K'⟩ * ⟨ru, mem_sup_r hruP₁⟩) := Subtype.ext h
      rw [hel, map_neg, map_mul, Subfield.coe_neg, Subfield.coe_mul, hγs',
        congrArg Subtype.val (hγP₁ ⟨ru, mem_sup_r hruP₁⟩ hruP₁), h]; ring
  have hT₀_mem' : T₀ ∈ G t ⊔ P₁ := sup_comm P₁ (G t) ▸ hT₀_mem
  have ht₁_mem' : t₁ ∈ G t ⊔ P₁ := sup_comm P₁ (G t) ▸ ht₁_mem
  have hγT₀ : (γ ⟨T₀, hT₀_mem'⟩ : M) = a₀ + (a₂N : M) - 2 * s := by
    have h2_mem' : (2 : M) ∈ G t ⊔ P₁ := sup_comm P₁ (G t) ▸ h2_mem
    have hT₀_el : (⟨T₀, hT₀_mem'⟩ : ↥(G t ⊔ P₁)) =
        ⟨a₀ + (a₂N : M), mem_sup_r htrP₁⟩ + ⟨2, h2_mem'⟩ * ⟨s, hs_mem⟩ := Subtype.ext rfl
    have hγ2 : (γ ⟨2, h2_mem'⟩ : M) = 2 := by
      have h1 : (⟨2, h2_mem'⟩ : ↥(G t ⊔ P₁)) = 1 + 1 := Subtype.ext (by change (2 : M) = 1 + 1; ring)
      rw [h1, map_add, map_one]; change (1 : M) + 1 = 2; ring
    rw [hT₀_el, map_add, map_mul, Subfield.coe_add, Subfield.coe_mul,
      congrArg Subtype.val (hγP₁ ⟨a₀ + (a₂N : M), mem_sup_r htrP₁⟩ htrP₁), hγ2, hγs]; ring
  let c₁' : M := γ ⟨c₁, mem_sup_l hc₁K'⟩
  let t₁' : M := γ ⟨t₁, ht₁_mem'⟩
  have hc₁'_K' : c₁' ∈ G t := hγK' ⟨c₁, mem_sup_l hc₁K'⟩ hc₁K'
  have ht₁'_mem : t₁' ∈ P₁ ⊔ G t := sup_comm (G t) P₁ ▸ (γ ⟨t₁, ht₁_mem'⟩).2
  have hγ_rel : a₀ + (a₂N : M) - 2 * s = c₁' * t₁' ^ 2 := by
    have hel : (⟨T₀, hT₀_mem'⟩ : ↥(G t ⊔ P₁)) =
        ⟨c₁, mem_sup_l hc₁K'⟩ * (⟨t₁, ht₁_mem'⟩ * ⟨t₁, ht₁_mem'⟩) := Subtype.ext (by simpa [sq] using hT₀_eq)
    have h1 := congrArg (fun z => (γ z : M)) hel
    rw [hγT₀, map_mul, map_mul, Subfield.coe_mul, Subfield.coe_mul] at h1
    simpa [sq] using h1
  -- Step 6: `T₀ * γ(T₀) = (a₀ - a₂)^2 = Δ₁ * q^2` with `q = (a₀ - a₂) / d₁ ∈ P₁ˣ`
  have hprod_eq : (a₀ - (a₂N : M)) ^ 2 = (c₁ * c₁') * (t₁ * t₁') ^ 2 := by
    have h1 : T₀ * (a₀ + (a₂N : M) - 2 * s) = (a₀ - (a₂N : M)) ^ 2 := by
      simp only [T₀]
      have : (a₀ + (a₂N : M) + 2 * s) * (a₀ + (a₂N : M) - 2 * s) = (a₀ + (a₂N : M)) ^ 2 - 4 * s ^ 2 := by ring
      rw [this, hs2]; change (a₀ + (a₂N : M)) ^ 2 - 4 * (a₀ * (a₂N : M)) = (a₀ - (a₂N : M)) ^ 2; ring
    rw [← h1, hT₀_eq, hγ_rel]; ring
  let qN : ↥N₁ := (a₀N - a₂N) / d₁
  have hqP₁ : (qN : M) ∈ P₁ := (hP₁_iff qN).mpr (by
    simp only [qN, map_div₀, map_sub, hd₁_sign]
    have h2 : (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) a₀N = a₀N := by
      rw [← map_mul, swap_mul_self, map_one]; rfl
    change (ρ₁ (swap 0 2) a₀N - (ρ₁ (swap 0 2) * ρ₁ (swap 0 2)) a₀N) / -d₁ = (a₀N - a₂N) / d₁
    rw [h2]
    have hd₁N_ne : d₁ ≠ 0 := fun h0 => hd₁0 (congrArg Subtype.val h0)
    field_simp [hd₁N_ne]; ring)
  have hq_ne : (qN : M) ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha₀_ne_a₂) hd₁0
  have hc₁c₁'_ne : c₁ * c₁' ≠ 0 := fun h0 =>
    pow_ne_zero 2 (sub_ne_zero.mpr ha₀_ne_a₂) (by rw [hprod_eq, h0, zero_mul])
  have hΔ_sq : ((t₁ * t₁') / (qN : M)) ^ 2 = Δ₁ * (c₁ * c₁')⁻¹ := by
    have hq2 : (a₀ - (a₂N : M)) ^ 2 = Δ₁ * (qN : M) ^ 2 := by
      change (a₀ - (a₂N : M)) ^ 2 = Δ₁ * ((a₀ - (a₂N : M)) / (d₁ : M)) ^ 2
      rw [div_pow, hd₁2]; field_simp [sp₁.hΔ0]
    rw [div_pow, eq_mul_inv_iff_mul_eq₀ hc₁c₁'_ne, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hq_ne)]
    linear_combination -hprod_eq + hq2
  -- Step 7: Second one-sheet descent on `((t₁ * t₁') / q)^2 = Δ₁ * (c₁ * c₁')⁻¹` via `s₂.one_sheet_tower` along `G`!
  have hGsteps_tower : ∀ k < t,
      PreservesSquares (N₂ ⊔ G k) (N₂ ⊔ G (k + 1)) ∨
      ∃ sq ∈ G (k + 1), sq ^ 2 ∈ G k ∧
        N₂ ⊔ G (k + 1) = (IntermediateField.adjoin (↥(N₂ ⊔ G k)) ({sq} : Set M)).toSubfield := by
    intro k hk
    obtain ⟨rk, hrk2, hrk_eq⟩ := hGstep k hk
    right
    have hrk_mem : rk ∈ G (k + 1) :=
      hrk_eq ▸ IntermediateField.subset_adjoin (↥(G k)) ({rk} : Set M) (Set.mem_singleton rk)
    have hK₂Gk : K₂ ≤ G k := by
      have hsub : ∀ j ≤ k, G 0 ≤ G j := by
        intro j; induction j with
        | zero => intro _; exact le_rfl
        | succ j ih => intro hj; exact (ih (by omega)).trans (hGmono j (by omega))
      exact hG0 ▸ hsub k le_rfl
    refine ⟨rk, hrk_mem, hK₂Gk hrk2, ?_⟩
    rw [hrk_eq, sup_comm N₂, adjoin_sup_eq_sup_adjoin, sup_comm (G k) N₂]
  have hw₁_mem : (t₁ * t₁') / (qN : M) ∈ P₁ ⊔ G t :=
    (P₁ ⊔ G t).div_mem ((P₁ ⊔ G t).mul_mem ht₁_mem ht₁'_mem) (mem_sup_l hqP₁)
  obtain ⟨c₂, hc₂K₂, hc₂_ne, hsq_Δ₁, _⟩ :=
    s₂.one_sheet_tower le_rfl hG0 hGmono hdisj_Gt hGsteps_tower
      (sp₁.hEP₁ sp₁.hΔE) sp₁.hΔ0 ((G t).inv_mem ((G t).mul_mem hc₁K' hc₁'_K'))
      (inv_ne_zero hc₁c₁'_ne) hw₁_mem hΔ_sq
  exact hno_self_transfer ⟨c₂, hc₂K₂, hc₂_ne, hsq_Δ₁⟩

end SymSplitPairDescent

end Ivrii.Formal
