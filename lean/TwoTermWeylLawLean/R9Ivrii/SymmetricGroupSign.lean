module
public import TwoTermWeylLawLean.R9Ivrii.OneSheetDescent
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.FieldTheory.Galois.Basic

/-! ## Normal subgroups and unique quadratic quotient of symmetric groups (§12.1, §12.3)

Proves:
1. For every `m ≥ 2` and every proper normal subgroup `N ⊴ Perm (Fin m)` (`N ≠ ⊤`),
   `N ≤ alternatingGroup (Fin m)`.
2. Consequently, `alternatingGroup (Fin m)` is the UNIQUE subgroup of index 2 of `Perm (Fin m)`,
   and any common nontrivial quotient of `Perm (Fin m₁)` and `Perm (Fin m₂)` yields a common
   quadratic quotient factoring through the sign character.
3. Galois-theoretic corollary: two `S_{m₁}` / `S_{m₂}`-Galois extensions over a base field `E`
   with distinct discriminant square classes in `E^*/E^{*2}` have trivial intersection `E`,
   hence are linearly disjoint over `E`. -/

@[expose] public section
noncomputable section
open Equiv
namespace Ivrii.Formal

section SymNormalSubgroups

/-- For `m ≥ 3`, the symmetric group `Perm (Fin m)` has trivial center. -/
theorem perm_center_trivial {m : ℕ} (hm : 3 ≤ m) {σ : Perm (Fin m)}
    (hcomm : ∀ τ : Perm (Fin m), σ * τ = τ * σ) : σ = 1 := by
  by_contra hne
  have hex : ∃ x : Fin m, σ x ≠ x := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨z, hzx, hzσx⟩ := exists_third hm (i := x) (j := σ x)
  let τ := swap (σ x) z
  have h1 := congrArg (fun f : Perm (Fin m) => f x) (hcomm τ)
  simp only [Perm.mul_apply, τ] at h1
  rw [swap_apply_of_ne_of_ne hx.symm hzx.symm, swap_apply_left] at h1
  exact hzσx h1.symm

/-- If a subgroup `N` of `Perm (Fin m)` contains `alternatingGroup (Fin m)` and an odd
permutation, then `N = ⊤`. -/
theorem subgroup_eq_top_of_alternating_le_and_odd {m : ℕ} {N : Subgroup (Perm (Fin m))}
    (hA : alternatingGroup (Fin m) ≤ N) {σ : Perm (Fin m)} (hσN : σ ∈ N)
    (hodd : Perm.sign σ = -1) : N = ⊤ := by
  rw [eq_top_iff]
  intro τ _
  rcases Int.units_eq_one_or (Perm.sign τ) with hτ | hτ
  · exact hA (Perm.mem_alternatingGroup.mpr hτ)
  · have heven : σ⁻¹ * τ ∈ alternatingGroup (Fin m) := by
      rw [Perm.mem_alternatingGroup, map_mul, map_inv, hodd, hτ]
      decide
    have hmul := N.mul_mem hσN (hA heven)
    simpa [mul_inv_cancel_left] using hmul

private theorem fin2_odd_eq_swap (σ : Perm (Fin 2)) (h : Perm.sign σ = -1) :
    σ = swap 0 1 := by revert σ h; decide

private theorem fin2_cases (τ : Perm (Fin 2)) : τ = 1 ∨ τ = swap 0 1 := by
  revert τ; decide

private theorem normal_eq_top_of_odd_two {N : Subgroup (Perm (Fin 2))}
    {σ : Perm (Fin 2)} (hσN : σ ∈ N) (hodd : Perm.sign σ = -1) : N = ⊤ := by
  have hσ : σ = swap 0 1 := fin2_odd_eq_swap σ hodd
  rw [eq_top_iff]
  intro τ _
  rcases fin2_cases τ with rfl | rfl
  · exact N.one_mem
  · exact hσ ▸ hσN

private theorem fin3_odd_is_swap (σ : Perm (Fin 3)) (h : Perm.sign σ = -1) :
    ∃ a b : Fin 3, a ≠ b ∧ σ = swap a b := by revert σ h; decide

private theorem normal_eq_top_of_odd_three {N : Subgroup (Perm (Fin 3))} [N.Normal]
    {σ : Perm (Fin 3)} (hσN : σ ∈ N) (hodd : Perm.sign σ = -1) : N = ⊤ := by
  obtain ⟨a, b, hab, rfl⟩ := fin3_odd_is_swap σ hodd
  have hall_swaps : ∀ x y : Fin 3, x ≠ y → swap x y ∈ N := by
    intro x y hxy
    obtain ⟨τ, hτ⟩ := isConj_iff.mp (Perm.isConj_swap hab hxy)
    rw [← hτ]
    exact Subgroup.Normal.conj_mem _ hσN τ
  rw [eq_top_iff]
  intro g _
  induction g using Perm.swap_induction_on with
  | one => exact N.one_mem
  | swap_mul f x y hxy ih => exact N.mul_mem (hall_swaps x y hxy) (ih trivial)

private theorem fin4_mem_of_ne_four {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (t : Fin 4) : t = a ∨ t = b ∨ t = c ∨ t = d := by
  have h4 : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hab, hac, had, hbc, hbd, hcd]
  have hmem : t ∈ ({a, b, c, d} : Finset (Fin 4)) :=
    (Finset.eq_univ_of_card _ (h4.trans (Fintype.card_fin 4).symm)).symm ▸ Finset.mem_univ t
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private theorem isConj_three_cycle_fin4 {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsConj (swap (0 : Fin 4) 1 * swap 1 2) (swap a b * swap b c) := by
  have hex : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    have hcard : ({a, b, c} : Finset (Fin 4)).card < Fintype.card (Fin 4) := by
      rw [Fintype.card_fin]
      exact (Finset.card_insert_le _ _).trans_lt ((Nat.add_le_add_right Finset.card_le_two 1).trans_lt (by omega))
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
  obtain ⟨d, hda, hdb, hdc⟩ := hex
  let f : Fin 4 → Fin 4 := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij hab | exact absurd hij hac | exact absurd hij hda.symm
                    | exact absurd hij hab.symm | exact absurd hij hbc | exact absurd hij hdb.symm
                    | exact absurd hij hac.symm | exact absurd hij hbc.symm | exact absurd hij hdc.symm
                    | exact absurd hij hda | exact absurd hij hdb | exact absurd hij hdc
  let τ : Perm (Fin 4) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
  rw [isConj_iff]
  refine ⟨τ, ?_⟩
  ext x
  have hτ0 : τ 0 = a := rfl
  have hτ1 : τ 1 = b := rfl
  have hτ2 : τ 2 = c := rfl
  have hτ3 : τ 3 = d := rfl
  have hx : x = a ∨ x = b ∨ x = c ∨ x = d := by
    obtain ⟨i, rfl⟩ := τ.surjective x
    fin_cases i
    · exact Or.inl hτ0.symm
    · exact Or.inr (Or.inl hτ1.symm)
    · exact Or.inr (Or.inr (Or.inl hτ2.symm))
    · exact Or.inr (Or.inr (Or.inr hτ3.symm))
  rcases hx with rfl | rfl | rfl | rfl
  · simp [← hτ0, ← hτ1, ← hτ2, swap_apply_of_ne_of_ne]
  · simp [← hτ0, ← hτ1, ← hτ2, swap_apply_of_ne_of_ne]
  · simp [← hτ0, ← hτ1, ← hτ2]
  · simp [← hτ3, ← hτ0, ← hτ1, ← hτ2, swap_apply_of_ne_of_ne]

private theorem normal_eq_top_of_odd_four {N : Subgroup (Perm (Fin 4))} [hN : N.Normal]
    {σ : Perm (Fin 4)} (hσN : σ ∈ N) (hodd : Perm.sign σ = -1) : N = ⊤ := by
  -- Either `σ` is a swap (when it has a fixed point), or `σ` is a 4-cycle whose commutator
  -- with a swap is a 3-cycle!
  have h3_in_N : swap (0 : Fin 4) 1 * swap 1 2 ∈ N := by
    by_cases hfix : ∃ a : Fin 4, σ a = a
    · -- `σ` fixes `a`, so `σ` is a swap `swap x y`, hence ALL swaps are in `N`!
      obtain ⟨a, ha⟩ := hfix
      have hne1 : σ ≠ 1 := fun h1 => by rw [h1, map_one] at hodd; exact absurd hodd (by decide)
      have hmove : ∃ x : Fin 4, σ x ≠ x := by
        by_contra hall; push Not at hall; exact hne1 (Equiv.ext hall)
      obtain ⟨x, hx⟩ := hmove
      have hxa : x ≠ a := fun h => hx (h ▸ ha)
      have hσxa : σ x ≠ a := fun h => hxa (σ.injective (h.trans ha.symm))
      have hinv : σ (σ x) = x := by
        by_contra hne
        -- Then `a, x, σ x, σ (σ x)` are all 4 distinct elements, making `σ` a 3-cycle (even!)
        let y := σ x
        let z := σ y
        have hza : z ≠ a := fun h => hσxa (σ.injective (h.trans ha.symm))
        have hzy : z ≠ y := fun h => hx (σ.injective h)
        have hσz : σ z = x := by
          have h1 : σ z ≠ a := fun h => hza (σ.injective (h.trans ha.symm))
          have h2 : σ z ≠ y := fun h => hne (σ.injective h)
          have h3 : σ z ≠ z := fun h => hzy (σ.injective h)
          have hmem := fin4_mem_of_ne_four hxa.symm hσxa.symm hza.symm hx.symm (Ne.symm hne) hzy.symm (σ z)
          tauto
        have hσeq : σ = swap x y * swap y z := by
          apply Equiv.ext
          intro t
          have ht := fin4_mem_of_ne_four hxa.symm hσxa.symm hza.symm hx.symm (Ne.symm hne) hzy.symm t
          rcases ht with rfl | rfl | rfl | rfl
          · rw [ha, Perm.mul_apply, swap_apply_of_ne_of_ne hσxa.symm hza.symm,
              swap_apply_of_ne_of_ne hxa.symm hσxa.symm]
          · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hx.symm (Ne.symm hne), swap_apply_left]
          · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hne hzy]
          · rw [hσz, Perm.mul_apply, swap_apply_right, swap_apply_right]
        rw [hσeq, map_mul, Perm.sign_swap hx.symm, Perm.sign_swap hzy.symm] at hodd
        exact absurd hodd (by decide)
      -- Now check `σ` fixes the 4th element `w` too (else `σ = swap x y * swap w (σ w)` is even!)
      have hσ_swap : σ = swap x (σ x) := by
        ext t
        by_cases htx : t = x
        · subst htx; simp
        · by_cases htσ : t = σ x
          · subst htσ; simp [hinv]
          · by_cases hta : t = a
            · subst hta; simp [ha, swap_apply_of_ne_of_ne, hxa.symm, hσxa.symm]
            · -- `t` is the unique 4th element, so `σ t` cannot be `a, x, σ x` -> `σ t = t`!
              have h1 : σ t ≠ a := fun h => hta (σ.injective (h.trans ha.symm))
              have h2 : σ t ≠ x := fun h => htσ (σ.injective (h.trans hinv.symm))
              have h3 : σ t ≠ σ x := fun h => htx (σ.injective h)
              have hfixt : σ t = t := by
                have hmem := fin4_mem_of_ne_four hxa.symm hσxa.symm (Ne.symm hta) hx.symm (Ne.symm htx) (Ne.symm htσ) (σ t)
                tauto
              rw [hfixt, swap_apply_of_ne_of_ne htx htσ]
      have hsw01 : swap (0 : Fin 4) 1 ∈ N := by
        obtain ⟨τ, hτ⟩ := isConj_iff.mp (Perm.isConj_swap hx.symm (by decide : (0 : Fin 4) ≠ 1))
        rw [← hτ, ← hσ_swap]; exact hN.conj_mem _ hσN τ
      have hsw12 : swap (1 : Fin 4) 2 ∈ N := by
        obtain ⟨τ, hτ⟩ := isConj_iff.mp (Perm.isConj_swap hx.symm (by decide : (1 : Fin 4) ≠ 2))
        rw [← hτ, ← hσ_swap]; exact hN.conj_mem _ hσN τ
      exact N.mul_mem hsw01 hsw12
    · -- `σ` has NO fixed point: must be a 4-cycle `(0, y, z, w)`!
      push Not at hfix
      let y := σ 0
      let z := σ y
      let w := σ z
      have hy0 : y ≠ 0 := hfix 0
      have hzy : z ≠ y := hfix y
      have hz0 : z ≠ 0 := by
        intro h0
        -- Then `σ` swaps `0 ↔ y` and swaps the remaining two elements `u ↔ v`, so `sign σ = 1`!
        have hCard : ({0, y} : Finset (Fin 4)).card < Fintype.card (Fin 4) := by
          rw [Fintype.card_fin]; exact Finset.card_le_two.trans_lt (by omega)
        obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        have hu0 : u ≠ 0 := hu.1
        have huy : u ≠ y := hu.2
        let v := σ u
        have hvu : v ≠ u := hfix u
        have hv0 : v ≠ 0 := fun h => huy (σ.injective (h.trans h0.symm))
        have hvy : v ≠ y := fun h => hu0 (σ.injective h)
        have hσv : σ v = u := by
          have h1 : σ v ≠ 0 := fun h => hvy (σ.injective (h.trans h0.symm))
          have h2 : σ v ≠ y := fun h => hv0 (σ.injective h)
          have h3 : σ v ≠ v := hfix v
          have hmem := fin4_mem_of_ne_four hy0.symm hu0.symm hv0.symm huy.symm hvy.symm hvu.symm (σ v)
          tauto
        have hσeq : σ = swap 0 y * swap u v := by
          apply Equiv.ext
          intro t
          have ht := fin4_mem_of_ne_four hy0.symm hu0.symm hv0.symm huy.symm hvy.symm hvu.symm t
          rcases ht with rfl | rfl | rfl | rfl
          · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hu0.symm hv0.symm, swap_apply_left]
          · rw [Perm.mul_apply, swap_apply_of_ne_of_ne huy.symm hvy.symm, swap_apply_right]; exact h0
          · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hv0 hvy]
          · rw [hσv, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hu0 huy]
        rw [hσeq, map_mul, Perm.sign_swap hy0.symm, Perm.sign_swap hvu.symm] at hodd
        exact absurd hodd (by decide)
      have hw0 : w ≠ 0 := by
        intro hw0'
        have hCard : ({0, y, z} : Finset (Fin 4)).card < Fintype.card (Fin 4) := by
          rw [Fintype.card_fin]
          exact (Finset.card_insert_le _ _).trans_lt
            ((Nat.add_le_add_right Finset.card_le_two 1).trans_lt (by omega))
        obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        have ht0 : t ≠ 0 := ht.1
        have hty : t ≠ y := ht.2.1
        have htz : t ≠ z := ht.2.2
        have h1 : σ t ≠ 0 := fun h => htz (σ.injective (h.trans hw0'.symm))
        have h2 : σ t ≠ y := fun h => ht0 (σ.injective h)
        have h3 : σ t ≠ z := fun h => hty (σ.injective h)
        have hmem := fin4_mem_of_ne_four hy0.symm hz0.symm ht0.symm hzy.symm hty.symm htz.symm (σ t)
        exact hfix t (by tauto)
      have hwy : w ≠ y := fun h => hz0 (σ.injective h)
      have hwz : w ≠ z := hfix z
      have hσw : σ w = 0 := by
        have hmem := fin4_mem_of_ne_four hy0.symm hz0.symm hw0.symm hzy.symm hwy.symm hwz.symm (σ w)
        have h1 : σ w ≠ y := fun h => hw0 (σ.injective h)
        have h2 : σ w ≠ z := fun h => hwy (σ.injective h)
        have h3 : σ w ≠ w := hfix w
        tauto
      -- Now `σ⁻¹ * (swap z w * σ * (swap z w)⁻¹) = swap y z * swap z w`!
      let c := σ⁻¹ * (swap z w * σ * (swap z w)⁻¹)
      have hcN : c ∈ N := N.mul_mem (N.inv_mem hσN) (hN.conj_mem _ hσN (swap z w))
      have hswi : (swap z w)⁻¹ = swap z w := Equiv.ext fun i => Equiv.symm_swap z w ▸ rfl
      have hceq : c = swap y z * swap z w := by
        apply Equiv.ext
        intro t
        have ht := fin4_mem_of_ne_four hy0.symm hz0.symm hw0.symm hzy.symm hwy.symm hwz.symm t
        have hσi_y : σ⁻¹ y = 0 := σ.symm_apply_apply 0
        have hσi_z : σ⁻¹ z = y := σ.symm_apply_apply y
        have hσi_w : σ⁻¹ w = z := σ.symm_apply_apply z
        have hσi_0 : σ⁻¹ 0 = w := by rw [← hσw]; exact σ.symm_apply_apply w
        rcases ht with rfl | rfl | rfl | rfl
        · simp only [c, Perm.mul_apply, hswi]
          rw [swap_apply_of_ne_of_ne hz0.symm hw0.symm]
          change σ⁻¹ (swap z w y) = (swap y z) 0
          rw [swap_apply_of_ne_of_ne hzy.symm hwy.symm, hσi_y,
            swap_apply_of_ne_of_ne hy0.symm hz0.symm]
        · simp only [c, Perm.mul_apply, hswi]
          rw [swap_apply_of_ne_of_ne hzy.symm hwy.symm]
          change σ⁻¹ (swap z w z) = (swap y z) y
          rw [swap_apply_left, hσi_w, swap_apply_left]
        · simp only [c, Perm.mul_apply, hswi]
          rw [swap_apply_left, hσw, swap_apply_of_ne_of_ne hz0.symm hw0.symm, hσi_0,
            swap_apply_of_ne_of_ne hwy hwz]
        · simp only [c, Perm.mul_apply, hswi]
          rw [swap_apply_right]
          change σ⁻¹ (swap z w w) = (swap y z) z
          rw [swap_apply_right, hσi_z, swap_apply_right]
      obtain ⟨τ, hτ⟩ := isConj_iff.mp (isConj_three_cycle_fin4 hzy.symm hwy.symm hwz.symm)
      have hinvτ : τ⁻¹ * (swap y z * swap z w) * (τ⁻¹)⁻¹ = swap 0 1 * swap 1 2 := by
        rw [← hτ]; group
      rw [← hinvτ, ← hceq]
      exact hN.conj_mem _ hcN τ⁻¹
  -- Every 3-cycle is in `N`, and `A_4` is generated by 3-cycles (`swap a b * swap b c`), hence `A_4 ≤ N`!
  have h3all : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → swap a b * swap b c ∈ N := by
    intro a b c hab hac hbc
    obtain ⟨τ, hτ⟩ := isConj_iff.mp (isConj_three_cycle_fin4 hab hac hbc)
    rw [← hτ]; exact hN.conj_mem _ h3_in_N τ
  -- Notice every even permutation of `Fin 4` is a product of 3-cycles (or check `swap a b * swap c d = (swap a b * swap b c) * (swap b c * swap c d)`!):
  have hA : alternatingGroup (Fin 4) ≤ N := by
    -- In fact `swap x y * swap u v ∈ N` for ANY two swaps `x ≠ y, u ≠ v`!
    have hpair : ∀ x y u v : Fin 4, x ≠ y → u ≠ v → swap x y * swap u v ∈ N := by
      intro x y u v hxy huv
      by_cases hxu : x = u
      · subst hxu
        by_cases hyv : y = v
        · subst hyv; simp [N.one_mem]
        · rw [swap_comm x y]; exact h3all y x v hxy.symm hyv huv
      · by_cases hyv : y = v
        · subst hyv; rw [swap_comm u y]; exact h3all x y u hxy hxu huv.symm
        · by_cases hxv : x = v
          · subst hxv
            by_cases hyu : y = u
            · subst hyu; rw [swap_comm y x]; simp [N.one_mem]
            · rw [swap_comm u x, swap_comm x y]; exact h3all y x u hxy.symm hyu hxu
          · by_cases hyu : y = u
            · subst hyu; exact h3all x y v hxy hxv huv
            · -- Disjoint swaps `x, y, u, v` all distinct: `swap x y * swap u v = (swap x y * swap y u) * (swap y u * swap u v)`!
              have hid : swap x y * swap u v = (swap x y * swap y u) * (swap y u * swap u v) := by
                rw [mul_assoc, ← mul_assoc (swap y u), swap_mul_self, one_mul]
              rw [hid]
              exact N.mul_mem (h3all x y u hxy hxu hyu) (h3all y u v hyu hyv huv)
    -- Every even permutation is a product of an even number of swaps!
    intro g hg
    have heven := Perm.mem_alternatingGroup.mp hg
    -- Use `swap_induction_on` tracking parity: `g ∈ N` if even, `swap 0 1 * g ∈ N` if odd!
    have hboth : ∀ p : Perm (Fin 4),
        (Perm.sign p = 1 → p ∈ N) ∧ (Perm.sign p = -1 → swap (0 : Fin 4) 1 * p ∈ N) := by
      intro p
      induction p using Perm.swap_induction_on with
      | one =>
        exact ⟨fun _ => N.one_mem, fun h => by rw [map_one] at h; exact absurd h (by decide)⟩
      | swap_mul f x y hxy ih =>
        constructor
        · intro hev
          have hfodd : Perm.sign f = -1 := by
            rw [map_mul, Perm.sign_swap hxy] at hev
            rcases Int.units_eq_one_or (Perm.sign f) with hf | hf
            · rw [hf] at hev; exact absurd hev (by decide)
            · exact hf
          have h1 := ih.2 hfodd
          have h2 := hpair x y 0 1 hxy (by decide : (0 : Fin 4) ≠ 1)
          have hid : swap x y * f = (swap x y * swap 0 1) * (swap 0 1 * f) := by
            rw [mul_assoc, ← mul_assoc (swap (0 : Fin 4) 1), swap_mul_self, one_mul]
          rw [hid]
          exact N.mul_mem h2 h1
        · intro hodd'
          have hfev : Perm.sign f = 1 := by
            rw [map_mul, Perm.sign_swap hxy] at hodd'
            rcases Int.units_eq_one_or (Perm.sign f) with hf | hf
            · exact hf
            · rw [hf] at hodd'; exact absurd hodd' (by decide)
          rw [← mul_assoc]
          exact N.mul_mem (hpair 0 1 x y (by decide : (0 : Fin 4) ≠ 1) hxy) (ih.1 hfev)
    exact (hboth g).1 heven
  exact subgroup_eq_top_of_alternating_le_and_odd hA hσN hodd

private theorem normal_eq_top_of_odd_five_le {m : ℕ} (hm : 5 ≤ m)
    {N : Subgroup (Perm (Fin m))} [hN : N.Normal]
    {σ : Perm (Fin m)} (hσN : σ ∈ N) (hodd : Perm.sign σ = -1) : N = ⊤ := by
  have hcard : 5 ≤ Nat.card (Fin m) := by simpa using hm
  have hsimple : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup hcard
  let K : Subgroup (alternatingGroup (Fin m)) := N.comap (alternatingGroup (Fin m)).subtype
  have : K.Normal := Subgroup.Normal.comap hN (alternatingGroup (Fin m)).subtype
  rcases hsimple.eq_bot_or_eq_top_of_normal K with hbot | htop
  · exfalso
    have hcomm : ∀ τ : Perm (Fin m), σ * τ = τ * σ := by
      intro τ
      let c : Perm (Fin m) := σ⁻¹ * (τ * σ * τ⁻¹)
      have hcA : c ∈ alternatingGroup (Fin m) := by
        rw [Perm.mem_alternatingGroup]
        simp only [c, map_mul, map_inv, hodd]
        have hτ2 : Perm.sign τ * (Perm.sign τ)⁻¹ = 1 := mul_inv_cancel _
        calc (-1 : ℤˣ)⁻¹ * (Perm.sign τ * (-1 : ℤˣ) * (Perm.sign τ)⁻¹)
            = (-1 : ℤˣ)⁻¹ * (-1 : ℤˣ) * (Perm.sign τ * (Perm.sign τ)⁻¹) := by ac_rfl
          _ = 1 := by rw [inv_mul_cancel, hτ2, mul_one]
      have hcN : c ∈ N := N.mul_mem (N.inv_mem hσN) (hN.conj_mem _ hσN τ)
      have hcK : (⟨c, hcA⟩ : alternatingGroup (Fin m)) ∈ K := hcN
      rw [hbot, Subgroup.mem_bot] at hcK
      have hc1 : c = 1 := congrArg Subtype.val hcK
      have h1 : τ * σ * τ⁻¹ = σ := by
        calc τ * σ * τ⁻¹ = σ * c := by simp only [c]; group
          _ = σ * 1 := by rw [hc1]
          _ = σ := mul_one σ
      calc σ * τ = (τ * σ * τ⁻¹) * τ := by rw [h1]
        _ = τ * σ := by group
    have hσ1 : σ = 1 := perm_center_trivial (by omega) hcomm
    rw [hσ1, map_one] at hodd
    exact absurd hodd (by decide)
  · have hA : alternatingGroup (Fin m) ≤ N := by
      intro g hg
      have : (⟨g, hg⟩ : alternatingGroup (Fin m)) ∈ K := htop.symm ▸ trivial
      exact this
    exact subgroup_eq_top_of_alternating_le_and_odd hA hσN hodd

/-- Key group-theoretic lemma (§12.1, §12.3): for every `m ≥ 2`, every proper normal
subgroup of `Perm (Fin m)` is contained in `alternatingGroup (Fin m)`. -/
theorem normal_le_alternating_of_ne_top {m : ℕ} (hm : 2 ≤ m)
    {N : Subgroup (Perm (Fin m))} [N.Normal] (hne : N ≠ ⊤) :
    N ≤ alternatingGroup (Fin m) := by
  intro σ hσN
  rw [Perm.mem_alternatingGroup]
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h
  · exact h
  · exfalso
    apply hne
    by_cases h5 : 5 ≤ m
    · exact normal_eq_top_of_odd_five_le h5 hσN h
    · have hcases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact normal_eq_top_of_odd_two hσN h
      · exact normal_eq_top_of_odd_three hσN h
      · exact normal_eq_top_of_odd_four hσN h

/-- For `m ≥ 2`, if a normal subgroup `N ⊴ Perm (Fin m)` is proper (`N ≠ ⊤`), then its
fixed field inside an `S_m`-Galois extension contains the quadratic discriminant subfield
(fixed by `alternatingGroup (Fin m)`). -/
theorem sign_fixed_le_of_proper_normal {m : ℕ} (hm : 2 ≤ m) {M : Type*} [Field M]
    (ρ : Perm (Fin m) →* (M ≃+* M)) {N : Subgroup (Perm (Fin m))} [N.Normal] (hne : N ≠ ⊤)
    {d : M} (hd : ∀ σ : Perm (Fin m), ρ σ d = (Perm.sign σ : M) * d) :
    ∀ σ ∈ N, ρ σ d = d := by
  intro σ hσN
  have heven : Perm.sign σ = 1 := Perm.mem_alternatingGroup.mp (normal_le_alternating_of_ne_top hm hne hσN)
  rw [hd σ, heven]
  simp

/-- Uniqueness of the quadratic subextension in an `S_m`-extension (`m ≥ 2`, char 0):
any element `y ∈ Mˣ` whose square lies in the base field `E` (fixed by `ρ`) satisfies
either `y ∈ E` or `y = c * d` with `c ∈ E` (where `d` transforms by `Perm.sign`). -/
theorem sym_quadratic_unique {m : ℕ} (hm : 2 ≤ m) {M : Type*} [Field M] [CharZero M]
    {E : Subfield M} (ρ : Perm (Fin m) →* (M ≃+* M))
    (hfixE : ∀ z : M, (∀ σ : Perm (Fin m), ρ σ z = z) → z ∈ E)
    (hEfix : ∀ z ∈ E, ∀ σ : Perm (Fin m), ρ σ z = z)
    {d : M} (hd_ne : d ≠ 0) (hd : ∀ σ : Perm (Fin m), ρ σ d = (Perm.sign σ : M) * d)
    {y : M} (hy2 : y ^ 2 ∈ E) :
    y ∈ E ∨ ∃ c ∈ E, y = c * d := by
  classical
  by_cases hy0 : y = 0
  · exact Or.inl (hy0 ▸ E.zero_mem)
  have hsign : ∀ σ : Perm (Fin m), ρ σ y = y ∨ ρ σ y = -y := by
    intro σ
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hEfix _ hy2 σ])
  have hneg_ne : -y ≠ y := fun h => hy0 (by
    have : (2 : M) * y = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero)
  let χ : Perm (Fin m) →* ℤˣ :=
    { toFun := fun σ => if ρ σ y = y then 1 else -1
      map_one' := by simp
      map_mul' := fun σ τ => by
        rcases hsign σ with hσ | hσ <;> rcases hsign τ with hτ | hτ
        · simp [hσ, hτ]
        · simp [hσ, hτ, hneg_ne]
        · simp [hσ, hτ, hneg_ne]
        · simp [hσ, hτ, hneg_ne] }
  by_cases hker : χ.ker = ⊤
  · left
    apply hfixE
    intro σ
    have h1 : χ σ = 1 := by
      have : σ ∈ χ.ker := hker.symm ▸ trivial
      exact this
    change (if ρ σ y = y then (1 : ℤˣ) else -1) = 1 at h1
    by_contra hne
    simp only [hne, ↓reduceIte] at h1
    exact absurd h1 (by decide)
  · right
    have hle : χ.ker ≤ alternatingGroup (Fin m) := normal_le_alternating_of_ne_top hm hker
    have hχ_eq : ∀ σ : Perm (Fin m), χ σ = Perm.sign σ := by
      intro σ
      rcases Int.units_eq_one_or (χ σ) with h1 | h1
      · have hmem : σ ∈ χ.ker := h1
        rw [h1, (Perm.mem_alternatingGroup.mp (hle hmem)).symm]
      · rcases Int.units_eq_one_or (Perm.sign σ) with h2 | h2
        · exfalso
          let τ : Perm (Fin m) := swap ⟨0, by omega⟩ ⟨1, by omega⟩
          have hτ_odd : Perm.sign τ = -1 := Perm.sign_swap (by simp [Fin.ext_iff])
          have hτ_chi : χ τ = -1 := by
            rcases Int.units_eq_one_or (χ τ) with ht | ht
            · have : Perm.sign τ = 1 := Perm.mem_alternatingGroup.mp (hle ht)
              rw [hτ_odd] at this; exact absurd this (by decide)
            · exact ht
          have hprod_ker : σ * τ ∈ χ.ker := by
            change χ (σ * τ) = 1
            rw [map_mul, h1, hτ_chi]; decide
          have hprod_even : Perm.sign (σ * τ) = 1 := Perm.mem_alternatingGroup.mp (hle hprod_ker)
          rw [map_mul, h2, hτ_odd, one_mul] at hprod_even
          exact absurd hprod_even (by decide)
        · rw [h1, h2]
    refine ⟨y / d, ?_, by field_simp [hd_ne]⟩
    apply hfixE
    intro σ
    rw [map_div₀, hd σ]
    have hχσ := hχ_eq σ
    rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
    · rw [hs] at hχσ ⊢
      have hfix : ρ σ y = y := by
        change (if ρ σ y = y then (1 : ℤˣ) else -1) = 1 at hχσ
        by_contra hne; simp only [hne, ↓reduceIte] at hχσ; exact absurd hχσ (by decide)
      rw [hfix]; simp
    · rw [hs] at hχσ ⊢
      have hneg : ρ σ y = -y := by
        rcases hsign σ with h | h
        · change (if ρ σ y = y then (1 : ℤˣ) else -1) = -1 at hχσ
          simp only [h, ↓reduceIte] at hχσ; exact absurd hχσ (by decide)
        · exact h
      rw [hneg]
      simp [neg_div_neg_eq]

/-- Opposite-ends criterion (§12.1, §12.3): if `N₁` and `N₂` are Galois extensions of `E`
inside `M` with Galois groups `Perm (Fin m₁)` and `Perm (Fin m₂)` (`m₁, m₂ ≥ 2`), and their
discriminants `Δ₁, Δ₂ ∈ Eˣ` do NOT have the same square class in `E` (`∀ c ∈ E, Δ₁ * Δ₂ ≠ c^2`
when `Δ₁, Δ₂ ∉ E^2`), then `N₁ ⊓ N₂ = ⊥` (as intermediate fields over `E`, hence linearly disjoint!). -/
theorem sym_disjoint_of_distinct_disc {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    {E M : Type*} [Field E] [CharZero E] [Field M] [Algebra E M]
    {N₁ N₂ : IntermediateField E M}
    [FiniteDimensional E N₁] [FiniteDimensional E N₂] [IsGalois E N₁] [IsGalois E N₂]
    (e₁ : (N₁ ≃ₐ[E] N₁) ≃* Perm (Fin m₁))
    (e₂ : (N₂ ≃ₐ[E] N₂) ≃* Perm (Fin m₂))
    {d₁ : N₁} {d₂ : N₂} (hd₁_ne : d₁ ≠ 0) (hd₂_ne : d₂ ≠ 0)
    (hd₁_act : ∀ σ : N₁ ≃ₐ[E] N₁, σ d₁ = (Perm.sign (e₁ σ) : N₁) * d₁)
    (hd₂_act : ∀ σ : N₂ ≃ₐ[E] N₂, σ d₂ = (Perm.sign (e₂ σ) : N₂) * d₂)
    (hdisc_ne : ∀ c : E, (d₁ : M) * (d₂ : M) ≠ algebraMap E M c) :
    N₁ ⊓ N₂ = ⊥ := by
  by_contra hne_bot
  let I : IntermediateField E M := N₁ ⊓ N₂
  let I₁ : IntermediateField E N₁ :=
    { carrier := {x : N₁ | (x : M) ∈ I}
      mul_mem' := fun hx hy => I.mul_mem hx hy
      one_mem' := I.one_mem
      add_mem' := fun hx hy => I.add_mem hx hy
      zero_mem' := I.zero_mem
      algebraMap_mem' := fun r => I.algebraMap_mem r
      inv_mem' := fun {x} hx => I.inv_mem hx }
  have hI₁_ne : I₁ ≠ ⊥ := by
    intro hbot
    apply hne_bot
    rw [eq_bot_iff]
    intro x hxI
    have hx₁ : (⟨x, hxI.1⟩ : N₁) ∈ I₁ := hxI
    rw [hbot, IntermediateField.mem_bot] at hx₁
    obtain ⟨r, hr⟩ := hx₁
    exact IntermediateField.mem_bot.mpr ⟨r, congrArg Subtype.val hr⟩
  -- `I₁` is `Gal(N₁/E)`-invariant because `N₂/E` is normal, so `H₁ = I₁.fixingSubgroup` is normal!
  have hI₁_stab : ∀ (τ : N₁ ≃ₐ[E] N₁) (x : N₁), x ∈ I₁ → τ x ∈ I₁ := by
    intro τ x hxI
    change (τ x : M) ∈ N₁ ⊓ N₂
    refine ⟨(τ x).2, ?_⟩
    have hxN₂ : (x : M) ∈ N₂ := hxI.2
    let x₂ : N₂ := ⟨(x : M), hxN₂⟩
    have hsplitsM : ((minpoly E x₂).map (algebraMap E N₂)).Splits :=
      Normal.splits (inferInstance : Normal E N₂) x₂
    have hmp_eq : minpoly E x₂ = minpoly E x := by
      have h1 : minpoly E (N₂.val x₂) = minpoly E x₂ := minpoly.algHom_eq N₂.val N₂.val.injective x₂
      have h2 : minpoly E (N₁.val x) = minpoly E x := minpoly.algHom_eq N₁.val N₁.val.injective x
      exact h1.symm.trans h2
    have hrootM : Polynomial.aeval (τ x : M) (minpoly E x₂) = 0 := by
      rw [hmp_eq]
      change Polynomial.aeval (N₁.val (τ x)) (minpoly E x) = 0
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
    obtain ⟨roots, hfac⟩ := Polynomial.splits_iff_exists_multiset.mp hsplitsM
    have hmon : ((minpoly E x₂).map (algebraMap E N₂)).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral x₂)).map (algebraMap E N₂)
    rw [hmon.leadingCoeff, map_one, one_mul] at hfac
    have hfacM : (minpoly E x₂).map (algebraMap E M) =
        (roots.map fun r => Polynomial.X - Polynomial.C (N₂.val.toRingHom r)).prod := by
      have hmap := congrArg (Polynomial.map N₂.val.toRingHom) hfac
      rw [Polynomial.map_map] at hmap
      have hcomp : N₂.val.toRingHom.comp (algebraMap E N₂) = algebraMap E M := by
        ext r; exact N₂.val.commutes r
      rw [hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at hmap
      simpa only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hmap
    have heval : ((minpoly E x₂).map (algebraMap E M)).eval (τ x : M) = 0 := by
      simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hrootM
    rw [hfacM, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at heval
    obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.mp heval
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    rw [hq0]
    exact r.2
  let H₁ : Subgroup (N₁ ≃ₐ[E] N₁) := I₁.fixingSubgroup
  have hH₁_norm : H₁.Normal := ⟨fun σ hσ τ => by
    intro x
    have hτix : τ⁻¹ x.1 ∈ I₁ := hI₁_stab τ⁻¹ x.1 x.2
    change τ (σ (τ⁻¹ x.1)) = x.1
    have hfix : σ (τ⁻¹ x.1) = τ⁻¹ x.1 := hσ ⟨τ⁻¹ x.1, hτix⟩
    rw [hfix]
    exact τ.apply_symm_apply x.1⟩
  have hH₁_ne : H₁ ≠ ⊤ := by
    intro htop
    apply hI₁_ne
    rw [← IsGalois.fixedField_fixingSubgroup I₁]
    change IntermediateField.fixedField H₁ = ⊥
    rw [htop]
    exact IsGalois.fixedField_top
  let P₁ : Subgroup (Perm (Fin m₁)) := H₁.map e₁.toMonoidHom
  have hP₁_norm : P₁.Normal := ⟨fun n hn g => by
    obtain ⟨σ, hσH, rfl⟩ := hn
    refine ⟨e₁.symm g * σ * (e₁.symm g)⁻¹, hH₁_norm.conj_mem σ hσH (e₁.symm g), ?_⟩
    simp⟩
  have hP₁_ne : P₁ ≠ ⊤ := by
    intro htop
    apply hH₁_ne
    rw [eq_top_iff]
    intro σ _
    have hmem : e₁ σ ∈ P₁ := htop.symm ▸ trivial
    obtain ⟨τ, hτH, hτeq⟩ := hmem
    exact (e₁.injective hτeq) ▸ hτH
  have hd₁_in_I₁ : d₁ ∈ I₁ := by
    rw [← IsGalois.fixedField_fixingSubgroup I₁, IntermediateField.mem_fixedField_iff]
    intro σ hσH
    have heven : Perm.sign (e₁ σ) = 1 :=
      Perm.mem_alternatingGroup.mp (normal_le_alternating_of_ne_top hm₁ hP₁_ne ⟨σ, hσH, rfl⟩)
    rw [hd₁_act σ, heven]; simp
  -- Thus `(d₁ : M) ∈ I ≤ N₂`, so `d₁' := ⟨(d₁ : M), hd₁_in_I₁.2⟩ : N₂` has `(d₁')^2 ∈ E`!
  have hd₁_sq_fix : ∀ σ : N₁ ≃ₐ[E] N₁, σ (d₁ ^ 2) = d₁ ^ 2 := by
    intro σ
    rw [map_pow, hd₁_act σ, mul_pow]
    have h1 : (Perm.sign (e₁ σ) : N₁) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Perm.sign (e₁ σ)) with h | h <;> simp [h]
    rw [h1, one_mul]
  have hd₁_sq_bot : d₁ ^ 2 ∈ (⊥ : IntermediateField E N₁) := by
    rw [← IsGalois.fixedField_top (F := E) (E := N₁), IntermediateField.mem_fixedField_iff]
    intro σ _
    exact hd₁_sq_fix σ
  obtain ⟨Δ₁, hΔ₁⟩ := IntermediateField.mem_bot.mp hd₁_sq_bot
  let d₁_in_N₂ : N₂ := ⟨(d₁ : M), hd₁_in_I₁.2⟩
  have hd₁_N₂_sq : d₁_in_N₂ ^ 2 ∈ (⊥ : IntermediateField E N₂).toSubfield := by
    refine IntermediateField.mem_bot.mpr ⟨Δ₁, Subtype.ext ?_⟩
    change algebraMap E M Δ₁ = (d₁ : M) ^ 2
    exact congrArg Subtype.val hΔ₁
  -- By `sym_quadratic_unique` on `N₂/E`, `d₁_in_N₂` is either in `E` or `c * d₂`!
  have : CharZero N₂ := charZero_of_injective_algebraMap (algebraMap E N₂).injective
  let ρ₂ : Perm (Fin m₂) →* (N₂ ≃+* N₂) :=
    { toFun := fun π => (e₂.symm π).toRingEquiv
      map_one' := by ext x; simp
      map_mul' := fun π₁ π₂ => by ext x; simp }
  have huniq := sym_quadratic_unique hm₂ (E := (⊥ : IntermediateField E N₂).toSubfield) ρ₂
    (fun z hz => by
      change z ∈ (⊥ : IntermediateField E N₂)
      rw [← IsGalois.fixedField_top (F := E) (E := N₂), IntermediateField.mem_fixedField_iff]
      intro σ _
      simpa [ρ₂] using hz (e₂ σ))
    (fun z hz σ => by
      obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hz
      exact (e₂.symm σ).commutes r)
    hd₂_ne
    (fun π => by
      change (e₂.symm π) d₂ = (Perm.sign π : N₂) * d₂
      rw [hd₂_act (e₂.symm π), e₂.apply_symm_apply])
    hd₁_N₂_sq
  rcases huniq with hbot | ⟨c, hcbot, hcd⟩
  · -- `d₁ ∈ E`: impossible because odd permutation in `S_{m₁}` negates `d₁ ≠ 0`!
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
    have hd₁_E : d₁ = algebraMap E N₁ r := Subtype.ext (congrArg Subtype.val hr).symm
    let τ : Perm (Fin m₁) := swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have h1 := hd₁_act (e₁.symm τ)
    rw [e₁.apply_symm_apply, Perm.sign_swap (by simp [Fin.ext_iff])] at h1
    have h2 : (e₁.symm τ) d₁ = d₁ := by rw [hd₁_E, (e₁.symm τ).commutes r]
    rw [h2] at h1
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
    have h2d : (2 : N₁) * d₁ = 0 := by linear_combination h1
    have hchar : CharZero N₁ := charZero_of_injective_algebraMap (algebraMap E N₁).injective
    exact hd₁_ne ((mul_eq_zero.mp h2d).resolve_left two_ne_zero)
  · -- `d₁ = c * d₂` with `c ∈ E` → `d₁ * d₂ = c * Δ₂ ∈ E`, contradicting `hdisc_ne`!
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hcbot
    have hd₂_sq_bot : d₂ ^ 2 ∈ (⊥ : IntermediateField E N₂) := by
      rw [← IsGalois.fixedField_top (F := E) (E := N₂), IntermediateField.mem_fixedField_iff]
      intro σ _
      rw [map_pow, hd₂_act σ, mul_pow]
      have h1 : (Perm.sign (e₂ σ) : N₂) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Perm.sign (e₂ σ)) with h | h <;> simp [h]
      rw [h1, one_mul]
    obtain ⟨Δ₂, hΔ₂⟩ := IntermediateField.mem_bot.mp hd₂_sq_bot
    apply hdisc_ne (r * Δ₂)
    have hcdM : (d₁ : M) = algebraMap E M r * (d₂ : M) := congrArg Subtype.val hcd
    have hΔ₂M : algebraMap E M Δ₂ = (d₂ : M) ^ 2 := congrArg Subtype.val hΔ₂
    rw [hcdM, map_mul, hΔ₂M]; ring

end SymNormalSubgroups

end Ivrii.Formal
