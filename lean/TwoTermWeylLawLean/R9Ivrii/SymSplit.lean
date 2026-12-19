module
public import TwoTermWeylLawLean.R9Ivrii.GaloisBaseChange
public import TwoTermWeylLawLean.R9Ivrii.TwoSheetDescent
public import TwoTermWeylLawLean.R9Ivrii.ResidualCubic
public import TwoTermWeylLawLean.R9Ivrii.FreeDescent

/-! ## Symmetric-group Galois splitting combinators (`SymSplit`, `SymSplitPair`)

High-level Galois combinators built directly on top of our verified descent engine
(`GaloisBaseChange`, `SymmetricGroupSign`, `OneSheetDescent`, `TwoSheetDescent`,
`ResidualCubic`, `FreeDescent`), providing clean interfaces for every algebraic step of
the joint length induction (§§12.2–12.4, §13.4, §18.1):
- `SymSplit E H N m Δ`: an `S_m`-Galois splitting `N / E` (`m ≥ 2`) with one sheet
  `H = Fix(Stab(0))` and discriminant class `Δ ∈ Eˣ`;
- `SymSplit.disjoint_or_sqEq`: two `SymSplit`s over `E` are either disjoint (`N₁ ⊓ N₂ = E`)
  or share the same discriminant square class `SqEq E Δ₁ Δ₂`;
- `SymSplit.base_change` & `SymSplit.regular_base_change`: base change across any disjoint
  (or regular) extension `E' ≥ E`;
- `SymSplit.preservesSquares` (`m ≥ 3`): a single sheet of an `S_m`-extension kills no
  square classes;
- `SymSplit.quadratic_eq_and_sq_cases` (`m = 2`): exact quadratic extension `H = N = E(√Δ)`
  whose square-class kernel is `{1, [Δ]}`;
- `SymSplit.quadric_involution_descent` (`m = 2`): §12.4 involution descent across a disjoint
  suffix field;
- `SymSplit.one_sheet_tower` (`m ≥ 3`): full one-sheet descent across any admissible tower
  `E 0 = K₁ ≤ ... ≤ E r` with `N ⊓ E r = K₁`;
- `SymSplitPair E P₀ P₁ N e Δ` (`e ≥ 3`): two distinct marked sheets of the same mirror,
  with `SymSplitPair.residual` (`S_{e-1}` over `P₁`). -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000

open Equiv

namespace Ivrii.Formal

section SymSplitDefs

variable {M : Type} [Field M] [CharZero M]

private theorem subfieldCharZero (S : Subfield M) : CharZero ↥S :=
  ⟨fun _ _ h => by exact_mod_cast congrArg Subtype.val h⟩

private theorem ifCharZero {E : Subfield M} [Algebra (↥E) M] (S : IntermediateField (↥E) M) : CharZero ↥S :=
  ⟨fun _ _ h => by exact_mod_cast congrArg Subtype.val h⟩

/-- View a subfield `N ≥ E` as an `IntermediateField ↥E M` under `RingHom.toAlgebra E.subtype`. -/
def subfieldToIF {E N : Subfield M} (hEN : E ≤ N) :
    @IntermediateField (↥E) M _ _ (RingHom.toAlgebra E.subtype) :=
  { N with algebraMap_mem' := fun r => hEN r.2 }

/-- An `S_m`-Galois splitting `(N, H, Δ)` over a base subfield `E ≤ M` (`m ≥ 2`):
`N / E` is finite Galois with `Gal(N/E) ≃* Perm (Fin m)`, `H` is one sheet (`Fix(Stab 0)`),
`x : Fin m → N` are distinct roots permuted by `Gal(N/E)`, and `d ∈ Nˣ` transforms by
`Perm.sign` with `(d : M)^2 = Δ ∈ Eˣ`. -/
structure SymSplit (E H N : Subfield M) (m : ℕ) (Δ : M) : Prop where
  hm : 2 ≤ m
  hEH : E ≤ H
  hHN : H ≤ N
  hΔE : Δ ∈ E
  hΔ0 : Δ ≠ 0
  exists_galois :
    let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
    let NE : IntermediateField (↥E) M := subfieldToIF (hEH.trans hHN)
    FiniteDimensional (↥E) NE ∧ IsGalois (↥E) NE ∧
    ∃ (eqG : (NE ≃ₐ[↥E] NE) ≃* Perm (Fin m)) (x : Fin m → NE) (d : NE),
      Function.Injective x ∧
      (∀ σ i, σ (x i) = x (eqG σ i)) ∧
      d ≠ 0 ∧ (d : M) ^ 2 = Δ ∧
      (∀ σ, σ d = (Perm.sign (eqG σ) : NE) * d) ∧
      (∀ z : NE, (z : M) ∈ H ↔ ∀ σ : NE ≃ₐ[↥E] NE, eqG σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → σ z = z)

/-- Two distinct marked sheets `P₀, P₁` of the same algebraic nonquadric (`e ≥ 3`)
sharing the same `S_e`-splitting field `N / E` and discriminant `Δ ∈ Eˣ`. -/
structure SymSplitPair (E P₀ P₁ N : Subfield M) (e : ℕ) (Δ : M) : Prop where
  he : 3 ≤ e
  hEP₀ : E ≤ P₀
  hEP₁ : E ≤ P₁
  hP₀N : P₀ ≤ N
  hP₁N : P₁ ≤ N
  hΔE : Δ ∈ E
  hΔ0 : Δ ≠ 0
  exists_galois :
    let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
    let NE : IntermediateField (↥E) M := subfieldToIF (hEP₀.trans hP₀N)
    FiniteDimensional (↥E) NE ∧ IsGalois (↥E) NE ∧
    ∃ (eqG : (NE ≃ₐ[↥E] NE) ≃* Perm (Fin e)) (x : Fin e → NE) (d : NE),
      Function.Injective x ∧
      (∀ σ i, σ (x i) = x (eqG σ i)) ∧
      d ≠ 0 ∧ (d : M) ^ 2 = Δ ∧
      (∀ σ, σ d = (Perm.sign (eqG σ) : NE) * d) ∧
      (∀ z : NE, (z : M) ∈ P₀ ↔ ∀ σ : NE ≃ₐ[↥E] NE, eqG σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → σ z = z) ∧
      (∀ z : NE, (z : M) ∈ P₁ ↔ ∀ σ : NE ≃ₐ[↥E] NE, eqG σ ⟨1, by omega⟩ = ⟨1, by omega⟩ → σ z = z)

/-- Two `SymSplit`s over the same base `E` are either disjoint (`N₁ ∩ N₂ = E`) or have
the same discriminant square class in `E` (§12.1, §12.3). -/
theorem SymSplit.disjoint_or_sqEq {E H₁ N₁ H₂ N₂ : Subfield M} {m₁ m₂ : ℕ} {Δ₁ Δ₂ : M}
    (s₁ : SymSplit E H₁ N₁ m₁ Δ₁) (s₂ : SymSplit E H₂ N₂ m₂ Δ₂) :
    (∀ z : M, z ∈ N₁ → z ∈ N₂ → z ∈ E) ∨ SqEq E Δ₁ Δ₂ := by
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let _ : CharZero (↥E) := subfieldCharZero E
  let N₁E : IntermediateField (↥E) M := subfieldToIF (s₁.hEH.trans s₁.hHN)
  let N₂E : IntermediateField (↥E) M := subfieldToIF (s₂.hEH.trans s₂.hHN)
  obtain ⟨hfin₁, hgal₁, eqG₁, _, d₁, _, _, hd₁0, hd₁2, hd₁_act, _⟩ := s₁.exists_galois
  obtain ⟨hfin₂, hgal₂, eqG₂, _, d₂, _, _, hd₂0, hd₂2, hd₂_act, _⟩ := s₂.exists_galois
  by_cases hdisc : ∃ c : ↥E, (d₁ : M) * (d₂ : M) = algebraMap (↥E) M c
  · right
    obtain ⟨c, hc⟩ := hdisc
    have hcM : (d₁ : M) * (d₂ : M) = (c : M) := hc
    have hc0 : (c : M) ≠ 0 := by
      rw [← hcM]
      exact mul_ne_zero (fun h0 => hd₁0 (Subtype.ext h0)) (fun h0 => hd₂0 (Subtype.ext h0))
    refine ⟨(c : M) / Δ₂, E.div_mem c.2 s₂.hΔE, div_ne_zero hc0 s₂.hΔ0, ?_⟩
    rw [div_pow, ← hcM, mul_pow, hd₁2, hd₂2]
    field_simp [s₂.hΔ0]
  · left
    push Not at hdisc
    have hbot : N₁E ⊓ N₂E = ⊥ :=
      sym_disjoint_of_distinct_disc s₁.hm s₂.hm eqG₁ eqG₂ hd₁0 hd₂0 hd₁_act hd₂_act hdisc
    intro z hz₁ hz₂
    have hinf : z ∈ N₁E ⊓ N₂E := ⟨hz₁, hz₂⟩
    rw [hbot, IntermediateField.mem_bot] at hinf
    obtain ⟨r, hr⟩ := hinf
    exact hr ▸ r.2

/-- Base change of a `SymSplit` across any extension `E' ≥ E` disjoint from `N` over `E` (§12.2). -/
theorem SymSplit.base_change {E H N E' : Subfield M} {m : ℕ} {Δ : M}
    (s : SymSplit E H N m Δ) (hEE' : E ≤ E')
    (hdisj : ∀ z : M, z ∈ N → z ∈ E' → z ∈ E) :
    SymSplit E' (H ⊔ E') (N ⊔ E') m Δ := by
  have hm := s.hm
  refine ⟨hm, le_sup_right, sup_le_sup_right s.hHN E', hEE' s.hΔE, s.hΔ0, ?_⟩
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let _ : CharZero (↥E) := subfieldCharZero E
  let NE_E : IntermediateField (↥E) M := subfieldToIF (s.hEH.trans s.hHN)
  let E'_E : IntermediateField (↥E) M := subfieldToIF hEE'
  let HE_E : IntermediateField (↥E) M := subfieldToIF s.hEH
  obtain ⟨hfin, hgal, eqG, x, d, hx_inj, hx_eq, hd0, hd2, hd_act, hH_iff⟩ := s.exists_galois
  have hinf : NE_E ⊓ E'_E = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzN, hzE'⟩
    exact IntermediateField.mem_bot.mpr ⟨⟨z, hdisj z hzN hzE'⟩, rfl⟩
  have hbc := galois_base_change NE_E E'_E hinf
  -- Note `NE_E ⊔ E'_E` and `N ⊔ E'` have the exact same carrier in `M`!
  have hsup_eq : ∀ z : M, z ∈ (NE_E ⊔ E'_E : IntermediateField (↥E) M) ↔ z ∈ N ⊔ E' := by
    intro z
    constructor
    · intro hz
      let S : IntermediateField (↥E) M := subfieldToIF (hEE'.trans le_sup_right : E ≤ N ⊔ E')
      have h1 : NE_E ≤ S := fun y hy => le_sup_left (a := N) (b := E') hy
      have h2 : E'_E ≤ S := fun y hy => le_sup_right (a := N) (b := E') hy
      exact (sup_le h1 h2 : NE_E ⊔ E'_E ≤ S) hz
    · intro hz
      have h1 : N ≤ (NE_E ⊔ E'_E).toSubfield := fun y hy => le_sup_left (a := NE_E) (b := E'_E) hy
      have h2 : E' ≤ (NE_E ⊔ E'_E).toSubfield := fun y hy => le_sup_right (a := NE_E) (b := E'_E) hy
      exact (sup_le h1 h2 : N ⊔ E' ≤ (NE_E ⊔ E'_E).toSubfield) hz
  have hHsup_eq : ∀ z : M, z ∈ (HE_E ⊔ E'_E : IntermediateField (↥E) M) ↔ z ∈ H ⊔ E' := by
    intro z
    constructor
    · intro hz
      let S : IntermediateField (↥E) M := subfieldToIF (hEE'.trans le_sup_right : E ≤ H ⊔ E')
      have h1 : HE_E ≤ S := fun y hy => le_sup_left (a := H) (b := E') hy
      have h2 : E'_E ≤ S := fun y hy => le_sup_right (a := H) (b := E') hy
      exact (sup_le h1 h2 : HE_E ⊔ E'_E ≤ S) hz
    · intro hz
      have h1 : H ≤ (HE_E ⊔ E'_E).toSubfield := fun y hy => le_sup_left (a := HE_E) (b := E'_E) hy
      have h2 : E' ≤ (HE_E ⊔ E'_E).toSubfield := fun y hy => le_sup_right (a := HE_E) (b := E'_E) hy
      exact (sup_le h1 h2 : H ⊔ E' ≤ (HE_E ⊔ E'_E).toSubfield) hz
  -- Now transport the `E'_E`-algebra structure from `NE_E ⊔ E'_E` to `subfieldToIF (N ⊔ E')`!
  let _ : Algebra (↥E') M := RingHom.toAlgebra E'.subtype
  let NE' : IntermediateField (↥E') M := subfieldToIF (le_sup_right.trans (sup_le_sup_right s.hHN E'))
  let instAlgNE : Algebra (↥E'_E) ↥(NE_E ⊔ E'_E) :=
    RingHom.toAlgebra (IntermediateField.inclusion (le_sup_right : E'_E ≤ NE_E ⊔ E'_E)).toRingHom
  let _ : Algebra (↥E') ↥(NE_E ⊔ E'_E) := instAlgNE
  obtain ⟨hfinNE, hgalNE, res, hres_val, hfix_H⟩ := hbc
  -- `E'` and `E'_E` are definitionally the same subtype `{x : M // x ∈ E'}`, so build `eNE : ↥(NE_E ⊔ E'_E) ≃ₐ[↥E'] NE'`!
  let eNE : ↥(NE_E ⊔ E'_E) ≃ₐ[↥E'] NE' :=
    AlgEquiv.ofCommutes
      { toFun := fun z => ⟨z.1, (hsup_eq z.1).mp z.2⟩
        invFun := fun z => ⟨z.1, (hsup_eq z.1).mpr z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
      (fun _ => rfl)
  have hfinNE' : FiniteDimensional (↥E') ↥(NE_E ⊔ E'_E) := hfinNE
  have hgalNE' : IsGalois (↥E') ↥(NE_E ⊔ E'_E) := hgalNE
  have hfin' : FiniteDimensional (↥E') NE' := Module.Finite.equiv eNE.toLinearEquiv
  have hgal' : IsGalois (↥E') NE' := IsGalois.of_algEquiv eNE
  let conjAut : (NE' ≃ₐ[↥E'] NE') ≃* (↥(NE_E ⊔ E'_E) ≃ₐ[↥E'_E] ↥(NE_E ⊔ E'_E)) :=
    { toFun := fun σ =>
        AlgEquiv.ofCommutes
          { toFun := fun z => eNE.symm (σ (eNE z))
            invFun := fun z => eNE.symm (σ.symm (eNE z))
            left_inv := fun z => by simp
            right_inv := fun z => by simp
            map_mul' := fun a b => by simp
            map_add' := fun a b => by simp }
          (fun r => Subtype.ext (congrArg (Subtype.val : NE' → M) (σ.commutes ⟨r.1, r.2⟩)))
      invFun := fun τ =>
        AlgEquiv.ofCommutes
          { toFun := fun z => eNE (τ (eNE.symm z))
            invFun := fun z => eNE (τ.symm (eNE.symm z))
            left_inv := fun z => by simp
            right_inv := fun z => by simp
            map_mul' := fun a b => by simp
            map_add' := fun a b => by simp }
          (fun r => Subtype.ext (congrArg (Subtype.val : ↥(NE_E ⊔ E'_E) → M) (τ.commutes ⟨r.1, r.2⟩)))
      left_inv := fun σ => AlgEquiv.ext fun z => by simp
      right_inv := fun τ => AlgEquiv.ext fun z => by simp
      map_mul' := fun σ₁ σ₂ => AlgEquiv.ext fun z => by simp }
  let eqG' : (NE' ≃ₐ[↥E'] NE') ≃* Perm (Fin m) := (conjAut.trans res).trans eqG
  let x' : Fin m → NE' := fun i => ⟨(x i : M), le_sup_left (a := N) (b := E') (x i).2⟩
  let d' : NE' := ⟨(d : M), le_sup_left (a := N) (b := E') d.2⟩
  refine ⟨hfin', hgal', eqG', x', d', ?_, ?_, ?_, hd2, ?_, ?_⟩
  · intro i j hij
    exact hx_inj (Subtype.ext (congrArg (Subtype.val : NE' → M) hij))
  · intro σ i
    apply Subtype.ext
    have h1 := hres_val (conjAut σ) (x i)
    have h2 : (res (conjAut σ) (x i) : M) = (x (eqG' σ i) : M) :=
      congrArg Subtype.val (hx_eq (res (conjAut σ)) i)
    exact (h1.symm.trans h2)
  · intro h0; exact hd0 (Subtype.ext (congrArg (Subtype.val : NE' → M) h0))
  · intro σ
    apply Subtype.ext
    have h1 := hres_val (conjAut σ) d
    have h2 : (res (conjAut σ) d : M) = (Perm.sign (eqG' σ) : M) * (d : M) := by
      have := congrArg Subtype.val (hd_act (res (conjAut σ)))
      simpa [eqG'] using this
    exact h1.symm.trans h2
  · intro z
    constructor
    · intro hzH σ hσ0
      -- `σ` fixes every element of `H` (via `hH_iff`) and every element of `E'` (via `σ.commutes`), hence `H ⊔ E'`!
      let fixS : Subfield M :=
        { carrier := {w : M | ∃ hw : w ∈ N ⊔ E', σ ⟨w, hw⟩ = ⟨w, hw⟩}
          mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
            ⟨(N ⊔ E').mul_mem ha hb, by
              have hm : (⟨a * b, (N ⊔ E').mul_mem ha hb⟩ : NE') = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
              rw [hm, map_mul, ha', hb']⟩
          one_mem' := ⟨(N ⊔ E').one_mem, map_one σ⟩
          add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
            ⟨(N ⊔ E').add_mem ha hb, by
              have ha_ : (⟨a + b, (N ⊔ E').add_mem ha hb⟩ : NE') = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
              rw [ha_, map_add, ha', hb']⟩
          zero_mem' := ⟨(N ⊔ E').zero_mem, map_zero σ⟩
          neg_mem' := fun {a} ⟨ha, ha'⟩ =>
            ⟨(N ⊔ E').neg_mem ha, by
              have hn : (⟨-a, (N ⊔ E').neg_mem ha⟩ : NE') = -⟨a, ha⟩ := rfl
              rw [hn, map_neg, ha']⟩
          inv_mem' := fun {a} ⟨ha, ha'⟩ =>
            ⟨(N ⊔ E').inv_mem ha, by
              have hi : (⟨a⁻¹, (N ⊔ E').inv_mem ha⟩ : NE') = (⟨a, ha⟩ : NE')⁻¹ := rfl
              rw [hi, map_inv₀, ha']⟩ }
      have hH_le : H ≤ fixS := fun w hwH => by
        refine ⟨le_sup_left (a := N) (b := E') (s.hHN hwH), Subtype.ext ?_⟩
        have hfix_w := (hH_iff ⟨w, s.hHN hwH⟩).mp hwH (res (conjAut σ)) hσ0
        have h1 := hres_val (conjAut σ) ⟨w, s.hHN hwH⟩
        exact h1.symm.trans (congrArg Subtype.val hfix_w)
      have hE'_le : E' ≤ fixS := fun w hwE' =>
        ⟨le_sup_right (a := N) (b := E') hwE', σ.commutes ⟨w, hwE'⟩⟩
      obtain ⟨_, hz'⟩ := (sup_le hH_le hE'_le : H ⊔ E' ≤ fixS) hzH
      exact hz'
    · intro hz_fix
      rw [← hHsup_eq]
      apply hfix_H HE_E (fun y hy => s.hHN hy) (eNE.symm z)
      intro τ hτH
      have hτ0 : eqG (res τ) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        have hx0H : (x ⟨0, by omega⟩ : M) ∈ H := (hH_iff (x ⟨0, by omega⟩)).mpr fun π hπ0 => by
          rw [hx_eq π, hπ0]
        have hfix0 := hτH (x ⟨0, by omega⟩) hx0H
        exact hx_inj ((hx_eq (res τ) ⟨0, by omega⟩).symm.trans hfix0)
      have h1 := hz_fix (conjAut.symm τ) (by
        change eqG (res (conjAut (conjAut.symm τ))) _ = _
        rw [conjAut.apply_symm_apply]
        exact hτ0)
      exact Subtype.ext (congrArg (Subtype.val : NE' → M) h1)

/-- Regular base change of a `SymSplit` (§13.4). -/
theorem SymSplit.regular_base_change {E H N E' : Subfield M} {m : ℕ} {Δ : M}
    (s : SymSplit E H N m Δ) (hEE' : E ≤ E')
    (hreg : ∀ z : M, z ∈ E' → (let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype; IsAlgebraic (↥E) z) → z ∈ E) :
    SymSplit E' (H ⊔ E') (N ⊔ E') m Δ := by
  apply s.base_change hEE'
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let NE : IntermediateField (↥E) M := subfieldToIF (s.hEH.trans s.hHN)
  let E'_E : IntermediateField (↥E) M := subfieldToIF hEE'
  obtain ⟨hfin, _, _⟩ := s.exists_galois
  have hbot : NE ⊓ E'_E = ⊥ := regular_disjoint_of_finite (N := NE) (E' := E'_E) fun x hx halg =>
    IntermediateField.mem_bot.mpr ⟨⟨x, hreg x hx halg⟩, rfl⟩
  intro z hzN hzE'
  have hinf : z ∈ NE ⊓ E'_E := ⟨hzN, hzE'⟩
  rw [hbot, IntermediateField.mem_bot] at hinf
  obtain ⟨r, hr⟩ := hinf
  exact hr ▸ r.2

/-- A single sheet `H` of an `S_m`-extension (`m ≥ 3`) preserves square classes over `E` (§5.3, §12.3). -/
theorem SymSplit.preservesSquares {E H N : Subfield M} {m : ℕ} {Δ : M}
    (s : SymSplit E H N m Δ) (hm3 : 3 ≤ m) :
    PreservesSquares E H := by
  refine ⟨s.hEH, ?_⟩
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let NE : IntermediateField (↥E) M := subfieldToIF (s.hEH.trans s.hHN)
  let _ : CharZero NE := ifCharZero NE
  obtain ⟨hfin, hgal, eqG, _, _, _, _, _, _, _, hH_iff⟩ := s.exists_galois
  let E_N : Subfield NE :=
    { carrier := {y : NE | (y : M) ∈ E}
      mul_mem' := fun ha hb => E.mul_mem ha hb
      one_mem' := E.one_mem
      add_mem' := fun ha hb => E.add_mem ha hb
      zero_mem' := E.zero_mem
      neg_mem' := fun ha => E.neg_mem ha
      inv_mem' := fun {a} ha => E.inv_mem ha }
  let H_N : Subfield NE :=
    { carrier := {y : NE | (y : M) ∈ H}
      mul_mem' := fun ha hb => H.mul_mem ha hb
      one_mem' := H.one_mem
      add_mem' := fun ha hb => H.add_mem ha hb
      zero_mem' := H.zero_mem
      neg_mem' := fun ha => H.neg_mem ha
      inv_mem' := fun {a} ha => H.inv_mem ha }
  let ρ : Perm (Fin m) →* (NE ≃+* NE) :=
    { toFun := fun π => (eqG.symm π).toRingEquiv
      map_one' := RingEquiv.ext fun _ => by simp
      map_mul' := fun π₁ π₂ => RingEquiv.ext fun _ => by simp }
  have hpres : PreservesSquares E_N H_N :=
    preservesSquares_of_sym_sheet hm3 (fun _ hy => s.hEH hy) ρ
      (fun y hy => by
        have hbot : y ∈ (⊥ : IntermediateField (↥E) NE) := by
          rw [← IsGalois.fixedField_top (F := ↥E) (E := NE), IntermediateField.mem_fixedField_iff]
          intro σ _
          have := hy (eqG σ)
          simpa [ρ] using this
        obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
        change (y : M) ∈ E
        rw [← congrArg Subtype.val hr]
        exact r.2)
      (fun y hy π hπ => by
        change (eqG.symm π) y = y
        exact (hH_iff y).mp hy (eqG.symm π) (by rwa [eqG.apply_symm_apply]))
      (fun y hy π => by
        change (eqG.symm π) y = y
        have hy_eq : y = algebraMap (↥E) NE ⟨(y : M), hy⟩ := rfl
        rw [hy_eq, (eqG.symm π).commutes])
  intro w hwH hw2E
  exact hpres.2 ⟨w, s.hHN hwH⟩ hwH hw2E

/-- For `m = 2`, `SymSplit E H N 2 Δ` gives `H = N`, `H = E(s)` with `s^2 = Δ`, and any
nonzero `y ∈ E` becoming a square in `H` satisfies `SqEq E y 1 ∨ SqEq E y Δ`. -/
theorem SymSplit.quadratic_eq_and_sq_cases {E H N : Subfield M} {Δ : M}
    (s : SymSplit E H N 2 Δ) :
    H = N ∧
    (∃ d ∈ H, d ≠ 0 ∧ d ^ 2 = Δ ∧ H = (IntermediateField.adjoin (↥E) ({d} : Set M)).toSubfield) ∧
    (∀ y ∈ E, y ≠ 0 → (∃ w ∈ H, w ^ 2 = y) → SqEq E y 1 ∨ SqEq E y Δ) := by
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let NE : IntermediateField (↥E) M := subfieldToIF (s.hEH.trans s.hHN)
  let _ : CharZero NE := ifCharZero NE
  obtain ⟨hfin, hgal, eqG, _, d, _, _, hd0, hd2, hd_act, hH_iff⟩ := s.exists_galois
  have hHN : H = N := by
    apply le_antisymm s.hHN
    intro z hzN
    exact (hH_iff ⟨z, hzN⟩).mpr fun σ hσ0 => by
      have hπ1 : eqG σ = 1 := by
        apply Equiv.ext; intro i
        fin_cases i
        · exact hσ0
        · have hne : eqG σ 1 ≠ eqG σ 0 := (eqG σ).injective.ne (by decide)
          have hσ0' : eqG σ 0 = 0 := hσ0
          rw [hσ0'] at hne
          change eqG σ 1 = 1
          exact Fin.ext (by have := (eqG σ 1).isLt; have : (eqG σ 1).val ≠ 0 := fun h => hne (Fin.ext h); omega)
      have hσ1 : σ = 1 := eqG.injective (hπ1.trans (map_one eqG).symm)
      rw [hσ1]; rfl
  have hd_memH : (d : M) ∈ H := hHN.symm ▸ d.2
  have hd_neM : (d : M) ≠ 0 := fun h0 => hd0 (Subtype.ext h0)
  have hH_adj : H = (IntermediateField.adjoin (↥E) ({(d : M)} : Set M)).toSubfield := by
    apply le_antisymm
    · -- `E(d) ≤ NE` is strictly above `⊥` (since `swap 0 1` negates `d ≠ 0`) and `[NE : E] = 2`, hence `E(d) = NE`!
      let Ed : IntermediateField (↥E) NE := IntermediateField.adjoin (↥E) ({d} : Set NE)
      have hrankN : Module.finrank (↥E) NE = 2 := by
        rw [← IsGalois.card_aut_eq_finrank (↥E) NE, Nat.card_congr eqG.toEquiv, Nat.card_eq_fintype_card,
          Fintype.card_perm, Fintype.card_fin]
        rfl
      have hd_not_bot : d ∉ (⊥ : IntermediateField (↥E) NE) := by
        intro hbot
        obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
        let τ : NE ≃ₐ[↥E] NE := eqG.symm (swap 0 1)
        have h1 := hd_act τ
        rw [eqG.apply_symm_apply, Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h1
        have h2 : τ d = d := by rw [← hr, τ.commutes]
        rw [h2] at h1
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
        have h2d : (2 : NE) * d = 0 := by linear_combination h1
        exact hd0 ((mul_eq_zero.mp h2d).resolve_left two_ne_zero)
      have hrank_gt : 1 < Module.finrank (↥E) Ed := by
        by_contra hle
        have hpos : 0 < Module.finrank (↥E) Ed := Module.finrank_pos
        have heq1 : Module.finrank (↥E) Ed = 1 := by omega
        have hbot_le : (⊥ : IntermediateField (↥E) NE) ≤ Ed := bot_le
        have hbot_eq : (⊥ : IntermediateField (↥E) NE) = Ed :=
          IntermediateField.eq_of_le_of_finrank_le hbot_le (by rw [IntermediateField.finrank_bot]; omega)
        exact hd_not_bot (hbot_eq ▸ IntermediateField.subset_adjoin (↥E) _ (Set.mem_singleton d))
      have hmul := Module.finrank_mul_finrank (↥E) Ed NE
      rw [hrankN] at hmul
      have hEd_rank : Module.finrank (↥E) Ed = 2 := by
        have hpos : 0 < Module.finrank Ed NE := Module.finrank_pos
        nlinarith
      have hEd_top : Ed = ⊤ :=
        IntermediateField.eq_of_le_of_finrank_le le_top
          (by rw [LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv, hrankN, hEd_rank])
      intro z hzH
      have hz_in : (⟨z, s.hHN hzH⟩ : NE) ∈ Ed := by rw [hEd_top]; trivial
      -- Pull back `IntermediateField.adjoin (↥E) {(d : M)}` to `NE`
      let adjN : IntermediateField (↥E) NE :=
        { carrier := {y : NE | (y : M) ∈ (IntermediateField.adjoin (↥E) ({(d : M)} : Set M)).toSubfield}
          mul_mem' := fun ha hb => (IntermediateField.adjoin (↥E) _).mul_mem ha hb
          one_mem' := (IntermediateField.adjoin (↥E) _).one_mem
          add_mem' := fun ha hb => (IntermediateField.adjoin (↥E) _).add_mem ha hb
          zero_mem' := (IntermediateField.adjoin (↥E) _).zero_mem
          algebraMap_mem' := fun r => (IntermediateField.adjoin (↥E) _).algebraMap_mem r
          inv_mem' := fun {y} hy => (IntermediateField.adjoin (↥E) _).inv_mem hy }
      have hEd_le : Ed ≤ adjN := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y hy; rw [Set.mem_singleton_iff.mp hy]
        exact IntermediateField.subset_adjoin (↥E) _ (Set.mem_singleton (d : M))
      exact hEd_le hz_in
    · rw [IntermediateField.adjoin_toSubfield]
      rw [Subfield.closure_le]
      rintro z (⟨r, rfl⟩ | hz)
      · exact s.hEH r.2
      · rw [Set.mem_singleton_iff.mp hz]; exact hd_memH
  refine ⟨hHN, ⟨(d : M), hd_memH, hd_neM, hd2, hH_adj⟩, ?_⟩
  intro y hyE hy0 ⟨w, hwH, hw2⟩
  let E_N : Subfield NE :=
    { carrier := {z : NE | (z : M) ∈ E}
      mul_mem' := fun ha hb => E.mul_mem ha hb
      one_mem' := E.one_mem
      add_mem' := fun ha hb => E.add_mem ha hb
      zero_mem' := E.zero_mem
      neg_mem' := fun ha => E.neg_mem ha
      inv_mem' := fun {a} ha => E.inv_mem ha }
  let ρ : Perm (Fin 2) →* (NE ≃+* NE) :=
    { toFun := fun π => (eqG.symm π).toRingEquiv
      map_one' := RingEquiv.ext fun _ => by simp
      map_mul' := fun π₁ π₂ => RingEquiv.ext fun _ => by simp }
  have huniq := sym_quadratic_unique (by decide : 2 ≤ 2) (E := E_N) ρ
    (fun z hz => by
      have hbot : z ∈ (⊥ : IntermediateField (↥E) NE) := by
        rw [← IsGalois.fixedField_top (F := ↥E) (E := NE), IntermediateField.mem_fixedField_iff]
        intro σ _; simpa [ρ] using hz (eqG σ)
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
      change (z : M) ∈ E
      rw [← congrArg Subtype.val hr]
      exact r.2)
    (fun z hz π => by
      change (eqG.symm π) z = z
      have hz_eq : z = algebraMap (↥E) NE ⟨(z : M), hz⟩ := rfl
      rw [hz_eq, (eqG.symm π).commutes])
    hd0
    (fun π => by
      change (eqG.symm π) d = (Perm.sign π : NE) * d
      rw [hd_act (eqG.symm π), eqG.apply_symm_apply])
    (y := ⟨w, s.hHN hwH⟩) (by change w ^ 2 ∈ E; rwa [hw2])
  rcases huniq with hwE | ⟨c, hcE, hcd⟩
  · left
    exact (sqEq_one_iff hy0).mpr ⟨w, hwE, hw2⟩
  · right
    have hw_eq : w = (c : M) * (d : M) := congrArg Subtype.val hcd
    have hc0 : (c : M) ≠ 0 := fun h0 => hy0 (by rw [← hw2, hw_eq, h0]; ring)
    exact ⟨(c : M), hcE, hc0, by rw [← hw2, hw_eq, mul_pow, hd2]⟩

/-- Quadric involution descent packaged directly for `SymSplit K₁ H N 2 Δ` (§12.4). -/
theorem SymSplit.quadric_involution_descent {K₁ H N E : Subfield M} {Δ : M}
    (s : SymSplit K₁ H N 2 Δ) (hKE : K₁ ≤ E)
    (hdisj : ∀ z : M, z ∈ H → z ∈ E → z ∈ K₁)
    (τH : ↥H ≃+* ↥H)
    (hτH_fix : ∀ x (hx : x ∈ K₁), (τH ⟨x, s.hEH hx⟩ : M) = x)
    (hτH_ne : τH ≠ RingEquiv.refl ↥H)
    {a w u : M} (haH : a ∈ H) (ha0 : a ≠ 0)
    (hwHE : w ∈ H ⊔ E) (hw2 : w ^ 2 = a)
    (huK : u ∈ K₁) (hnorm : a * (τH ⟨a, haH⟩ : M) = u ^ 2) :
    ∃ β ∈ K₁, β ≠ 0 ∧ (∃ s' ∈ E, s' ^ 2 = β) ∧ SqEq H a β := by
  obtain ⟨hHN, _⟩ := s.quadratic_eq_and_sq_cases
  have hdisjN : ∀ z : M, z ∈ N → z ∈ E → z ∈ K₁ := fun z hzN hzE => hdisj z (hHN.symm ▸ hzN) hzE
  have sE : SymSplit E (H ⊔ E) (N ⊔ E) 2 Δ := s.base_change hKE hdisjN
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let NE : IntermediateField (↥E) M := subfieldToIF (sE.hEH.trans sE.hHN)
  obtain ⟨hfin, hgal, eqG, _, d, _, _, hd0, _, hd_act, _⟩ := sE.exists_galois
  let σ₁ : NE ≃ₐ[↥E] NE := eqG.symm (swap 0 1)
  have hσ₁_ne : σ₁ ≠ 1 := fun h1 => by
    have h := congrArg eqG h1
    rw [eqG.apply_symm_apply, map_one] at h
    exact absurd (congrFun (congrArg DFunLike.coe h) 0) (by decide)
  have hσ₁_inv : ∀ z : NE, σ₁ (σ₁ z) = z := fun z => by
    have hsq : σ₁ * σ₁ = 1 := eqG.injective (by
      rw [map_mul, map_one, eqG.apply_symm_apply, swap_mul_self])
    exact congrFun (congrArg DFunLike.coe hsq) z
  -- Transport `σ₁` to `τ : ↥(H ⊔ E) ≃+* ↥(H ⊔ E)` (since `H = N`!)
  let eHE : ↥(H ⊔ E) ≃+* NE :=
    { toFun := fun z => ⟨z.1, hHN ▸ z.2⟩
      invFun := fun z => ⟨z.1, hHN.symm ▸ z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let τ : ↥(H ⊔ E) ≃+* ↥(H ⊔ E) := (eHE.trans σ₁.toRingEquiv).trans eHE.symm
  -- Lift `τH` to `τK : NK₁ ≃ₐ[↥K₁] NK₁`, and show every non-identity `σ : NK₁ ≃ₐ[↥K₁] NK₁` equals `τK`!
  let _ : Algebra (↥K₁) M := RingHom.toAlgebra K₁.subtype
  let _ : CharZero (↥K₁) := subfieldCharZero K₁
  let NK₁ : IntermediateField (↥K₁) M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨hfinK, hgalK, eqGK, _, dK, _, _, hdK0, _, hdK_act, _⟩ := s.exists_galois
  let eHN : ↥H ≃+* NK₁ :=
    { toFun := fun z => ⟨z.1, s.hHN z.2⟩
      invFun := fun z => ⟨z.1, hHN.symm ▸ z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let τK : NK₁ ≃ₐ[↥K₁] NK₁ :=
    AlgEquiv.ofCommutes ((eHN.symm.trans τH).trans eHN)
      (fun r => Subtype.ext (hτH_fix r.1 r.2))
  have hτK_ne : τK ≠ 1 := by
    intro h1
    apply hτH_ne
    apply RingEquiv.ext; intro z
    exact Subtype.ext (congrArg (fun f : NK₁ ≃ₐ[↥K₁] NK₁ => (f (eHN z) : M)) h1)
  have hperm2_eq : ∀ π : Perm (Fin 2), π ≠ 1 → π = swap 0 1 := by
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
  have huniq_nonid : ∀ σ : NK₁ ≃ₐ[↥K₁] NK₁, σ ≠ 1 → σ = τK := by
    intro σ hσ
    have h1 : eqGK σ = swap 0 1 := hperm2_eq (eqGK σ) (fun h => hσ (eqGK.injective (h.trans (map_one eqGK).symm)))
    have h2 : eqGK τK = swap 0 1 := hperm2_eq (eqGK τK) (fun h => hτK_ne (eqGK.injective (h.trans (map_one eqGK).symm)))
    exact eqGK.injective (h1.trans h2.symm)
  have hτ_on_H : ∀ (z : M) (hzH : z ∈ H),
      (τ ⟨z, le_sup_left (a := H) (b := E) hzH⟩ : M) = (τH ⟨z, hzH⟩ : M) := by
    intro z hzH
    -- Restrict `σ₁` to `NK₁`: gives a non-identity `K₁`-automorphism of `NK₁`!
    let NEK₁ : IntermediateField (↥K₁) M := subfieldToIF (hKE.trans (sE.hEH.trans sE.hHN))
    let σ₁K : NEK₁ ≃ₐ[↥K₁] NEK₁ :=
      AlgEquiv.ofCommutes
        { toFun := fun y => ⟨(σ₁ ⟨y.1, y.2⟩ : M), (σ₁ ⟨y.1, y.2⟩).2⟩
          invFun := fun y => ⟨(σ₁.symm ⟨y.1, y.2⟩ : M), (σ₁.symm ⟨y.1, y.2⟩).2⟩
          left_inv := fun y => Subtype.ext (congrArg (Subtype.val : NE → M) (σ₁.symm_apply_apply ⟨y.1, y.2⟩))
          right_inv := fun y => Subtype.ext (congrArg (Subtype.val : NE → M) (σ₁.apply_symm_apply ⟨y.1, y.2⟩))
          map_mul' := fun x y => Subtype.ext (congrArg (Subtype.val : NE → M) (map_mul σ₁ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y => Subtype.ext (congrArg (Subtype.val : NE → M) (map_add σ₁ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)) }
        (fun r => Subtype.ext (congrArg (Subtype.val : NE → M) (σ₁.commutes ⟨r.1, hKE r.2⟩)))
    have hNK_le : NK₁ ≤ NEK₁ :=
      fun y hy => le_sup_left (a := N) (b := E) hy
    let σ_res_hom : NK₁ →ₐ[↥K₁] NK₁ :=
      { toFun := fun y => ⟨(σ₁ ⟨y.1, hNK_le y.2⟩ : M),
          normal_subfield_stable (E := ↥K₁) (N := NK₁) (NE := NEK₁) hNK_le σ₁K y.2⟩
        map_one' := Subtype.ext (by change (σ₁ 1 : M) = 1; rw [map_one]; rfl)
        map_mul' := fun x y => Subtype.ext (by
          change (σ₁ (⟨x.1, hNK_le x.2⟩ * ⟨y.1, hNK_le y.2⟩) : M) = _
          rw [map_mul]; rfl)
        map_zero' := Subtype.ext (by change (σ₁ 0 : M) = 0; rw [map_zero]; rfl)
        map_add' := fun x y => Subtype.ext (by
          change (σ₁ (⟨x.1, hNK_le x.2⟩ + ⟨y.1, hNK_le y.2⟩) : M) = _
          rw [map_add]; rfl)
        commutes' := fun r => Subtype.ext (by
          change (σ₁ ⟨r.1, hNK_le (s.hEH.trans s.hHN r.2)⟩ : M) = r.1
          exact congrArg (Subtype.val : NE → M) (σ₁.commutes ⟨r.1, hKE r.2⟩)) }
    let σ_res : NK₁ ≃ₐ[↥K₁] NK₁ :=
      AlgEquiv.ofBijective σ_res_hom ⟨σ_res_hom.injective, σ_res_hom.toLinearMap.surjective_of_injective σ_res_hom.injective⟩
    have hσ_res_ne : σ_res ≠ 1 := by
      intro h1
      apply hσ₁_ne
      apply AlgEquiv.ext; intro y
      let fixS : Subfield M :=
        { carrier := {w : M | ∃ hw : w ∈ NE, σ₁ ⟨w, hw⟩ = ⟨w, hw⟩}
          mul_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            exact ⟨NE.mul_mem ha hb, by
              have hm : (⟨a * b, NE.mul_mem ha hb⟩ : NE) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
              rw [hm, map_mul, ha', hb']⟩
          one_mem' := ⟨NE.one_mem, map_one σ₁⟩
          add_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            exact ⟨NE.add_mem ha hb, by
              have ha_ : (⟨a + b, NE.add_mem ha hb⟩ : NE) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
              rw [ha_, map_add, ha', hb']⟩
          zero_mem' := ⟨NE.zero_mem, map_zero σ₁⟩
          neg_mem' := by
            rintro a ⟨ha, ha'⟩
            exact ⟨NE.neg_mem ha, by
              have hn : (⟨-a, NE.neg_mem ha⟩ : NE) = -⟨a, ha⟩ := rfl
              rw [hn, map_neg, ha']⟩
          inv_mem' := by
            rintro a ⟨ha, ha'⟩
            exact ⟨NE.inv_mem ha, by
              have hi : (⟨a⁻¹, NE.inv_mem ha⟩ : NE) = (⟨a, ha⟩ : NE)⁻¹ := rfl
              rw [hi, map_inv₀, ha']⟩ }
      have hN_fix : N ≤ fixS := fun w hwN =>
        ⟨le_sup_left (a := N) (b := E) hwN, Subtype.ext (congrArg (fun f : NK₁ ≃ₐ[↥K₁] NK₁ => (f ⟨w, hwN⟩ : M)) h1)⟩
      have hE_fix : E ≤ fixS := fun w hwE =>
        ⟨le_sup_right (a := N) (b := E) hwE, σ₁.commutes ⟨w, hwE⟩⟩
      obtain ⟨_, hy'⟩ := (sup_le hN_fix hE_fix : N ⊔ E ≤ fixS) y.2
      exact hy'
    have heq_aut := huniq_nonid σ_res hσ_res_ne
    exact congrArg (fun f : NK₁ ≃ₐ[↥K₁] NK₁ => (f ⟨z, s.hHN hzH⟩ : M)) heq_aut
  have hdK_neg : (τ ⟨(dK : M), le_sup_left (a := H) (b := E) (hHN.symm ▸ dK.2)⟩ : M) = -(dK : M) := by
    rw [hτ_on_H (dK : M) (hHN.symm ▸ dK.2)]
    let σK : NK₁ ≃ₐ[↥K₁] NK₁ := eqGK.symm (swap 0 1)
    have hσK_ne : σK ≠ 1 := fun h1 => by
      have h := congrArg eqGK h1
      rw [eqGK.apply_symm_apply, map_one] at h
      exact absurd (congrFun (congrArg DFunLike.coe h) 0) (by decide)
    have heq_aut := huniq_nonid σK hσK_ne
    have h1 := hdK_act σK
    rw [eqGK.apply_symm_apply, Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h1
    have h2 : (τK dK : M) = -(dK : M) := by
      rw [← heq_aut]
      have := congrArg (Subtype.val : NK₁ → M) h1
      simpa using this
    exact h2
  refine Ivrii.Formal.quadric_involution_descent s.hEH τ
    (fun z => Subtype.ext (by change (σ₁ (σ₁ (eHE z)) : M) = (eHE z : M); exact congrArg Subtype.val (hσ₁_inv (eHE z))))
    (fun z hzH => by rw [hτ_on_H (z : M) hzH]; exact (τH ⟨(z : M), hzH⟩).2)
    (fun z hz_fix => by
      have hbot : eHE z ∈ (⊥ : IntermediateField (↥E) NE) := by
        rw [← IsGalois.fixedField_top (F := ↥E) (E := NE), IntermediateField.mem_fixedField_iff]
        intro σ _
        have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by omega
        have hcases : eqG σ = 1 ∨ eqG σ = swap 0 1 := by
          rcases hfin2 (eqG σ 0) with h0 | h0
          · left; apply Equiv.ext; intro i; fin_cases i
            · exact h0
            · rcases hfin2 (eqG σ 1) with h1 | h1
              · exact absurd ((eqG σ).injective (h1.trans h0.symm)) (by decide)
              · exact h1
          · right; apply Equiv.ext; intro i; fin_cases i
            · exact h0
            · rcases hfin2 (eqG σ 1) with h1 | h1
              · exact h1
              · exact absurd ((eqG σ).injective (h1.trans h0.symm)) (by decide)
        rcases hcases with h1 | hsw
        · have hσ1 : σ = 1 := eqG.injective (h1.trans (map_one eqG).symm)
          rw [hσ1]; rfl
        · have hσs : σ = σ₁ := eqG.injective (hsw.trans (eqG.apply_symm_apply (swap 0 1)).symm)
          rw [hσs]
          exact Subtype.ext (by
            change (σ₁ (eHE z) : M) = (eHE z : M)
            exact congrArg (Subtype.val : ↥(H ⊔ E) → M) hz_fix)
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
      have h1 : (r : M) = (z : M) := congrArg (Subtype.val : NE → M) hr
      exact h1 ▸ r.2)
    hdisj (hHN.symm ▸ dK.2) (fun h0 => hdK0 (Subtype.ext h0)) hdK_neg
    haH ha0 hwHE hw2 huK (by rw [hτ_on_H a haH]; exact hnorm)

/-- Tower-based one-sheet descent packaged directly for `SymSplit K₁ P N m Δ` (`m ≥ 3`, §§5.3, 12.2–12.4, 13.4). -/
theorem SymSplit.one_sheet_tower {K₁ P N : Subfield M} {m r : ℕ} {Δ : M}
    (s : SymSplit K₁ P N m Δ) (hm3 : 3 ≤ m)
    {E : ℕ → Subfield M} (hE0 : E 0 = K₁)
    (hEmono : ∀ k < r, E k ≤ E (k + 1))
    (hdisj : ∀ z : M, z ∈ N → z ∈ E r → z ∈ K₁)
    (hsteps : ∀ k < r,
      PreservesSquares (N ⊔ E k) (N ⊔ E (k + 1)) ∨
      ∃ sq ∈ E (k + 1), sq ^ 2 ∈ E k ∧
        N ⊔ E (k + 1) = (IntermediateField.adjoin (↥(N ⊔ E k)) ({sq} : Set M)).toSubfield)
    {a b w₀ : M} (haP : a ∈ P) (ha0 : a ≠ 0) (hbE : b ∈ E r) (hb0 : b ≠ 0)
    (hw0_mem : w₀ ∈ P ⊔ E r) (heq : w₀ ^ 2 = a * b) :
    ∃ c ∈ K₁, c ≠ 0 ∧ SqEq P a c ∧ SqEq (E r) b c := by
  have hE_le : ∀ k ≤ r, E k ≤ E r := by
    have hsub : ∀ j ≤ r, E (r - j) ≤ E r := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 : E (r - (j + 1)) ≤ E (r - (j + 1) + 1) := hEmono (r - (j + 1)) (by omega)
        have h2 : r - (j + 1) + 1 = r - j := by omega
        rw [h2] at h1
        exact h1.trans (ih (by omega))
    intro k hk
    have := hsub (r - k) (by omega)
    rwa [Nat.sub_sub_self hk] at this
  have hK₁Er : K₁ ≤ E r := hE0 ▸ hE_le 0 (Nat.zero_le r)
  let _ : Algebra (↥K₁) M := RingHom.toAlgebra K₁.subtype
  let _ : CharZero (↥K₁) := subfieldCharZero K₁
  let NK₁ : IntermediateField (↥K₁) M := subfieldToIF (s.hEH.trans s.hHN)
  let ErK₁ : IntermediateField (↥K₁) M := subfieldToIF hK₁Er
  obtain ⟨hfinK, hgalK, eqGK, xK, _, hxK_inj, hxK_eq, _, _, _, hP_iffK⟩ := s.exists_galois
  have hinf : NK₁ ⊓ ErK₁ = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzN, hzEr⟩
    exact IntermediateField.mem_bot.mpr ⟨⟨z, hdisj z hzN hzEr⟩, rfl⟩
  let _ : Algebra (↥ErK₁) ↥(NK₁ ⊔ ErK₁) :=
    RingHom.toAlgebra (IntermediateField.inclusion (le_sup_right : ErK₁ ≤ NK₁ ⊔ ErK₁)).toRingHom
  obtain ⟨hfinNE, hgalNE, res, hres_val, _⟩ := galois_base_change NK₁ ErK₁ hinf
  have hsup_eq : ∀ z : M, z ∈ (NK₁ ⊔ ErK₁ : IntermediateField (↥K₁) M) ↔ z ∈ N ⊔ E r := by
    intro z
    constructor
    · intro hz
      let S : IntermediateField (↥K₁) M := subfieldToIF (hK₁Er.trans le_sup_right : K₁ ≤ N ⊔ E r)
      have h1 : NK₁ ≤ S := fun y hy => le_sup_left (a := N) (b := E r) hy
      have h2 : ErK₁ ≤ S := fun y hy => le_sup_right (a := N) (b := E r) hy
      exact (sup_le h1 h2 : NK₁ ⊔ ErK₁ ≤ S) hz
    · intro hz
      have h1 : N ≤ (NK₁ ⊔ ErK₁).toSubfield := fun y hy => le_sup_left (a := NK₁) (b := ErK₁) hy
      have h2 : E r ≤ (NK₁ ⊔ ErK₁).toSubfield := fun y hy => le_sup_right (a := NK₁) (b := ErK₁) hy
      exact (sup_le h1 h2 : N ⊔ E r ≤ (NK₁ ⊔ ErK₁).toSubfield) hz
  let NEr := ↥(NK₁ ⊔ ErK₁)
  let _ : CharZero NEr := ifCharZero (NK₁ ⊔ ErK₁)
  let eqG : (NEr ≃ₐ[↥ErK₁] NEr) ≃* Perm (Fin m) := res.trans eqGK
  let pullSub : ∀ (F : Subfield M), F ≤ N ⊔ E r → Subfield NEr := fun F _ =>
    { carrier := {z : NEr | (z : M) ∈ F}
      mul_mem' := fun ha hb => F.mul_mem ha hb
      one_mem' := F.one_mem
      add_mem' := fun ha hb => F.add_mem ha hb
      zero_mem' := F.zero_mem
      neg_mem' := fun ha => F.neg_mem ha
      inv_mem' := fun {z} hz => F.inv_mem hz }
  have hNE_pull_sup : ∀ (F : Subfield M) (hF : F ≤ E r),
      pullSub N le_sup_left ⊔ pullSub F (hF.trans le_sup_right) =
        pullSub (N ⊔ F) (sup_le le_sup_left (hF.trans le_sup_right)) := by
    intro F hF
    apply le_antisymm
    · refine sup_le (fun z hz => le_sup_left (a := N) (b := F) hz)
        (fun z hz => le_sup_right (a := N) (b := F) hz)
    · intro z hz
      let S : Subfield M :=
        { carrier := {y : M | ∃ hy : y ∈ NK₁ ⊔ ErK₁, (⟨y, hy⟩ : NEr) ∈ pullSub N le_sup_left ⊔ pullSub F (hF.trans le_sup_right)}
          mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨(NK₁ ⊔ ErK₁).mul_mem ha hb, Subfield.mul_mem _ ha' hb'⟩
          one_mem' := ⟨(NK₁ ⊔ ErK₁).one_mem, Subfield.one_mem _⟩
          add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨(NK₁ ⊔ ErK₁).add_mem ha hb, Subfield.add_mem _ ha' hb'⟩
          zero_mem' := ⟨(NK₁ ⊔ ErK₁).zero_mem, Subfield.zero_mem _⟩
          neg_mem' := fun ⟨ha, ha'⟩ => ⟨(NK₁ ⊔ ErK₁).neg_mem ha, Subfield.neg_mem _ ha'⟩
          inv_mem' := fun {y} ⟨ha, ha'⟩ => ⟨(NK₁ ⊔ ErK₁).inv_mem ha, Subfield.inv_mem _ ha'⟩ }
      have hN_S : N ≤ S := fun y hy => ⟨(hsup_eq y).mpr (le_sup_left (a := N) (b := E r) hy),
        le_sup_left (a := pullSub N le_sup_left) (b := pullSub F (hF.trans le_sup_right)) hy⟩
      have hF_S : F ≤ S := fun y hy => ⟨(hsup_eq y).mpr (le_sup_right (a := N) (b := E r) (hF hy)),
        le_sup_right (a := pullSub N le_sup_left) (b := pullSub F (hF.trans le_sup_right)) hy⟩
      obtain ⟨_, hz'⟩ := (sup_le hN_S hF_S : N ⊔ F ≤ S) hz
      exact hz'
  let K_in : Subfield NEr := pullSub K₁ (hK₁Er.trans le_sup_right)
  let N_in : Subfield NEr := pullSub N le_sup_left
  let P_in : Subfield NEr := pullSub P (s.hHN.trans le_sup_left)
  let E_in : ℕ → Subfield NEr := fun k =>
    if hk : k ≤ r then pullSub (E k) ((hE_le k hk).trans le_sup_right) else pullSub (E r) le_sup_right
  let ρ : Perm (Fin m) →* (NEr ≃+* NEr) :=
    { toFun := fun π => (eqG.symm π).toRingEquiv
      map_one' := RingEquiv.ext fun _ => by simp
      map_mul' := fun π₁ π₂ => RingEquiv.ext fun _ => by simp }
  have hρ_on_N : ∀ (π : Perm (Fin m)) (y : NK₁),
      (ρ π ⟨(y : M), le_sup_left (a := NK₁) (b := ErK₁) y.2⟩ : M) = (eqGK.symm π y : M) := by
    intro π y
    have h1 := hres_val (eqG.symm π) y
    have h2 : res (eqG.symm π) = eqGK.symm π := by
      apply eqGK.injective
      change eqG (eqG.symm π) = eqGK (eqGK.symm π)
      rw [eqG.apply_symm_apply, eqGK.apply_symm_apply]
    rw [h2] at h1
    exact h1.symm
  have hN_stab : ∀ (π : Perm (Fin m)) (z : NEr), z ∈ N_in → ρ π z ∈ N_in := by
    intro π z hzN
    have h1 := hρ_on_N π ⟨(z : M), hzN⟩
    have hz_eq : (⟨(z : M), le_sup_left (a := NK₁) (b := ErK₁) hzN⟩ : NEr) = z := Subtype.ext rfl
    rw [hz_eq] at h1
    change (ρ π z : M) ∈ N
    rw [h1]
    exact (eqGK.symm π ⟨(z : M), hzN⟩).2
  have hEr_in : E_in r = pullSub (E r) le_sup_right := by simp [E_in]
  have hAdmissible : ∀ k < r, AdmissibleStep ρ N_in (E_in k) (E_in (k + 1)) := by
    intro k hk
    have hk_le : k ≤ r := hk.le
    have hk1_le : k + 1 ≤ r := hk
    have hEk : E_in k = pullSub (E k) ((hE_le k hk_le).trans le_sup_right) := by simp [E_in, hk_le]
    have hEk1 : E_in (k + 1) = pullSub (E (k + 1)) ((hE_le (k + 1) hk1_le).trans le_sup_right) := by
      simp [E_in, hk1_le]
    rw [hEk, hEk1]
    refine ⟨fun z hz => hEmono k hk hz, ?_⟩
    rw [hNE_pull_sup (E k) (hE_le k hk_le), hNE_pull_sup (E (k + 1)) (hE_le (k + 1) hk1_le)]
    rcases hsteps k hk with hpres | ⟨sq, hsq_mem, hsq2, hadj⟩
    · left
      refine ⟨fun z hz => hpres.1 hz, fun z hz1 hz2 => hpres.2 (z : M) hz1 hz2⟩
    · right
      let sqE : NEr := ⟨sq, (hsup_eq sq).mpr (le_sup_right (a := N) (b := E r) (hE_le (k + 1) hk1_le hsq_mem))⟩
      refine ⟨sqE, le_sup_right (a := N) (b := E k) hsq2, fun π => ?_, ?_⟩
      · change (eqG.symm π) sqE = sqE
        have hsq_alg : sqE = algebraMap (↥ErK₁) NEr ⟨sq, hE_le (k + 1) hk1_le hsq_mem⟩ := rfl
        rw [hsq_alg, (eqG.symm π).commutes]
      · apply le_antisymm
        · intro z hz
          have hz_adj : (z : M) ∈ (IntermediateField.adjoin (↥(N ⊔ E k)) ({sq} : Set M)).toSubfield :=
            hadj ▸ hz
          obtain ⟨p, hp, q, hq, hzp⟩ := mem_adjoin_sqrt (le_sup_right (a := N) (b := E k) hsq2) hz_adj
          have hp_in : p ∈ NK₁ ⊔ ErK₁ := (hsup_eq p).mpr ((sup_le le_sup_left ((hE_le k hk_le).trans le_sup_right)) hp)
          have hq_in : q ∈ NK₁ ⊔ ErK₁ := (hsup_eq q).mpr ((sup_le le_sup_left ((hE_le k hk_le).trans le_sup_right)) hq)
          have hz_eq : z = (⟨p, hp_in⟩ : NEr) + (⟨q, hq_in⟩ : NEr) * sqE := Subtype.ext hzp
          rw [hz_eq]
          let Fk := pullSub (N ⊔ E k) (sup_le le_sup_left ((hE_le k hk_le).trans le_sup_right))
          exact (IntermediateField.adjoin (↥Fk) ({sqE} : Set NEr)).add_mem
            ((IntermediateField.adjoin (↥Fk) ({sqE} : Set NEr)).algebraMap_mem ⟨⟨p, hp_in⟩, hp⟩)
            ((IntermediateField.adjoin (↥Fk) ({sqE} : Set NEr)).mul_mem
              ((IntermediateField.adjoin (↥Fk) ({sqE} : Set NEr)).algebraMap_mem ⟨⟨q, hq_in⟩, hq⟩)
              (IntermediateField.subset_adjoin (↥Fk) ({sqE} : Set NEr) (Set.mem_singleton sqE)))
        · rw [IntermediateField.adjoin_toSubfield]
          rw [Subfield.closure_le]
          rintro z (⟨c, rfl⟩ | hz)
          · exact (sup_le_sup_left (hEmono k hk) N) c.2
          · rw [Set.mem_singleton_iff.mp hz]
            exact le_sup_right (a := N) (b := E (k + 1)) hsq_mem
  let x_in : Fin m → NEr := fun i => ⟨(xK i : M), le_sup_left (a := NK₁) (b := ErK₁) (xK i).2⟩
  let aE : NEr := ⟨a, (hsup_eq a).mpr (le_sup_left (a := N) (b := E r) (s.hHN haP))⟩
  let bE : NEr := ⟨b, (hsup_eq b).mpr (le_sup_right (a := N) (b := E r) hbE)⟩
  let wE : NEr := ⟨w₀, (hsup_eq w₀).mpr ((sup_le_sup_right s.hHN (E r)) hw0_mem)⟩
  have hPfix_in : ∀ z ∈ P_in, ∀ π : Perm (Fin m), π ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ π z = z := by
    intro z hzP π hπ0
    apply Subtype.ext
    have h1 := hρ_on_N π ⟨(z : M), s.hHN hzP⟩
    have hz_eq : (⟨(z : M), le_sup_left (a := NK₁) (b := ErK₁) (s.hHN hzP)⟩ : NEr) = z := Subtype.ext rfl
    rw [hz_eq] at h1
    rw [h1]
    exact congrArg Subtype.val ((hP_iffK ⟨(z : M), s.hHN hzP⟩).mp hzP (eqGK.symm π) (by rwa [eqGK.apply_symm_apply]))
  have hEfix_in : ∀ z ∈ E_in r, ∀ π : Perm (Fin m), ρ π z = z := by
    intro z hzEr π
    rw [hEr_in] at hzEr
    change (eqG.symm π) z = z
    have hz_alg : z = algebraMap (↥ErK₁) NEr ⟨(z : M), hzEr⟩ := rfl
    rw [hz_alg, (eqG.symm π).commutes]
  have hw0_stab : ∀ π : Perm (Fin m), π ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ π wE = wE := by
    intro π hπ0
    let fixS : Subfield M :=
      { carrier := {y : M | ∃ hy : y ∈ NK₁ ⊔ ErK₁, ρ π ⟨y, hy⟩ = ⟨y, hy⟩}
        mul_mem' := fun {u v} ⟨hu, hu'⟩ ⟨hv, hv'⟩ =>
          ⟨(NK₁ ⊔ ErK₁).mul_mem hu hv, by
            have hm : (⟨u * v, (NK₁ ⊔ ErK₁).mul_mem hu hv⟩ : NEr) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
            rw [hm, map_mul, hu', hv']⟩
        one_mem' := ⟨(NK₁ ⊔ ErK₁).one_mem, map_one (ρ π)⟩
        add_mem' := fun {u v} ⟨hu, hu'⟩ ⟨hv, hv'⟩ =>
          ⟨(NK₁ ⊔ ErK₁).add_mem hu hv, by
            have ha_ : (⟨u + v, (NK₁ ⊔ ErK₁).add_mem hu hv⟩ : NEr) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
            rw [ha_, map_add, hu', hv']⟩
        zero_mem' := ⟨(NK₁ ⊔ ErK₁).zero_mem, map_zero (ρ π)⟩
        neg_mem' := fun {u} ⟨hu, hu'⟩ =>
          ⟨(NK₁ ⊔ ErK₁).neg_mem hu, by
            have hn : (⟨-u, (NK₁ ⊔ ErK₁).neg_mem hu⟩ : NEr) = -⟨u, hu⟩ := rfl
            rw [hn, map_neg, hu']⟩
        inv_mem' := fun {u} ⟨hu, hu'⟩ =>
          ⟨(NK₁ ⊔ ErK₁).inv_mem hu, by
            have hi : (⟨u⁻¹, (NK₁ ⊔ ErK₁).inv_mem hu⟩ : NEr) = (⟨u, hu⟩ : NEr)⁻¹ := rfl
            rw [hi, map_inv₀, hu']⟩ }
    have hP_le : P ≤ fixS := fun y hyP =>
      ⟨(hsup_eq y).mpr (le_sup_left (a := N) (b := E r) (s.hHN hyP)), hPfix_in ⟨y, _⟩ hyP π hπ0⟩
    have hEr_le : E r ≤ fixS := fun y hyEr =>
      ⟨(hsup_eq y).mpr (le_sup_right (a := N) (b := E r) hyEr), hEfix_in ⟨y, _⟩ (hEr_in.symm ▸ hyEr) π⟩
    obtain ⟨_, hw'⟩ := (sup_le hP_le hEr_le : P ⊔ E r ≤ fixS) hw0_mem
    exact hw'
  obtain ⟨cE, hcK, hc0, ⟨sE, hsP, ha_eq⟩, ⟨tE, htEr, hb_eq⟩⟩ :=
    one_sheet_descent_tower_in hm3 (K := K_in) (N := N_in) (P := P_in) (E := E_in)
      (a := aE) (b := bE) (w₀ := wE)
      (by simp [E_in, K_in, hE0])
      (fun z hz => (s.hEH.trans s.hHN) hz)
      (fun z hz => s.hHN hz)
      (fun z hzEr hzP => by rw [hEr_in] at hzEr; exact hdisj (z : M) (s.hHN hzP) hzEr)
      ρ hN_stab
      (fun z _ hz_fix => by
        rw [hEr_in]
        have hbot : z ∈ (⊥ : IntermediateField (↥ErK₁) NEr) := by
          rw [← IsGalois.fixedField_top (F := ↥ErK₁) (E := NEr), IntermediateField.mem_fixedField_iff]
          intro σ _; simpa [ρ] using hz_fix (eqG σ)
        obtain ⟨t, ht⟩ := IntermediateField.mem_bot.mp hbot
        change (z : M) ∈ E r
        rw [← congrArg (Subtype.val : NEr → M) ht]
        exact t.2)
      hEfix_in
      (fun z hzN hz_fix => (hP_iffK ⟨(z : M), hzN⟩).mpr fun σ hσ0 => by
        apply Subtype.ext
        have h1 := hρ_on_N (eqGK σ) ⟨(z : M), hzN⟩
        have hz_eq : (⟨(z : M), le_sup_left (a := NK₁) (b := ErK₁) hzN⟩ : NEr) = z := Subtype.ext rfl
        rw [hz_eq, eqGK.symm_apply_apply] at h1
        exact h1.symm.trans (congrArg Subtype.val (hz_fix (eqGK σ) hσ0)))
      hPfix_in
      x_in (fun i => (xK i).2)
      (fun i j hij => hxK_inj (Subtype.ext (congrArg (Subtype.val : NEr → M) hij)))
      (fun π i => Subtype.ext ((hρ_on_N π (xK i)).trans (congrArg Subtype.val (by
        rw [hxK_eq, eqGK.apply_symm_apply]))))
      hAdmissible haP (fun h => ha0 (congrArg Subtype.val h))
      (by rw [hEr_in]; exact hbE) (fun h => hb0 (congrArg Subtype.val h))
      (by rw [hEr_in, hNE_pull_sup (E r) le_rfl]; exact (sup_le_sup_right s.hHN (E r)) hw0_mem)
      hw0_stab (Subtype.ext heq)
  rw [hEr_in] at htEr
  have haM : a = (cE : M) * (sE : M) ^ 2 := congrArg Subtype.val ha_eq
  have hbM : b = (cE : M) * (tE : M) ^ 2 := congrArg Subtype.val hb_eq
  have hc0M : (cE : M) ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
  have hs0M : (sE : M) ≠ 0 := fun h0 => ha0 (by rw [haM, h0]; ring)
  have ht0M : (tE : M) ≠ 0 := fun h0 => hb0 (by rw [hbM, h0]; ring)
  exact ⟨(cE : M), hcK, hc0M, ⟨(sE : M), hsP, hs0M, by rw [haM]; ring⟩,
    ⟨(tE : M), htEr, ht0M, by rw [hbM]; ring⟩⟩

omit [CharZero M] in
/-- First sheet of a `SymSplitPair` is a `SymSplit`. -/
theorem SymSplitPair.left {E P₀ P₁ N : Subfield M} {e : ℕ} {Δ : M}
    (sp : SymSplitPair E P₀ P₁ N e Δ) : SymSplit E P₀ N e Δ := by
  have he := sp.he
  refine ⟨by omega, sp.hEP₀, sp.hP₀N, sp.hΔE, sp.hΔ0, ?_⟩
  obtain ⟨hfin, hgal, eqG, x, d, hx_inj, hx_eq, hd0, hd2, hd_act, hP₀, _⟩ := sp.exists_galois
  exact ⟨hfin, hgal, eqG, x, d, hx_inj, hx_eq, hd0, hd2, hd_act, hP₀⟩

/-- Residual `S_{e-1}` splitting of `P₀ ⊔ P₁` inside `N` over `P₁` (§12.2). -/
theorem SymSplitPair.residual {E P₀ P₁ N : Subfield M} {e : ℕ} {Δ : M}
    (sp : SymSplitPair E P₀ P₁ N e Δ) :
    SymSplit P₁ (P₀ ⊔ P₁) N (e - 1) Δ := by
  have he := sp.he
  refine ⟨by omega, le_sup_right, sup_le sp.hP₀N sp.hP₁N, sp.hEP₁ sp.hΔE, sp.hΔ0, ?_⟩
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let NE : IntermediateField (↥E) M := subfieldToIF (sp.hEP₀.trans sp.hP₀N)
  obtain ⟨hfin, hgal, eqG, x, d, hx_inj, hx_eq, hd0, hd2, hd_act, hP₀, hP₁⟩ := sp.exists_galois
  let z0 : Fin e := ⟨0, by omega⟩
  let z1 : Fin e := ⟨1, by omega⟩
  let P₀N : IntermediateField (↥E) NE := IntermediateField.fixedField
    ((MulAction.stabilizer (Perm (Fin e)) z0).comap eqG.toMonoidHom)
  let P₁N : IntermediateField (↥E) NE := IntermediateField.fixedField
    ((MulAction.stabilizer (Perm (Fin e)) z1).comap eqG.toMonoidHom)
  have hP₀_mem : ∀ y : NE, y ∈ P₀N ↔ (y : M) ∈ P₀ := fun y => by
    rw [IntermediateField.mem_fixedField_iff, hP₀ y]; rfl
  have hP₁_mem : ∀ y : NE, y ∈ P₁N ↔ (y : M) ∈ P₁ := fun y => by
    rw [IntermediateField.mem_fixedField_iff, hP₁ y]; rfl
  obtain ⟨eqR, hdR, ⟨xR, hxR_inj, hxR_eq⟩, hfix_sup⟩ :=
    sym_residual_splitting sp.he NE eqG x hx_inj hx_eq hd_act
  -- Transport along the ring isomorphism `eP₁ : ↥P₁N ≃+* ↥P₁` and `eN : NE ≃+* NP₁`!
  let _ : Algebra (↥P₁) M := RingHom.toAlgebra P₁.subtype
  let NP₁ : IntermediateField (↥P₁) M := subfieldToIF (le_sup_right.trans (sup_le sp.hP₀N sp.hP₁N))
  let eN : NE ≃+* NP₁ :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eP₁ : ↥P₁N ≃+* ↥P₁ :=
    { toFun := fun y => ⟨y.1.1, (hP₁_mem y.1).mp y.2⟩
      invFun := fun y => ⟨⟨y.1, sp.hP₁N y.2⟩, (hP₁_mem ⟨y.1, sp.hP₁N y.2⟩).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  -- Note `P₁N` and `P₁` identify cleanly so `FiniteDimensional`, `IsGalois`, and `eqR` transport directly!
  have hfin_P₁N : FiniteDimensional (↥P₁N) NE := FiniteDimensional.right (↥E) (↥P₁N) NE
  have hgal_P₁N : IsGalois (↥P₁N) NE := IsGalois.tower_top_of_isGalois (↥E) (↥P₁N) NE
  have hfin_NP₁ : FiniteDimensional (↥P₁) NP₁ := by
    let B := Module.finBasis (↥P₁N) NE
    have hspan : Submodule.span (↥P₁) (Set.range (fun i => eN (B i))) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy_eq : y = ∑ i, eP₁ (B.repr (eN.symm y) i) • eN (B i) := by
        apply eN.symm.injective
        rw [map_sum]
        conv_lhs => rw [← B.sum_repr (eN.symm y)]
        apply Finset.sum_congr rfl
        intro i _
        exact Subtype.ext rfl
      rw [hy_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    classical
    rw [FiniteDimensional, Module.finite_def]
    exact ⟨Finset.univ.image (fun i => eN (B i)), by
      simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan⟩
  let _ : CharZero (↥P₁) := subfieldCharZero P₁
  let _ : CharZero NP₁ := ifCharZero NP₁
  have hnorm_NP₁ : Normal (↥P₁) NP₁ := by
    have : Algebra.IsIntegral (↥P₁) NP₁ := Algebra.IsIntegral.of_finite (↥P₁) NP₁
    refine ⟨fun y => ?_⟩
    have hsp := Normal.splits (inferInstance : Normal (↥P₁N) NE) (eN.symm y)
    have hmp : (minpoly (↥P₁N) (eN.symm y)).map eP₁.toRingHom = minpoly (↥P₁) y := by
      apply minpoly.eq_of_irreducible_of_monic
      · have hp := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ↥P₁N) (eN.symm y))
        have hcomp1 : eP₁.symm.toRingHom.comp eP₁.toRingHom = RingHom.id _ :=
          RingHom.ext eP₁.symm_apply_apply
        have hcomp2 : eP₁.toRingHom.comp eP₁.symm.toRingHom = RingHom.id _ :=
          RingHom.ext eP₁.apply_symm_apply
        refine ⟨fun hu => hp.not_isUnit ?_, fun a b hab => ?_⟩
        · simpa [Polynomial.map_map, hcomp1] using hu.map (Polynomial.mapRingHom eP₁.symm.toRingHom)
        · have h1 := congrArg (Polynomial.map eP₁.symm.toRingHom) hab
          rw [Polynomial.map_map, hcomp1, Polynomial.map_id, Polynomial.map_mul] at h1
          rcases hp.isUnit_or_isUnit h1 with ha | hb
          · left; simpa [Polynomial.map_map, hcomp2] using ha.map (Polynomial.mapRingHom eP₁.toRingHom)
          · right; simpa [Polynomial.map_map, hcomp2] using hb.map (Polynomial.mapRingHom eP₁.toRingHom)
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have h1 : (algebraMap (↥P₁) NP₁).comp eP₁.toRingHom = eN.toRingHom.comp (algebraMap (↥P₁N) NE) :=
          RingHom.ext fun _ => rfl
        have h2 := (Polynomial.hom_eval₂ (minpoly (↥P₁N) (eN.symm y)) (algebraMap (↥P₁N) NE) eN.toRingHom (eN.symm y)).symm
        change Polynomial.eval₂ (eN.toRingHom.comp (algebraMap (↥P₁N) NE)) (eN (eN.symm y)) _ = _ at h2
        rw [eN.apply_symm_apply] at h2
        have h0 : Polynomial.eval₂ (algebraMap (↥P₁N) NE) (eN.symm y) (minpoly (↥P₁N) (eN.symm y)) = 0 :=
          minpoly.aeval (↥P₁N) (eN.symm y)
        rw [h1, h2, h0, map_zero]
      · exact (minpoly.monic (Algebra.IsIntegral.isIntegral (eN.symm y))).map eP₁.toRingHom
    rw [← hmp, Polynomial.map_map]
    have h1 : (algebraMap (↥P₁) NP₁).comp eP₁.toRingHom = eN.toRingHom.comp (algebraMap (↥P₁N) NE) :=
      RingHom.ext fun _ => rfl
    rw [h1, ← Polynomial.map_map]
    exact hsp.map eN.toRingHom
  have hgal_NP₁ : IsGalois (↥P₁) NP₁ := IsGalois.mk
  let transAut : (NP₁ ≃ₐ[↥P₁] NP₁) ≃* (NE ≃ₐ[↥P₁N] NE) :=
    { toFun := fun σ =>
        AlgEquiv.ofCommutes ((eN.trans σ.toRingEquiv).trans eN.symm)
          (fun r => by
            change eN.symm (σ (eN (algebraMap (↥P₁N) NE r))) = algebraMap (↥P₁N) NE r
            have h1 : eN (algebraMap (↥P₁N) NE r) = algebraMap (↥P₁) NP₁ (eP₁ r) := rfl
            rw [h1, σ.commutes]; rfl)
      invFun := fun τ =>
        AlgEquiv.ofCommutes ((eN.symm.trans τ.toRingEquiv).trans eN)
          (fun r => by
            change eN (τ (eN.symm (algebraMap (↥P₁) NP₁ r))) = algebraMap (↥P₁) NP₁ r
            have h1 : eN.symm (algebraMap (↥P₁) NP₁ r) = algebraMap (↥P₁N) NE (eP₁.symm r) := rfl
            rw [h1, τ.commutes]; rfl)
      left_inv := fun σ => AlgEquiv.ext fun _ => rfl
      right_inv := fun τ => AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  let eqG' : (NP₁ ≃ₐ[↥P₁] NP₁) ≃* Perm (Fin (e - 1)) := transAut.trans eqR
  refine ⟨hfin_NP₁, hgal_NP₁, eqG', fun i => eN (xR i), eN d,
    eN.injective.comp hxR_inj,
    fun σ i => by
      have h1 := hxR_eq (transAut σ) i
      exact Subtype.ext (congrArg Subtype.val h1),
    fun h0 => hd0 (eN.injective (h0.trans (map_zero eN).symm)),
    hd2,
    fun σ => Subtype.ext (by
      have h1 := congrArg (Subtype.val : NE → M) (hdR (transAut σ))
      exact h1),
    fun z => ?_⟩
  constructor
  · intro hzSup σ hσ0
    have hP₀_le : P₀ ≤ (P₀N ⊔ P₁N).toSubfield.map NE.val.toRingHom := fun w hw =>
      ⟨⟨w, sp.hP₀N hw⟩, le_sup_left (a := P₀N) (b := P₁N) ((hP₀_mem ⟨w, sp.hP₀N hw⟩).mpr hw), rfl⟩
    have hP₁_le : P₁ ≤ (P₀N ⊔ P₁N).toSubfield.map NE.val.toRingHom := fun w hw =>
      ⟨⟨w, sp.hP₁N hw⟩, le_sup_right (a := P₀N) (b := P₁N) ((hP₁_mem ⟨w, sp.hP₁N hw⟩).mpr hw), rfl⟩
    obtain ⟨y, hySup, hyz⟩ := (sup_le hP₀_le hP₁_le : P₀ ⊔ P₁ ≤ _) hzSup
    have hy_eq : eN.symm z = y := Subtype.ext hyz.symm
    have hfix := (hfix_sup y).mp hySup (transAut σ) hσ0
    exact Subtype.ext (congrArg Subtype.val (by
      change (eN.symm (σ (eN y))) = y at hfix
      have := congrArg eN hfix
      rw [eN.apply_symm_apply, ← hy_eq, eN.apply_symm_apply] at this
      exact this))
  · intro hz_fix
    have hz_in : eN.symm z ∈ P₀N ⊔ P₁N := (hfix_sup (eN.symm z)).mpr fun τ hτ0 => by
      have h1 := hz_fix (transAut.symm τ) (by
        change eqR (transAut (transAut.symm τ)) _ = _
        rw [transAut.apply_symm_apply]
        exact hτ0)
      exact Subtype.ext (congrArg Subtype.val h1)
    let Ssup : IntermediateField (↥E) NE :=
      { carrier := {y : NE | (y : M) ∈ P₀ ⊔ P₁}
        mul_mem' := fun ha hb => (P₀ ⊔ P₁).mul_mem ha hb
        one_mem' := (P₀ ⊔ P₁).one_mem
        add_mem' := fun ha hb => (P₀ ⊔ P₁).add_mem ha hb
        zero_mem' := (P₀ ⊔ P₁).zero_mem
        algebraMap_mem' := fun r => le_sup_left (a := P₀) (b := P₁) (sp.hEP₀ r.2)
        inv_mem' := fun {y} hy => (P₀ ⊔ P₁).inv_mem hy }
    have h0 : P₀N ≤ Ssup := fun y hy => le_sup_left (a := P₀) (b := P₁) ((hP₀_mem y).mp hy)
    have h1 : P₁N ≤ Ssup := fun y hy => le_sup_right (a := P₀) (b := P₁) ((hP₁_mem y).mp hy)
    exact (sup_le h0 h1 : P₀N ⊔ P₁N ≤ Ssup) hz_in

end SymSplitDefs

end Ivrii.Formal
