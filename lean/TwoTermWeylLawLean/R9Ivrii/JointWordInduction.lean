module
public import TwoTermWeylLawLean.R9Ivrii.JointWordTowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! ## Complete Joint Length Induction (§§12.2–12.4, §13.4, §18.1–18.2)

Completes the five-assertion simultaneous induction for reduced mixed billiard words:
1. `SymSplit.quad_involution_and_norm`: canonical quadratic involution and norm-square extraction;
2. `two_sheet_even_val_transport`, `pair_exchange_signProd`, `two_sheet_quartic_contradiction`:
   clean cast-free helpers for ordered-pair descent on `[m₁, m₂]` (`e ≥ 4`);
3. `pass_quad_step`, `pass_nonquad_step`, `propagate_sign_sum`, `step_oppEnds`:
   Assertion 2 at length `N + 1` (§12.3, §13.4);
4. `step_markedKernel`: Assertion 3 at length `N + 1` (§12.4);
5. `step_lineKernel`: Assertion 4 at length `N + 1` (§12.4, §13.4);
6. `joint_word_induction` & `line_kernel_exact`: full simultaneous induction for every length `N`. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000

open Equiv

namespace Ivrii.Formal

section QuadInvolutionHelper

variable {M : Type} [Field M] [CharZero M]

private theorem subfieldCharZeroI (S : Subfield M) : CharZero ↥S :=
  ⟨fun _ _ h => by exact_mod_cast congrArg Subtype.val h⟩

/-- For a quadratic `SymSplit K₁ H N 2 Δ` disjoint from `E ≥ K₁`, constructs the unique
non-identity `K₁`-involution `τH : ↥H ≃+* ↥H` and proves that:
(i) `a * τH a ∈ K₁` for all `a ∈ H`, and
(ii) if `w ∈ H ⊔ E` satisfies `w^2 = a * b` (`a ∈ Hˣ, b ∈ Eˣ`), then `a * τH a` is a square in `E`. -/
theorem SymSplit.quad_involution_and_norm {K₁ H N E : Subfield M} {Δ : M}
    (s : SymSplit K₁ H N 2 Δ) (hKE : K₁ ≤ E)
    (hdisj : ∀ z : M, z ∈ H → z ∈ E → z ∈ K₁) :
    ∃ τH : ↥H ≃+* ↥H,
      (∀ x (hx : x ∈ K₁), (τH ⟨x, s.hEH hx⟩ : M) = x) ∧
      τH ≠ RingEquiv.refl ↥H ∧
      (∀ z, τH (τH z) = z) ∧
      (∀ (a : M) (ha : a ∈ H), a * (τH ⟨a, ha⟩ : M) ∈ K₁) ∧
      (∀ {a b w : M} (ha : a ∈ H) (_ha0 : a ≠ 0) (_hb : b ∈ E) (_hb0 : b ≠ 0)
        (_hw : w ∈ H ⊔ E) (_heq : w ^ 2 = a * b),
        ∃ s' ∈ E, s' ^ 2 = a * (τH ⟨a, ha⟩ : M)) := by
  obtain ⟨hHN, _⟩ := s.quadratic_eq_and_sq_cases
  have hdisjN : ∀ z : M, z ∈ N → z ∈ E → z ∈ K₁ := fun z hzN hzE => hdisj z (hHN.symm ▸ hzN) hzE
  have sE : SymSplit E (H ⊔ E) (N ⊔ E) 2 Δ := s.base_change hKE hdisjN
  let _ : Algebra (↥K₁) M := RingHom.toAlgebra K₁.subtype
  let _ : CharZero (↥K₁) := subfieldCharZeroI K₁
  let NK₁ : IntermediateField (↥K₁) M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨_, _, eqGK, _, _, _, _, _, _, _, _⟩ := s.exists_galois
  let σK : NK₁ ≃ₐ[↥K₁] NK₁ := eqGK.symm (swap 0 1)
  have hσK_ne : σK ≠ 1 := fun h1 => by
    have h := congrArg eqGK h1
    rw [eqGK.apply_symm_apply, map_one] at h
    exact absurd (congrFun (congrArg DFunLike.coe h) 0) (by decide)
  have hσK_inv : ∀ z : NK₁, σK (σK z) = z := fun z => by
    have hsq : σK * σK = 1 := eqGK.injective (by rw [map_mul, map_one, eqGK.apply_symm_apply, swap_mul_self])
    exact congrFun (congrArg DFunLike.coe hsq) z
  let eHN : ↥H ≃+* NK₁ :=
    { toFun := fun z => ⟨z.1, s.hHN z.2⟩
      invFun := fun z => ⟨z.1, hHN.symm ▸ z.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  let τH : ↥H ≃+* ↥H := (eHN.trans σK.toRingEquiv).trans eHN.symm
  have hτH_fix : ∀ x (hx : x ∈ K₁), (τH ⟨x, s.hEH hx⟩ : M) = x := fun x hx =>
    congrArg (Subtype.val : NK₁ → M) (σK.commutes ⟨x, hx⟩)
  have hτH_ne : τH ≠ RingEquiv.refl ↥H := fun h1 => hσK_ne (AlgEquiv.ext fun z => by
    have := congrArg (fun f : ↥H ≃+* ↥H => (f (eHN.symm z) : M)) h1
    exact Subtype.ext this)
  have hτH_inv : ∀ z : ↥H, τH (τH z) = z := fun z =>
    Subtype.ext (congrArg (Subtype.val : NK₁ → M) (hσK_inv (eHN z)))
  have hperm2 : ∀ π : Perm (Fin 2), π = 1 ∨ π = swap 0 1 := by
    intro π
    have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by omega
    rcases hfin2 (π 0) with h0 | h0
    · left; apply Equiv.ext; intro i; fin_cases i
      · exact h0
      · rcases hfin2 (π 1) with h1 | h1
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
        · exact h1
    · right; apply Equiv.ext; intro i; fin_cases i
      · exact h0
      · rcases hfin2 (π 1) with h1 | h1
        · exact h1
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
  have hnorm_mem : ∀ (a : M) (ha : a ∈ H), a * (τH ⟨a, ha⟩ : M) ∈ K₁ := by
    intro a ha
    let xN : NK₁ := eHN ⟨a, ha⟩ * σK (eHN ⟨a, ha⟩)
    have hx_bot : xN ∈ (⊥ : IntermediateField (↥K₁) NK₁) := by
      rw [← IsGalois.fixedField_top (F := ↥K₁) (E := NK₁), IntermediateField.mem_fixedField_iff]
      intro σ _
      rcases hperm2 (eqGK σ) with h1 | hsw
      · have hσ1 : σ = 1 := eqGK.injective (h1.trans (map_one eqGK).symm)
        rw [hσ1]; rfl
      · have hσs : σ = σK := eqGK.injective (hsw.trans (eqGK.apply_symm_apply _).symm)
        rw [hσs]; dsimp only [xN]; rw [map_mul, hσK_inv, mul_comm]
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hx_bot
    have h1 : (r : M) = a * (τH ⟨a, ha⟩ : M) := congrArg (Subtype.val : NK₁ → M) hr
    exact h1 ▸ r.2
  let _ : Algebra (↥E) M := RingHom.toAlgebra E.subtype
  let _ : CharZero (↥E) := subfieldCharZeroI E
  let NE : IntermediateField (↥E) M := subfieldToIF (sE.hEH.trans sE.hHN)
  obtain ⟨_, _, eqGE, _, _, _, _, _, _, _, _⟩ := sE.exists_galois
  let σE : NE ≃ₐ[↥E] NE := eqGE.symm (swap 0 1)
  have hσE_ne : σE ≠ 1 := fun h1 => by
    have h := congrArg eqGE h1
    rw [eqGE.apply_symm_apply, map_one] at h
    exact absurd (congrFun (congrArg DFunLike.coe h) 0) (by decide)
  have hσE_inv : ∀ z : NE, σE (σE z) = z := fun z => by
    have hsq : σE * σE = 1 := eqGE.injective (by rw [map_mul, map_one, eqGE.apply_symm_apply, swap_mul_self])
    exact congrFun (congrArg DFunLike.coe hsq) z
  let eHE : ↥(H ⊔ E) ≃+* NE :=
    { toFun := fun z => ⟨z.1, hHN ▸ z.2⟩
      invFun := fun z => ⟨z.1, hHN.symm ▸ z.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  let τE : ↥(H ⊔ E) ≃+* ↥(H ⊔ E) := (eHE.trans σE.toRingEquiv).trans eHE.symm
  have hτE_on_H : ∀ (a : M) (ha : a ∈ H),
      (τE ⟨a, le_sup_left (a := H) (b := E) ha⟩ : M) = (τH ⟨a, ha⟩ : M) := by
    let NEK₁ : IntermediateField (↥K₁) M := subfieldToIF (hKE.trans (sE.hEH.trans sE.hHN))
    let σEK : NEK₁ ≃ₐ[↥K₁] NEK₁ :=
      AlgEquiv.ofCommutes
        { toFun := fun y => ⟨(σE ⟨y.1, y.2⟩ : M), (σE ⟨y.1, y.2⟩).2⟩
          invFun := fun y => ⟨(σE.symm ⟨y.1, y.2⟩ : M), (σE.symm ⟨y.1, y.2⟩).2⟩
          left_inv := fun y => Subtype.ext (congrArg (Subtype.val : NE → M) (σE.symm_apply_apply ⟨y.1, y.2⟩))
          right_inv := fun y => Subtype.ext (congrArg (Subtype.val : NE → M) (σE.apply_symm_apply ⟨y.1, y.2⟩))
          map_mul' := fun x y => Subtype.ext (congrArg (Subtype.val : NE → M) (map_mul σE ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y => Subtype.ext (congrArg (Subtype.val : NE → M) (map_add σE ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)) }
        (fun r => Subtype.ext (congrArg (Subtype.val : NE → M) (σE.commutes ⟨r.1, hKE r.2⟩)))
    have hNK_le : NK₁ ≤ NEK₁ := fun y hy => le_sup_left (a := N) (b := E) hy
    let σ_res_hom : NK₁ →ₐ[↥K₁] NK₁ :=
      { toFun := fun y => ⟨(σE ⟨y.1, hNK_le y.2⟩ : M),
          normal_subfield_stable (E := ↥K₁) (N := NK₁) (NE := NEK₁) hNK_le σEK y.2⟩
        map_one' := Subtype.ext (by change (σE 1 : M) = 1; rw [map_one]; rfl)
        map_mul' := fun x y => Subtype.ext (by
          change (σE (⟨x.1, hNK_le x.2⟩ * ⟨y.1, hNK_le y.2⟩) : M) = _; rw [map_mul]; rfl)
        map_zero' := Subtype.ext (by change (σE 0 : M) = 0; rw [map_zero]; rfl)
        map_add' := fun x y => Subtype.ext (by
          change (σE (⟨x.1, hNK_le x.2⟩ + ⟨y.1, hNK_le y.2⟩) : M) = _; rw [map_add]; rfl)
        commutes' := fun r => Subtype.ext (congrArg (Subtype.val : NE → M) (σE.commutes ⟨r.1, hKE r.2⟩)) }
    let σ_res : NK₁ ≃ₐ[↥K₁] NK₁ :=
      AlgEquiv.ofBijective σ_res_hom ⟨σ_res_hom.injective, σ_res_hom.toLinearMap.surjective_of_injective σ_res_hom.injective⟩
    have hres_ne : σ_res ≠ 1 := by
      intro h1
      apply hσE_ne
      apply AlgEquiv.ext; intro y
      let fixS : Subfield M :=
        { carrier := {w : M | ∃ hw : w ∈ NE, σE ⟨w, hw⟩ = ⟨w, hw⟩}
          mul_mem' := fun {x y} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨NE.mul_mem hx hy, by
            have hm : (⟨x * y, NE.mul_mem hx hy⟩ : NE) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
            rw [hm, map_mul, hx', hy']⟩
          one_mem' := ⟨NE.one_mem, map_one σE⟩
          add_mem' := fun {x y} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨NE.add_mem hx hy, by
            have ha : (⟨x + y, NE.add_mem hx hy⟩ : NE) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
            rw [ha, map_add, hx', hy']⟩
          zero_mem' := ⟨NE.zero_mem, map_zero σE⟩
          neg_mem' := fun {x} ⟨hx, hx'⟩ => ⟨NE.neg_mem hx, by
            have hn : (⟨-x, NE.neg_mem hx⟩ : NE) = -⟨x, hx⟩ := rfl
            rw [hn, map_neg, hx']⟩
          inv_mem' := fun {x} ⟨hx, hx'⟩ => ⟨NE.inv_mem hx, by
            have hi : (⟨x⁻¹, NE.inv_mem hx⟩ : NE) = (⟨x, hx⟩ : NE)⁻¹ := rfl
            rw [hi, map_inv₀, hx']⟩ }
      have hN_fix : N ≤ fixS := fun w hw => ⟨le_sup_left (a := N) (b := E) hw,
        Subtype.ext (congrArg (fun f : NK₁ ≃ₐ[↥K₁] NK₁ => (f ⟨w, hw⟩ : M)) h1)⟩
      have hE_fix : E ≤ fixS := fun w hw => ⟨le_sup_right (a := N) (b := E) hw, σE.commutes ⟨w, hw⟩⟩
      obtain ⟨_, hy'⟩ := (sup_le hN_fix hE_fix : N ⊔ E ≤ fixS) y.2
      exact hy'
    have hres_eq : σ_res = σK := by
      rcases hperm2 (eqGK σ_res) with h1 | hsw
      · exact absurd (eqGK.injective (h1.trans (map_one eqGK).symm)) hres_ne
      · exact eqGK.injective (hsw.trans (eqGK.apply_symm_apply _).symm)
    intro a ha
    exact congrArg (fun f : NK₁ ≃ₐ[↥K₁] NK₁ => (f ⟨a, s.hHN ha⟩ : M)) hres_eq
  refine ⟨τH, hτH_fix, hτH_ne, hτH_inv, hnorm_mem, ?_⟩
  intro a b w ha _ hb hb0 hw heq
  let wE : ↥(H ⊔ E) := ⟨w, hw⟩
  let s' : M := w * (τE wE : M) / b
  have hτE_b : (τE ⟨b, le_sup_right (a := H) (b := E) hb⟩ : M) = b :=
    congrArg (Subtype.val : NE → M) (σE.commutes ⟨b, hb⟩)
  have hτw2 : (τE wE : M) ^ 2 = (τH ⟨a, ha⟩ : M) * b := by
    have hel : wE ^ 2 = ⟨a, le_sup_left (a := H) (b := E) ha⟩ * ⟨b, le_sup_right (a := H) (b := E) hb⟩ :=
      Subtype.ext heq
    have h1 := congrArg (fun q => (τE q : M)) hel
    rw [map_pow, map_mul, Subfield.coe_mul, hτE_on_H a ha, hτE_b] at h1
    exact h1
  have hs'2 : s' ^ 2 = a * (τH ⟨a, ha⟩ : M) := by
    dsimp only [s']
    rw [div_pow, mul_pow, heq, hτw2]
    field_simp [hb0]
  have hs'_mem_HE : s' ∈ H ⊔ E :=
    (H ⊔ E).div_mem ((H ⊔ E).mul_mem hw (τE wE).2) (le_sup_right (a := H) (b := E) hb)
  have hs'_fix : σE (eHE ⟨s', hs'_mem_HE⟩) = eHE ⟨s', hs'_mem_HE⟩ := by
    have h1 : τE ⟨s', hs'_mem_HE⟩ = ⟨s', hs'_mem_HE⟩ := by
      have hel : (⟨s', hs'_mem_HE⟩ : ↥(H ⊔ E)) = wE * τE wE / ⟨b, le_sup_right (a := H) (b := E) hb⟩ := rfl
      rw [hel, map_div₀, map_mul]
      have hinv : τE (τE wE) = wE := Subtype.ext (congrArg (Subtype.val : NE → M) (hσE_inv (eHE wE)))
      have hfb : τE ⟨b, le_sup_right (a := H) (b := E) hb⟩ = ⟨b, le_sup_right (a := H) (b := E) hb⟩ :=
        Subtype.ext hτE_b
      rw [hinv, hfb, mul_comm (τE wE) wE]
    exact Subtype.ext (congrArg (Subtype.val : ↥(H ⊔ E) → M) h1)
  have hs'_bot : eHE ⟨s', hs'_mem_HE⟩ ∈ (⊥ : IntermediateField (↥E) NE) := by
    rw [← IsGalois.fixedField_top (F := ↥E) (E := NE), IntermediateField.mem_fixedField_iff]
    intro σ _
    rcases hperm2 (eqGE σ) with h1 | hsw
    · have hσ1 : σ = 1 := eqGE.injective (h1.trans (map_one eqGE).symm)
      rw [hσ1]; rfl
    · have hσs : σ = σE := eqGE.injective (hsw.trans (eqGE.apply_symm_apply _).symm)
      rw [hσs]; exact hs'_fix
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hs'_bot
  have h1 : (r : M) = s' := congrArg (Subtype.val : NE → M) hr
  exact ⟨s', h1 ▸ r.2, hs'2⟩

end QuadInvolutionHelper

section PairHelpers

variable {Label : Type} {S : WordSystem Label} {M : Type} [Field M] [CharZero M]
  (rm : ReducedWordModel S M)

/-- Transport `rm.two_sheet_even_val` cleanly across field equalities `P₀ = field (headPath p)` and
`P₁ = field (tailPath p)` with zero dependent-motive rewrites. -/
theorem two_sheet_even_val_transport {m₁ m₂ : Letter Label} (p_pair : rm.Path [m₁, m₂])
    {e : ℕ} {he : 3 ≤ e} (he4 : 4 ≤ e) (hml : m₁.label = m₂.label)
    (hm : S.kind m₁.label = .nonquadric e he)
    {L₁ : rm.Cut} {P₀ P₁ : Subfield M}
    (hL₁ : rm.endCut (rm.headPath p_pair) = L₁)
    (hP₀ : rm.field (rm.headPath p_pair) = P₀)
    (hP₁ : rm.field (rm.tailPath p_pair) = P₁)
    (hLP₀ : rm.lineF L₁ ≤ P₀)
    {b₁ : M} (hb₁ : b₁ ∈ P₁)
    (hb₁_form : b₁ ∈ rm.lineF (rm.endCut p_pair) ∨ ∃ γ ∈ rm.lineF L₁, b₁ = rm.signClass m₁.label (rm.endCut p_pair) * γ) :
    ∀ (τ : ↥(P₀ ⊔ P₁) ≃+* ↥(P₀ ⊔ P₁)),
      (∀ x (hx : x ∈ rm.lineF L₁), (τ ⟨x, le_sup_left (a := P₀) (b := P₁) (hLP₀ hx)⟩ : M) = x) →
      (∀ z, τ (τ z) = z) →
      (∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₁ → (τ z : M) ∈ P₀) →
      (∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₀ → (τ z : M) ∈ P₁) →
      ∀ v : ↥(P₀ ⊔ P₁), (v : M) ^ 2 = (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) * b₁ →
        τ v = v := by
  subst hL₁; subst hP₀; subst hP₁
  exact rm.two_sheet_even_val p_pair e he he4 hml hm b₁ hb₁ hb₁_form

/-- `pair_exchange_sign` lifted to `signProd` (in both directions `L₀ → L₂` and `L₂ → L₀`),
with clean transport across `P₀ = field (headPath p)` and `P₁ = field (tailPath p)`. -/
theorem pair_exchange_signProd {m₁ m₂ : Letter Label} (p : rm.Path [m₁, m₂])
    {e : ℕ} {he : 3 ≤ e} (he4 : 4 ≤ e) (hml : m₁.label = m₂.label)
    (hm : S.kind m₁.label = .nonquadric e he)
    {L₁ : rm.Cut} {P₀ P₁ : Subfield M}
    (hL₁ : rm.endCut (rm.headPath p) = L₁)
    (hP₀ : rm.field (rm.headPath p) = P₀)
    (hP₁ : rm.field (rm.tailPath p) = P₁)
    (hLP₀ : rm.lineF L₁ ≤ P₀)
    (τ : ↥(P₀ ⊔ P₁) ≃+* ↥(P₀ ⊔ P₁))
    (hτ_K : ∀ x (hx : x ∈ rm.lineF L₁), (τ ⟨x, le_sup_left (a := P₀) (b := P₁) (hLP₀ hx)⟩ : M) = x)
    (hτ_inv : ∀ z, τ (τ z) = z)
    (hτ_10 : ∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₁ → (τ z : M) ∈ P₀)
    (hτ_01 : ∀ z : ↥(P₀ ⊔ P₁), (z : M) ∈ P₀ → (τ z : M) ∈ P₁)
    (xs : List Label) (hxs_alg : ∀ A ∈ xs, S.kind A ≠ .nonalgebraic) :
    ∀ (hL₀_mem : signProd (fun A => rm.signClass A (rm.startCut p)) xs ∈ P₀ ⊔ P₁)
      (hL₂_mem : signProd (fun A => rm.signClass A (rm.endCut p)) xs ∈ P₀ ⊔ P₁),
      (τ ⟨signProd (fun A => rm.signClass A (rm.startCut p)) xs, hL₀_mem⟩ : M) =
        signProd (fun A => rm.signClass A (rm.endCut p)) xs ∧
      (τ ⟨signProd (fun A => rm.signClass A (rm.endCut p)) xs, hL₂_mem⟩ : M) =
        signProd (fun A => rm.signClass A (rm.startCut p)) xs := by
  subst hL₁; subst hP₀; subst hP₁
  have hsingle : ∀ (A : Label) (hA : S.kind A ≠ .nonalgebraic)
      (hAmem : rm.signClass A (rm.startCut p) ∈ rm.field (rm.headPath p) ⊔ rm.field (rm.tailPath p)),
      (τ ⟨rm.signClass A (rm.startCut p), hAmem⟩ : M) = rm.signClass A (rm.endCut p) :=
    fun A hA _ => rm.pair_exchange_sign p e he he4 hml hm τ hτ_K hτ_inv hτ_10 hτ_01 A hA
  intro hL₀_mem hL₂_mem
  have hfwd : ∀ (ys : List Label) (hys : ∀ A ∈ ys, S.kind A ≠ .nonalgebraic)
      (hymem : signProd (fun A => rm.signClass A (rm.startCut p)) ys ∈
        rm.field (rm.headPath p) ⊔ rm.field (rm.tailPath p)),
      (τ ⟨signProd (fun A => rm.signClass A (rm.startCut p)) ys, hymem⟩ : M) =
        signProd (fun A => rm.signClass A (rm.endCut p)) ys := by
    intro ys
    induction ys with
    | nil => intro _ _; change (τ 1 : M) = 1; rw [map_one]; rfl
    | cons A ys ih =>
      intro hys hymem
      have hA := hys A List.mem_cons_self
      have hys' : ∀ B ∈ ys, S.kind B ≠ .nonalgebraic := fun B hB => hys B (List.mem_cons_of_mem A hB)
      have hAmem : rm.signClass A (rm.startCut p) ∈ rm.field (rm.headPath p) ⊔ rm.field (rm.tailPath p) :=
        le_sup_left (a := rm.field (rm.headPath p)) (b := rm.field (rm.tailPath p)) (rm.start_le (rm.headPath p)
          (rm.headPath_start p ▸ rm.signClass_mem A (rm.startCut p) hA))
      have hysmem : signProd (fun B => rm.signClass B (rm.startCut p)) ys ∈
          rm.field (rm.headPath p) ⊔ rm.field (rm.tailPath p) :=
        le_sup_left (a := rm.field (rm.headPath p)) (b := rm.field (rm.tailPath p)) (rm.start_le (rm.headPath p)
          (rm.headPath_start p ▸ rm.signProd_mem (rm.startCut p) hys'))
      have h1 := hsingle A hA hAmem
      have h2 := ih hys' hysmem
      have hm_el : (⟨signProd (fun B => rm.signClass B (rm.startCut p)) (A :: ys), hymem⟩ :
          ↥(rm.field (rm.headPath p) ⊔ rm.field (rm.tailPath p))) =
          ⟨rm.signClass A (rm.startCut p), hAmem⟩ *
          ⟨signProd (fun B => rm.signClass B (rm.startCut p)) ys, hysmem⟩ := rfl
      rw [hm_el, map_mul, Subfield.coe_mul]
      exact congrArg₂ (· * ·) h1 h2
  have hf := hfwd xs hxs_alg hL₀_mem
  refine ⟨hf, ?_⟩
  have hinv := congrArg (fun q => (τ q : M))
    (Subtype.ext hf :
      τ ⟨signProd (fun A => rm.signClass A (rm.startCut p)) xs, hL₀_mem⟩ =
        ⟨signProd (fun A => rm.signClass A (rm.endCut p)) xs, hL₂_mem⟩)
  rw [hτ_inv] at hinv
  exact hinv.symm

/-- Unified exclusion of the quartic further-repetition class `δ_M(L₂) * γ` (`γ ∈ lineF L₁ˣ`)
on a repeated nonquadric pair `[m₁, m₂]` (`e ≥ 4`) via `two_sheet_descent` + `no_self_transfer` +
`quartic_sign_test` (§12.3 line 3215 & §12.4 line 3283). -/
theorem two_sheet_quartic_contradiction {m₁ m₂ : Letter Label} (p_pair : rm.Path [m₁, m₂])
    {e : ℕ} {he : 3 ≤ e} (he4 : 4 ≤ e) (hml : m₁.label = m₂.label)
    (hm : S.kind m₁.label = .nonquadric e he)
    {a₀ γ w : M}
    (ha₀ : a₀ ∈ rm.field (rm.headPath p_pair)) (ha₀_ne : a₀ ≠ 0)
    (hγ : γ ∈ rm.lineF (rm.endCut (rm.headPath p_pair))) (hγ0 : γ ≠ 0)
    (hw : w ∈ rm.field (rm.headPath p_pair) ⊔ rm.field (rm.tailPath p_pair))
    (hw2 : w ^ 2 = a₀ * (rm.signClass m₁.label (rm.endCut p_pair) * γ)) :
    False := by
  let p₀ := rm.headPath p_pair
  let p₁ := rm.tailPath p_pair
  let L₁ := rm.endCut p₀
  let L₂ := rm.endCut p_pair
  let P₀ := rm.field p₀
  let P₁ := rm.field p₁
  have hL₂_eq : rm.endCut p₁ = L₂ := rm.tailPath_end p_pair
  have hL₁_p1 : rm.startCut p₁ = L₁ := (rm.head_tail_mid p_pair).symm
  have hsp := rm.pair_nonquad_split p_pair e he hml hm
  have hδ₂_mem : rm.signClass m₁.label L₂ ∈ P₁ :=
    rm.end_le p₁ (hL₂_eq.symm ▸ rm.signClass_mem m₁.label L₂ (by rw [hm]; intro hc; cases hc))
  have hδ₂_ne : rm.signClass m₁.label L₂ ≠ 0 :=
    rm.signClass_ne m₁.label L₂ (by rw [hm]; intro hc; cases hc)
  let b₁ : M := rm.signClass m₁.label L₂ * γ
  have hb₁ : b₁ ∈ P₁ := P₁.mul_mem hδ₂_mem (rm.start_le p₁ (hL₁_p1.symm ▸ hγ))
  have hb₁_ne : b₁ ≠ 0 := mul_ne_zero hδ₂_ne hγ0
  have hexch := rm.two_sheet_even_val p_pair e he he4 hml hm b₁ hb₁ (Or.inr ⟨γ, hγ, rfl⟩)
  rcases hsp.two_sheet_descent he4 ha₀ ha₀_ne hb₁ hb₁_ne hw hw2 hexch with
    ⟨C, hCK, hC0, _, hsq_P₁⟩ | ⟨heq4, τ, hτ_K, hτ_inv, hτ_10, hτ_01, _, hsq_P₀⟩
  · have hsq_δ₂ : SqEq P₁ (rm.signClass m₁.label L₂) (C * γ) := by
      have h1 := sqEq_mul hsq_P₁ (sqEq_refl P₁ γ)
      have h2 : SqEq P₁ (rm.signClass m₁.label L₂) (b₁ * γ) := by
        refine ⟨γ⁻¹, P₁.inv_mem (rm.start_le p₁ (hL₁_p1.symm ▸ hγ)), inv_ne_zero hγ0, ?_⟩
        dsimp only [b₁]; field_simp [hγ0]
      exact sqEq_trans h2 h1
    let p₁rev : rm.Path [Letter.rev S m₂] := rm.rev p₁
    have hst : rm.startCut p₁rev = L₂ := (rm.rev_start p₁).trans hL₂_eq
    have hen : rm.endCut p₁rev = L₁ := (rm.rev_end p₁).trans hL₁_p1
    have hfd : rm.field p₁rev = P₁ := rm.rev_field p₁
    exact rm.no_self_transfer p₁rev (by simpa [← hml] using hm)
      ⟨C * γ, hen.symm ▸ (rm.lineF L₁).mul_mem hCK hγ, mul_ne_zero hC0 hγ0,
        by rwa [hfd, hst, Letter.rev_label, ← hml]⟩
  · subst heq4
    have hw_ne : w ≠ 0 := fun h0 => mul_ne_zero ha₀_ne hb₁_ne (by rw [← hw2, h0]; ring)
    have hsq_ab : SqEq (P₀ ⊔ P₁) (a₀ * b₁) 1 := ⟨w, hw, hw_ne, by rw [hw2, mul_one]⟩
    have hsq_prod : SqEq (P₀ ⊔ P₁) (rm.signClass m₁.label L₁ * (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) * b₁) 1 :=
      sqEq_trans (sqEq_symm (sqEq_mul (sqEq_mono le_sup_left hsq_P₀) (sqEq_refl (P₀ ⊔ P₁) b₁))) hsq_ab
    have hτb₁ : (τ ⟨b₁, le_sup_right (a := P₀) (b := P₁) hb₁⟩ : M) =
        (τ ⟨rm.signClass m₁.label L₂, le_sup_right (a := P₀) (b := P₁) hδ₂_mem⟩ : M) * γ := by
      have hel : (⟨b₁, le_sup_right (a := rm.field (rm.splitL (W₁ := [m₁]) (W₂ := [m₂]) p_pair))
            (b := rm.field (rm.splitR (W₁ := [m₁]) (W₂ := [m₂]) p_pair)) hb₁⟩ :
            ↥(rm.field (rm.splitL (W₁ := [m₁]) (W₂ := [m₂]) p_pair) ⊔
              rm.field (rm.splitR (W₁ := [m₁]) (W₂ := [m₂]) p_pair))) =
          ⟨rm.signClass m₁.label L₂, le_sup_right (a := P₀) (b := P₁) hδ₂_mem⟩ *
          ⟨γ, le_sup_left (a := P₀) (b := P₁) (rm.end_le p₀ hγ)⟩ := rfl
      have h1 := congrArg (fun q => (τ q : M)) hel
      rw [map_mul, Subfield.coe_mul, hτ_K γ hγ] at h1
      exact h1
    rw [hτb₁] at hsq_prod
    have hcancel : SqEq (P₀ ⊔ P₁)
        (rm.signClass m₁.label L₁ *
          (τ ⟨rm.signClass m₁.label L₂, le_sup_right (a := P₀) (b := P₁) hδ₂_mem⟩ : M) *
          rm.signClass m₁.label L₂) 1 := by
      have hmul_eq : rm.signClass m₁.label L₁ *
          ((τ ⟨rm.signClass m₁.label L₂, le_sup_right (a := P₀) (b := P₁) hδ₂_mem⟩ : M) * γ) * b₁ =
          γ ^ 2 * (rm.signClass m₁.label L₁ *
            (τ ⟨rm.signClass m₁.label L₂, le_sup_right (a := P₀) (b := P₁) hδ₂_mem⟩ : M) *
            rm.signClass m₁.label L₂) := by dsimp only [b₁]; ring
      rw [hmul_eq] at hsq_prod
      have hsq_γ : SqEq (P₀ ⊔ P₁)
          (rm.signClass m₁.label L₁ *
            (τ ⟨rm.signClass m₁.label L₂, le_sup_right (a := P₀) (b := P₁) hδ₂_mem⟩ : M) *
            rm.signClass m₁.label L₂)
          (γ ^ 2 * (rm.signClass m₁.label L₁ *
            (τ ⟨rm.signClass m₁.label L₂, le_sup_right (a := P₀) (b := P₁) hδ₂_mem⟩ : M) *
            rm.signClass m₁.label L₂)) :=
        ⟨γ⁻¹, (P₀ ⊔ P₁).inv_mem (le_sup_left (a := P₀) (b := P₁) (rm.end_le p₀ hγ)), inv_ne_zero hγ0,
          by field_simp [hγ0]⟩
      exact sqEq_trans hsq_γ hsq_prod
    exact rm.quartic_sign_test p_pair he hml hm τ hτ_K hτ_inv hτ_10 hτ_01
      (le_sup_right (a := P₀) (b := P₁) hδ₂_mem) hcancel

/-- Ordinary one-sheet descent when a leading nonquadric `m` is unavailable in `U`. -/
theorem nonquad_one_sheet_descent_unavail {m : Letter Label} {U : List (Letter Label)}
    (p : rm.Path (m :: U)) {e : ℕ} {he : 3 ≤ e}
    (hm : S.kind m.label = .nonquadric e he)
    (hnotav : ¬ AvailableAtFront S m.label U)
    (hFree : NonalgFreeAt rm U.length) (hAlg : AlgSplitAt rm U.length)
    (hOpp : OppEndsAt rm (m :: U).length)
    (hdisj : ∀ z : M, z ∈ rm.splitF m (rm.endCut (rm.headPath p)) →
      z ∈ rm.field (rm.tailPath p) → z ∈ rm.lineF (rm.endCut (rm.headPath p)))
    {a₀ b w : M}
    (ha₀ : a₀ ∈ rm.field (rm.headPath p)) (ha₀_ne : a₀ ≠ 0)
    (hb : b ∈ rm.field (rm.tailPath p)) (hb_ne : b ≠ 0)
    (hw : w ∈ rm.field p) (heq : w ^ 2 = a₀ * b) :
    ∃ c ∈ rm.lineF (rm.endCut (rm.headPath p)), c ≠ 0 ∧
      SqEq (rm.field (rm.headPath p)) a₀ c ∧ SqEq (rm.field (rm.tailPath p)) b c := by
  let p_nil : rm.Path (m :: ([] ++ U)) := p
  have hno_exc : ∀ k (hk : k < U.length),
      ¬ (m.label = U[k].label ∧ ∀ x ∈ [] ++ U.take k, S.Interch m.label x.label) := by
    intro k hk ⟨hmlk, hinter⟩
    apply hnotav
    rw [availableAtFront_iff_canMoveFront]
    refine ⟨U.take k, U[k], U.drop (k + 1), ?_, hmlk.symm, fun y hy => hinter y hy⟩
    conv_lhs => rw [← List.take_append_drop k U, List.drop_eq_getElem_cons hk]
  obtain ⟨E, hE0, hEfull, hEmono, hEsteps⟩ :=
    build_admissible_tower rm p_nil (by rw [hm]; intro hc; cases hc)
      (by rw [List.length_nil, Nat.zero_add]; exact hFree)
      (by rw [List.length_nil, Nat.zero_add]; exact hAlg)
      (by rw [List.length_nil, Nat.add_zero, Nat.add_comm]; exact hOpp) hno_exc
  dsimp only at hE0 hEfull hEsteps
  have hP0_nil : rm.field (rm.splitL (W₁ := []) (W₂ := U) (rm.tailPath p)) =
      rm.lineF (rm.endCut (rm.headPath p)) := by
    have hnil := (rm.nil_spec (rm.splitL (W₁ := []) (W₂ := U) (rm.tailPath p))).2
    rw [hnil, rm.splitL_start, ← rm.head_tail_mid p]
  have hR_nil : rm.field (rm.splitR (W₁ := []) (W₂ := U) (rm.tailPath p)) =
      rm.field (rm.tailPath p) := by
    have hsf := rm.split_field (W₁ := []) (W₂ := U) (rm.tailPath p)
    rw [hP0_nil] at hsf
    have hle : rm.lineF (rm.endCut (rm.headPath p)) ≤ rm.field (rm.splitR (W₁ := []) (W₂ := U) (rm.tailPath p)) := by
      have hm1 : rm.startCut (rm.splitR (W₁ := []) (W₂ := U) (rm.tailPath p)) = rm.endCut (rm.headPath p) := by
        rw [← rm.split_mid (W₁ := []) (W₂ := U) (rm.tailPath p),
          ← (rm.nil_spec (rm.splitL (W₁ := []) (W₂ := U) (rm.tailPath p))).1,
          rm.splitL_start, ← rm.head_tail_mid p]
      rw [← hm1]; exact rm.start_le _
    exact (sup_eq_right.mpr hle).symm.trans hsf.symm
  have hE0' : E 0 = rm.lineF (rm.endCut (rm.headPath p)) := hE0.trans hP0_nil
  have hEfull' : E U.length = rm.field (rm.tailPath p) := by
    rw [hEfull, hP0_nil, hR_nil]
    have hle : rm.lineF (rm.endCut (rm.headPath p)) ≤ rm.field (rm.tailPath p) := by
      rw [rm.head_tail_mid p]; exact rm.start_le _
    exact sup_eq_right.mpr hle
  have hs := rm.single_alg_split_right (rm.headPath p) (by rw [hm]; intro hc; cases hc)
  rw [hm] at hs
  have hN_eq : rm.splitF m (rm.endCut (rm.headPath p)) ⊔ rm.field (rm.splitL (W₁ := []) (W₂ := U) (rm.tailPath p)) =
      rm.splitF m (rm.endCut (rm.headPath p)) := by
    rw [hP0_nil]; exact sup_eq_left.mpr (hs.hEH.trans hs.hHN)
  rw [hN_eq] at hEsteps
  have hb_E : b ∈ E U.length := by rwa [hEfull']
  have hdisj_E : ∀ z : M, z ∈ rm.splitF m (rm.endCut (rm.headPath p)) → z ∈ E U.length →
      z ∈ rm.lineF (rm.endCut (rm.headPath p)) := fun z hzN hzE => hdisj z hzN (hEfull' ▸ hzE)
  obtain ⟨c, hcK, hc0, hsq1, hsq2⟩ :=
    hs.one_sheet_tower he hE0' hEmono hdisj_E hEsteps ha₀ ha₀_ne hb_E hb_ne
      (by rw [hEfull', ← rm.head_tail_field p]; exact hw) heq
  rw [hEfull'] at hsq2
  exact ⟨c, hcK, hc0, hsq1, hsq2⟩

/-- Residual one-sheet descent (`e ≥ 4`) for `p : Path (m₁ :: m₂ :: R)` with `m₁.label = m₂.label`
over the residual `S_{e-1}` group above `P₁`. -/
theorem nonquad_residual_descent_ge4 {m₁ m₂ : Letter Label} {R : List (Letter Label)}
    (p : rm.Path (m₁ :: m₂ :: R)) {e : ℕ} {he : 3 ≤ e} (he4 : 4 ≤ e)
    (hml : m₁.label = m₂.label) (hm : S.kind m₁.label = .nonquadric e he)
    (hFree : NonalgFreeAt rm (m₂ :: R).length) (hAlg : AlgSplitAt rm (m₂ :: R).length)
    (hOpp : OppEndsAt rm (m₁ :: m₂ :: R).length)
    (hdisj₁ : ∀ z : M, z ∈ rm.splitF m₁ (rm.endCut (rm.headPath p)) →
      z ∈ rm.field (rm.tailPath p) → z ∈ rm.field (rm.headPath (rm.tailPath p)))
    {a₀ b w : M}
    (ha₀ : a₀ ∈ rm.field (rm.headPath p)) (ha₀_ne : a₀ ≠ 0)
    (hb : b ∈ rm.field (rm.tailPath p)) (hb_ne : b ≠ 0)
    (hw : w ∈ rm.field p) (heq : w ^ 2 = a₀ * b) :
    let P₀ := rm.field (rm.headPath p)
    let P₁ := rm.field (rm.headPath (rm.tailPath p))
    ∃ b₁ ∈ P₁, b₁ ≠ 0 ∧ SqEq (P₀ ⊔ P₁) a₀ b₁ ∧ SqEq (rm.field (rm.tailPath p)) b b₁ := by
  let p_pair_R : rm.Path (([m₁] ++ [m₂]) ++ R) := rm.castPath rfl p
  let p_pair : rm.Path [m₁, m₂] := rm.splitL p_pair_R
  have hp0_eq : rm.splitL (W₁ := [m₁]) (W₂ := [m₂]) p_pair = rm.headPath p := (rm.split_assocL p_pair_R).symm
  have hp1_eq : rm.splitR (W₁ := [m₁]) (W₂ := [m₂]) p_pair = rm.headPath (rm.tailPath p) := (rm.split_assocM p_pair_R).symm
  have hsp_raw := rm.pair_nonquad_split p_pair e he hml hm
  have hsp : SymSplitPair (rm.lineF (rm.endCut (rm.headPath p)))
      (rm.field (rm.headPath p)) (rm.field (rm.headPath (rm.tailPath p)))
      (rm.splitF m₁ (rm.endCut (rm.headPath p))) e (rm.signClass m₁.label (rm.endCut (rm.headPath p))) := by
    simpa only [hp0_eq, hp1_eq] using hsp_raw
  have hres_s := hsp.residual
  let p_mR : rm.Path (m₁ :: ([m₂] ++ R)) := p
  have hno_exc : ∀ k (hk : k < R.length),
      ¬ (m₁.label = R[k].label ∧ ∀ x ∈ [m₂] ++ R.take k, S.Interch m₁.label x.label) := by
    rintro k _ ⟨_, hinter⟩
    exact S.interch_irrefl m₁.label (hml ▸ hinter m₂ List.mem_cons_self)
  have hlen1 : ([m₂]).length + R.length = (m₂ :: R).length := by simp; omega
  have hlen2 : 1 + ([m₂]).length + R.length = (m₁ :: m₂ :: R).length := by simp; omega
  obtain ⟨E, hE0, hEfull, hEmono, hEsteps⟩ :=
    build_admissible_tower rm p_mR (by rw [hm]; intro hc; cases hc)
      (hlen1 ▸ hFree) (hlen1 ▸ hAlg) (hlen2 ▸ hOpp) hno_exc
  dsimp only at hE0 hEfull hEsteps
  have hEfull' : E R.length = rm.field (rm.tailPath p) :=
    hEfull.trans (rm.head_tail_field (rm.tailPath p)).symm
  have hN_eq : rm.splitF m₁ (rm.endCut (rm.headPath p_mR)) ⊔
      rm.field (rm.splitL (W₁ := [m₂]) (W₂ := R) (rm.tailPath p_mR)) =
      rm.splitF m₁ (rm.endCut (rm.headPath p)) := sup_eq_left.mpr hsp.hP₁N
  rw [hN_eq] at hEsteps
  have hP01_le_E : rm.field (rm.headPath (rm.tailPath p)) ≤ rm.field (rm.tailPath p) := by
    rw [rm.head_tail_field (rm.tailPath p)]; exact le_sup_left
  have hw_mem : w ∈ (rm.field (rm.headPath p) ⊔ rm.field (rm.headPath (rm.tailPath p))) ⊔ E R.length := by
    rw [hEfull', sup_assoc, sup_eq_right.mpr hP01_le_E, ← rm.head_tail_field p]
    exact hw
  have hb_E : b ∈ E R.length := by rwa [hEfull']
  have hdisj_E : ∀ z : M, z ∈ rm.splitF m₁ (rm.endCut (rm.headPath p)) →
      z ∈ E R.length → z ∈ rm.field (rm.headPath (rm.tailPath p)) := fun z hzN hzE =>
    hdisj₁ z hzN (hEfull' ▸ hzE)
  have ha₀_sup : a₀ ∈ rm.field (rm.headPath p) ⊔ rm.field (rm.headPath (rm.tailPath p)) :=
    le_sup_left (a := rm.field (rm.headPath p)) (b := rm.field (rm.headPath (rm.tailPath p))) ha₀
  obtain ⟨b₁, hb₁_P₁, hb₁_ne, hsq1, hsq2⟩ :=
    hres_s.one_sheet_tower (by omega) hE0 hEmono hdisj_E hEsteps ha₀_sup ha₀_ne hb_E hb_ne hw_mem heq
  rw [hEfull'] at hsq2
  exact ⟨b₁, hb₁_P₁, hb₁_ne, hsq1, hsq2⟩

end PairHelpers

section JointInductionCore

variable {Label : Type} [DecidableEq Label] {S : WordSystem Label} {M : Type} [Field M] [CharZero M]
  (rm : ReducedWordModel S M)

omit [DecidableEq Label] in
/-- Helper for `descend_nonquad_step`: contradiction in the `e = 4` pair-exchange branch when
`SqEq (field p_tail) (signClass d'.label (startCut p_tail) * f₂) (signClass c_lbl (endCut p_tail))`
for `f₂ ∈ lineF (endCut (headPath p_tail))ˣ`. -/
private theorem descend_nonquad_quartic_contra (N : ℕ) (hInd : IndAll rm N)
    {c_lbl : Label} (halg_c : S.kind c_lbl ≠ .nonalgebraic)
    {d' : Letter Label} {R : List (Letter Label)} (p_tail : rm.Path (d' :: R))
    (hlen_sub : (d' :: R).length ≤ N)
    {he : 3 ≤ 4} (hkd' : S.kind d'.label = .nonquadric 4 he)
    {f₂ : M} (hf₂_L₂ : f₂ ∈ rm.lineF (rm.endCut (rm.headPath p_tail))) (hf₂_ne : f₂ ≠ 0)
    (hsq_next2 : SqEq (rm.field p_tail)
      (rm.signClass d'.label (rm.startCut p_tail) * f₂)
      (rm.signClass c_lbl (rm.endCut p_tail))) : False := by
  let p₁ := rm.headPath p_tail
  let P₁ := rm.field p₁
  let L₁ := rm.startCut p_tail
  let L₂ := rm.endCut p₁
  let L_end := rm.endCut p_tail
  let δ_c := rm.signClass c_lbl L_end
  have hL₁_p1 : rm.startCut p₁ = L₁ := rm.headPath_start p_tail
  have halg_d' : S.kind d'.label ≠ .nonalgebraic := by rw [hkd']; intro hc; cases hc
  have hδd_L₁ : rm.signClass d'.label L₁ ∈ rm.lineF L₁ := rm.signClass_mem d'.label L₁ halg_d'
  have hδd_ne : rm.signClass d'.label L₁ ≠ 0 := rm.signClass_ne d'.label L₁ halg_d'
  let a₀' := rm.signClass d'.label L₁ * f₂
  have ha₀'_P₁ : a₀' ∈ P₁ := P₁.mul_mem (rm.start_le p₁ (hL₁_p1.symm ▸ hδd_L₁)) (rm.end_le p₁ hf₂_L₂)
  have ha₀'_ne : a₀' ≠ 0 := mul_ne_zero hδd_ne hf₂_ne
  have hδc_tail : δ_c ∈ rm.field p_tail := rm.end_le p_tail (rm.signClass_mem c_lbl L_end halg_c)
  have hδc_ne : δ_c ≠ 0 := rm.signClass_ne c_lbl L_end halg_c
  obtain ⟨z2, hz2_mem, _, hz2_eq⟩ := hsq_next2
  let w2 : M := z2 * δ_c
  have hw2_mem : w2 ∈ rm.field p_tail := (rm.field p_tail).mul_mem hz2_mem hδc_tail
  have hw2_sq : w2 ^ 2 = a₀' * δ_c := by dsimp only [w2, a₀', δ_c]; rw [mul_pow, hz2_eq]; ring
  by_cases hav_R : AvailableAtFront S d'.label R
  · obtain ⟨R₁, hswR, d'', R₂, rfl, hd''⟩ := hav_R
    let p'' : rm.Path (d' :: d'' :: R₂) := rm.swapTail hswR p_tail
    have hp''_head : rm.headPath p'' = p₁ := rm.swapTail_head hswR p_tail
    have hp''_fd : rm.field p'' = rm.field p_tail := rm.swapTail_field hswR p_tail
    have hp''_len : (d' :: d'' :: R₂).length ≤ N := by
      have := swapEquiv_length S hswR; simp only [List.length_cons] at this hlen_sub ⊢; omega
    have hdisj₂ : ∀ z : M, z ∈ rm.splitF d' (rm.endCut (rm.headPath p'')) →
        z ∈ rm.field (rm.tailPath p'') → z ∈ rm.field (rm.headPath (rm.tailPath p'')) := by
      obtain ⟨_, _, _, _, hdisj_raw⟩ := (hInd.2.1 p'' hp''_len halg_d').2
        ⟨d'' :: R₂, swapEquiv_refl S _, d'', R₂, rfl, hd''⟩
      have h1 := hdisj_raw d'' R₂ (swapEquiv_refl S _) hd''
      rwa [rm.swapTail_refl] at h1
    have hδc_tail2 : δ_c ∈ rm.field (rm.tailPath p'') := by
      have hend : rm.endCut (rm.tailPath p'') = L_end := by
        rw [rm.tailPath_end, rm.swapTail_end]
      exact rm.end_le _ (hend.symm ▸ rm.signClass_mem c_lbl L_end halg_c)
    have hlen_sub2 : (d'' :: R₂).length ≤ N := by simp at hp''_len ⊢; omega
    obtain ⟨b₂, hb₂_P₂, hb₂_ne, hsq_pair2, _⟩ :=
      nonquad_residual_descent_ge4 rm p'' le_rfl hd''.symm hkd'
        (fun q hq => hInd.1 q (hq.trans hlen_sub2))
        (fun q hq => hInd.2.1 q (hq.trans hlen_sub2))
        (fun q hq => hInd.2.2.1 q (hq.trans hp''_len))
        hdisj₂ (hp''_head.symm ▸ ha₀'_P₁) ha₀'_ne hδc_tail2 hδc_ne
        (hp''_fd.symm ▸ hw2_mem) hw2_sq
    let p_pair2_R : rm.Path (([d'] ++ [d'']) ++ R₂) := rm.castPath rfl p''
    let p_pair2 : rm.Path [d', d''] := rm.splitL p_pair2_R
    have hp20_eq : rm.splitL (W₁ := [d']) (W₂ := [d'']) p_pair2 = p₁ :=
      (rm.split_assocL p_pair2_R).symm.trans hp''_head
    have hp21_eq : rm.splitR (W₁ := [d']) (W₂ := [d'']) p_pair2 = rm.headPath (rm.tailPath p'') :=
      (rm.split_assocM p_pair2_R).symm
    let p_pair2_rev : rm.Path [Letter.rev S d'', Letter.rev S d'] :=
      rm.castPath (wordRev_append S [d'] [d'']) (rm.rev p_pair2)
    have hrev2_sp := rev_init_last rm (U := [d']) (c := d'') p_pair2
    have hrev20 : rm.headPath p_pair2_rev = rm.rev (rm.headPath (rm.tailPath p'')) :=
      hrev2_sp.1.trans (congrArg rm.rev hp21_eq)
    have hrev21 : rm.tailPath p_pair2_rev = rm.rev p₁ :=
      hrev2_sp.2.trans (congrArg rm.rev hp20_eq)
    have hrev20_fd : rm.field (rm.headPath p_pair2_rev) = rm.field (rm.headPath (rm.tailPath p'')) := by
      rw [hrev20]; exact rev_singleton_field rm _
    have hrev21_fd : rm.field (rm.tailPath p_pair2_rev) = P₁ := by
      rw [hrev21]; exact rev_singleton_field rm p₁
    have hrev20_end : rm.endCut (rm.headPath p_pair2_rev) = L₂ := by
      rw [hrev20]
      have hmid2 := rm.split_mid (W₁ := [d']) (W₂ := [d'']) p_pair2
      rw [hp20_eq, hp21_eq] at hmid2
      exact (rev_singleton_end rm _).trans hmid2.symm
    have hrev2_end : rm.endCut p_pair2_rev = L₁ := by
      have hst2 : rm.startCut p_pair2 = L₁ := by
        have h1 := rm.splitL_start (W₁ := [d']) (W₂ := [d'']) p_pair2
        rw [hp20_eq, hL₁_p1] at h1; exact h1.symm
      exact (rm.endCut_castPath _ _).trans ((rm.rev_end p_pair2).trans hst2)
    obtain ⟨zq, hzq_mem, _, hzq_eq⟩ := hsq_pair2
    have hzq_mem' : zq ∈ P₁ ⊔ rm.field (rm.headPath (rm.tailPath p'')) := by
      change zq ∈ rm.field (rm.headPath p'') ⊔ rm.field (rm.headPath (rm.tailPath p'')) at hzq_mem
      rwa [hp''_head] at hzq_mem
    let wq : M := zq * b₂
    have hwq_mem : wq ∈ rm.field (rm.headPath p_pair2_rev) ⊔ rm.field (rm.tailPath p_pair2_rev) := by
      rw [hrev20_fd, hrev21_fd, sup_comm]
      exact (P₁ ⊔ rm.field (rm.headPath (rm.tailPath p''))).mul_mem
        hzq_mem' (le_sup_right (a := P₁) (b := _) hb₂_P₂)
    have hwq2 : wq ^ 2 = b₂ * (rm.signClass (Letter.rev S d'').label (rm.endCut p_pair2_rev) * f₂) := by
      rw [Letter.rev_label, hd'', hrev2_end]
      dsimp only [wq]
      dsimp only [a₀'] at hzq_eq
      rw [mul_pow, hzq_eq]; ring
    exact two_sheet_quartic_contradiction rm p_pair2_rev le_rfl (by simpa using hd'')
      (by simpa [hd''] using hkd')
      (hrev20_fd.symm ▸ hb₂_P₂) hb₂_ne (hrev20_end.symm ▸ hf₂_L₂) hf₂_ne hwq_mem hwq2
  · have hdisj₂ := ((hInd.2.1 p_tail hlen_sub halg_d').1 hav_R).2
    have hδc_ER' : δ_c ∈ rm.field (rm.tailPath p_tail) := by
      have hend : rm.endCut (rm.tailPath p_tail) = L_end := rm.tailPath_end p_tail
      exact rm.end_le _ (hend.symm ▸ rm.signClass_mem c_lbl L_end halg_c)
    have hlen_R : R.length ≤ N := by simp at hlen_sub ⊢; omega
    obtain ⟨C₂, hC₂_L₂, hC₂_ne, hsq_a0', _⟩ :=
      nonquad_one_sheet_descent_unavail rm p_tail hkd' hav_R
        (fun q hq => hInd.1 q (hq.trans hlen_R))
        (fun q hq => hInd.2.1 q (hq.trans hlen_R))
        (fun q hq => hInd.2.2.1 q (hq.trans hlen_sub))
        hdisj₂ ha₀'_P₁ ha₀'_ne hδc_ER' hδc_ne hw2_mem hw2_sq
    have hsq_self : SqEq P₁ (rm.signClass d'.label (rm.startCut p₁)) (C₂ * f₂) := by
      rw [hL₁_p1]
      have h1 := sqEq_mul hsq_a0' (sqEq_refl P₁ f₂)
      have h2 : SqEq P₁ (rm.signClass d'.label L₁) (a₀' * f₂) :=
        ⟨f₂⁻¹, P₁.inv_mem (rm.end_le p₁ hf₂_L₂), inv_ne_zero hf₂_ne, by dsimp only [a₀']; field_simp [hf₂_ne]⟩
      exact sqEq_trans h2 h1
    exact rm.no_self_transfer p₁ hkd'
      ⟨C₂ * f₂, (rm.lineF L₂).mul_mem hC₂_L₂ hf₂_L₂, mul_ne_zero hC₂_ne hf₂_ne, hsq_self⟩

omit [DecidableEq Label] in
/-- Helper for `propagate_sign_sum`: descending `f₀ = signProd (signClass · L₀) xs` across a
leading nonquadric `d` (`S.kind d.label = .nonquadric e he`) to some `C ∈ lineF L₁ˣ` (§12.3). -/
private theorem descend_nonquad_step (N : ℕ) (hInd : IndAll rm N)
    {c_lbl : Label} (halg_c : S.kind c_lbl ≠ .nonalgebraic)
    {d : Letter Label} {U : List (Letter Label)} (pJ : rm.Path (d :: U))
    (hJ_leN : (d :: U).length ≤ N)
    {e : ℕ} {he : 3 ≤ e} (hkd : S.kind d.label = .nonquadric e he)
    {xs : List Label} (hxs_alg : ∀ A ∈ xs, S.kind A ≠ .nonalgebraic)
    (hsq : SqEq (rm.field pJ)
      (signProd (fun A => rm.signClass A (rm.startCut pJ)) xs)
      (rm.signClass c_lbl (rm.endCut pJ))) :
    ∃ C ∈ rm.lineF (rm.endCut (rm.headPath pJ)), C ≠ 0 ∧
      SqEq (rm.field (rm.headPath pJ))
        (signProd (fun A => rm.signClass A (rm.startCut pJ)) xs) C := by
  let p_d := rm.headPath pJ
  let p_U := rm.tailPath pJ
  let L₀ := rm.startCut pJ
  let L₁ := rm.endCut p_d
  let L_end := rm.endCut pJ
  let H_d := rm.field p_d
  let E_U := rm.field p_U
  have hL₀_d : rm.startCut p_d = L₀ := rm.headPath_start pJ
  have hLend_U : rm.endCut p_U = L_end := rm.tailPath_end pJ
  have hfpJ : rm.field pJ = H_d ⊔ E_U := rm.head_tail_field pJ
  let f₀ := signProd (fun A => rm.signClass A L₀) xs
  let δ_c := rm.signClass c_lbl L_end
  have hf₀_H : f₀ ∈ H_d := rm.start_le p_d (hL₀_d.symm ▸ rm.signProd_mem L₀ hxs_alg)
  have hf₀_ne : f₀ ≠ 0 := rm.signProd_ne L₀ hxs_alg
  have hδc_EU : δ_c ∈ E_U := rm.end_le p_U (hLend_U.symm ▸ rm.signClass_mem c_lbl L_end halg_c)
  have hδc_ne : δ_c ≠ 0 := rm.signClass_ne c_lbl L_end halg_c
  have halg_d : S.kind d.label ≠ .nonalgebraic := by rw [hkd]; intro hc; cases hc
  obtain ⟨z_sq, hz_mem, _, hz_eq⟩ := hsq
  let w : M := z_sq * δ_c
  have hw_mem : w ∈ rm.field pJ :=
    (rm.field pJ).mul_mem hz_mem (hfpJ.symm ▸ le_sup_right (a := H_d) (b := E_U) hδc_EU)
  have hw2 : w ^ 2 = f₀ * δ_c := by dsimp only [w, f₀, δ_c]; rw [mul_pow, hz_eq]; ring
  by_cases hav_d : AvailableAtFront S d.label U
  · obtain ⟨U', hswU, d', R, rfl, hd'⟩ := hav_d
    let p' : rm.Path (d :: d' :: R) := rm.swapTail hswU pJ
    have hp'_head : rm.headPath p' = p_d := rm.swapTail_head hswU pJ
    have hp'_tail_fd : rm.field (rm.tailPath p') = E_U := rm.swapTail_tail_field hswU pJ
    have hp'_fd : rm.field p' = rm.field pJ := rm.swapTail_field hswU pJ
    have hp'_end : rm.endCut p' = L_end := rm.swapTail_end hswU pJ
    have hp'_len : (d :: d' :: R).length ≤ N := by
      have := swapEquiv_length S hswU; simp only [List.length_cons] at this hJ_leN ⊢; omega
    have hdisj₁ : ∀ z : M, z ∈ rm.splitF d (rm.endCut (rm.headPath p')) →
        z ∈ rm.field (rm.tailPath p') → z ∈ rm.field (rm.headPath (rm.tailPath p')) := by
      obtain ⟨_, _, _, _, hdisj_raw⟩ := (hInd.2.1 p' hp'_len halg_d).2
        ⟨d' :: R, swapEquiv_refl S _, d', R, rfl, hd'⟩
      have h1 := hdisj_raw d' R (swapEquiv_refl S _) hd'
      rwa [rm.swapTail_refl] at h1
    by_cases he3 : e = 3
    · subst he3
      have hδc_ER : δ_c ∈ rm.field (rm.tailPath (rm.tailPath p')) := by
        have hend : rm.endCut (rm.tailPath (rm.tailPath p')) = L_end := by
          rw [rm.tailPath_end, rm.tailPath_end, hp'_end]
        exact rm.end_le _ (hend.symm ▸ rm.signClass_mem c_lbl L_end halg_c)
      have hsub : (d' :: R).length ≤ N := by simp at hp'_len ⊢; omega
      have hrc := residual_cubic_descent rm p' he hd'.symm hkd
        (⟨fun q hq => hInd.1 q (hq.trans hsub), fun q hq => hInd.2.1 q (hq.trans hsub),
          fun q hq => hInd.2.2.1 q (hq.trans hsub),
          fun q e' he' hq => hInd.2.2.2.1 q e' he' (hq.trans hsub),
          fun q hq => hInd.2.2.2.2 q (hq.trans hsub)⟩)
        hdisj₁ (hp'_head.symm ▸ hf₀_H) hf₀_ne hδc_ER hδc_ne (hp'_fd.symm ▸ hw_mem) hw2
      rwa [hp'_head] at hrc
    · have he4 : 4 ≤ e := by omega
      have hlen_sub : (d' :: R).length ≤ N := by simp at hp'_len ⊢; omega
      obtain ⟨b₁, hb₁_P₁, hb₁_ne, hsq_pair, hsq_EU_b1⟩ :=
        nonquad_residual_descent_ge4 rm p' he4 hd'.symm hkd
          (fun q hq => hInd.1 q (hq.trans hlen_sub))
          (fun q hq => hInd.2.1 q (hq.trans hlen_sub))
          (fun q hq => hInd.2.2.1 q (hq.trans hp'_len))
          hdisj₁ (hp'_head.symm ▸ hf₀_H) hf₀_ne (hp'_tail_fd.symm ▸ hδc_EU) hδc_ne
          (hp'_fd.symm ▸ hw_mem) hw2
      let p_pair_R : rm.Path (([d] ++ [d']) ++ R) := rm.castPath rfl p'
      let p_pair : rm.Path [d, d'] := rm.splitL p_pair_R
      have hp0_eq : rm.splitL (W₁ := [d]) (W₂ := [d']) p_pair = p_d :=
        (rm.split_assocL p_pair_R).symm.trans hp'_head
      have hp1_eq : rm.splitR (W₁ := [d]) (W₂ := [d']) p_pair = rm.headPath (rm.tailPath p') :=
        (rm.split_assocM p_pair_R).symm
      let p₁ := rm.headPath (rm.tailPath p')
      let P₁ := rm.field p₁
      let L₂ := rm.endCut p₁
      have hsp₁_raw := rm.pair_nonquad_split p_pair e he hd'.symm hkd
      have hsp₁ : SymSplitPair (rm.lineF L₁) H_d P₁ (rm.splitF d L₁) e (rm.signClass d.label L₁) := by
        simpa only [hp0_eq, hp1_eq] using hsp₁_raw
      obtain ⟨zp, hzp_mem, _, hzp_eq⟩ := hsq_pair
      have hzp_mem' : zp ∈ H_d ⊔ P₁ := by
        change zp ∈ rm.field (rm.headPath p') ⊔ P₁ at hzp_mem; rwa [hp'_head] at hzp_mem
      let wp : M := zp * b₁
      have hwp_mem : wp ∈ P₁ ⊔ H_d := by
        rw [sup_comm]; exact (H_d ⊔ P₁).mul_mem hzp_mem' (le_sup_right (a := H_d) (b := P₁) hb₁_P₁)
      have hwp2 : wp ^ 2 = b₁ * f₀ := by dsimp only [wp]; rw [mul_pow, hzp_eq]; ring
      let p_pair_rev : rm.Path [Letter.rev S d', Letter.rev S d] :=
        rm.castPath (wordRev_append S [d] [d']) (rm.rev p_pair)
      have hrev_sp := rev_init_last rm (U := [d]) (c := d') p_pair
      have hrev0 : rm.headPath p_pair_rev = rm.rev p₁ :=
        hrev_sp.1.trans (congrArg rm.rev hp1_eq)
      have hrev1 : rm.tailPath p_pair_rev = rm.rev p_d :=
        hrev_sp.2.trans (congrArg rm.rev hp0_eq)
      have hrev0_fd : rm.field (rm.headPath p_pair_rev) = P₁ := by
        rw [hrev0]; exact rev_singleton_field rm p₁
      have hrev1_fd : rm.field (rm.tailPath p_pair_rev) = H_d := by
        rw [hrev1]; exact rev_singleton_field rm p_d
      have hL₁_p1 : rm.startCut p₁ = L₁ := by
        have hmid := rm.split_mid (W₁ := [d]) (W₂ := [d']) p_pair
        rw [hp0_eq, hp1_eq] at hmid; exact hmid.symm
      have hrev0_end : rm.endCut (rm.headPath p_pair_rev) = L₁ := by
        rw [hrev0]; exact (rev_singleton_end rm p₁).trans hL₁_p1
      have hst_pair : rm.startCut p_pair = L₀ := by
        have h1 := rm.splitL_start (W₁ := [d]) (W₂ := [d']) p_pair
        rw [hp0_eq, hL₀_d] at h1; exact h1.symm
      have hend_pair : rm.endCut p_pair = L₂ := by
        have h1 := rm.splitR_end (W₁ := [d]) (W₂ := [d']) p_pair
        rw [hp1_eq] at h1; exact h1.symm
      have hrev_end : rm.endCut p_pair_rev = L₀ :=
        (rm.endCut_castPath _ _).trans ((rm.rev_end p_pair).trans hst_pair)
      have hexch_symm := two_sheet_even_val_transport rm p_pair_rev he4 (by simpa using hd')
        (by simpa [hd'] using hkd) hrev0_end hrev0_fd hrev1_fd hsp₁.symm.hEP₀ hf₀_H
        (Or.inl (hrev_end.symm ▸ rm.signProd_mem L₀ hxs_alg))
      rcases hsp₁.symm.two_sheet_descent he4 hb₁_P₁ hb₁_ne hf₀_H hf₀_ne hwp_mem hwp2 hexch_symm with
        ⟨C, hCL₁, hC0, _, hsq_f0⟩ | ⟨heq4, τ_symm, hτs_K, hτs_inv, hτs_01, hτs_10, _, hsq_b1_τ⟩
      · exact ⟨C, hCL₁, hC0, hsq_f0⟩
      · exfalso
        subst heq4
        have hrev_start : rm.startCut p_pair_rev = L₂ :=
          (rm.startCut_castPath _ _).trans ((rm.rev_start p_pair).trans hend_pair)
        have hτ_f₀ : (τ_symm ⟨f₀, le_sup_right (a := P₁) (b := H_d) hf₀_H⟩ : M) =
            signProd (fun A => rm.signClass A L₂) xs := by
          have hpe := (pair_exchange_signProd rm p_pair_rev le_rfl (by simpa using hd')
            (by simpa [hd'] using hkd) hrev0_end hrev0_fd hrev1_fd hsp₁.symm.hEP₀ τ_symm
            hτs_K hτs_inv hτs_01 hτs_10 xs hxs_alg
            (by rw [hrev_start]; exact le_sup_left (a := P₁) (b := H_d) (rm.end_le p₁ (rm.signProd_mem L₂ hxs_alg)))
            (by rw [hrev_end]; exact le_sup_right (a := P₁) (b := H_d) hf₀_H)).2
          have harg : (⟨signProd (fun A => rm.signClass A (rm.endCut p_pair_rev)) xs,
              by rw [hrev_end]; exact le_sup_right (a := P₁) (b := H_d) hf₀_H⟩ : ↥(P₁ ⊔ H_d)) =
              ⟨f₀, le_sup_right (a := P₁) (b := H_d) hf₀_H⟩ :=
            Subtype.ext (show signProd (fun A => rm.signClass A (rm.endCut p_pair_rev)) xs = f₀ by rw [hrev_end])
          rw [harg, hrev_start] at hpe
          exact hpe
        rw [hτ_f₀] at hsq_b1_τ
        have hsq_next2 : SqEq (rm.field (rm.tailPath p'))
            (rm.signClass d'.label (rm.startCut (rm.tailPath p')) * signProd (fun A => rm.signClass A L₂) xs)
            (rm.signClass c_lbl (rm.endCut (rm.tailPath p'))) := by
          have hst_tl : rm.startCut (rm.tailPath p') = L₁ := (rm.headPath_start (rm.tailPath p')).symm.trans hL₁_p1
          have hend_tl : rm.endCut (rm.tailPath p') = L_end := (rm.tailPath_end p').trans hp'_end
          rw [hst_tl, hend_tl, hd']
          exact sqEq_trans (sqEq_symm (sqEq_mono (by rw [rm.head_tail_field (rm.tailPath p')]; exact le_sup_left) hsq_b1_τ))
            (sqEq_symm hsq_EU_b1)
        exact descend_nonquad_quartic_contra rm N hInd halg_c (rm.tailPath p') hlen_sub
          (hd'.symm ▸ hkd) (rm.signProd_mem L₂ hxs_alg) (rm.signProd_ne L₂ hxs_alg) hsq_next2
  · have hdisj_U := ((hInd.2.1 pJ hJ_leN halg_d).1 hav_d).2
    have hU_leN : U.length ≤ N := by simp at hJ_leN; omega
    obtain ⟨C, hCL₁, hC0, hsq_H, _⟩ :=
      nonquad_one_sheet_descent_unavail rm pJ hkd hav_d
        (fun q hq => hInd.1 q (hq.trans hU_leN))
        (fun q hq => hInd.2.1 q (hq.trans hU_leN))
        (fun q hq => hInd.2.2.1 q (hq.trans hJ_leN))
        hdisj_U hf₀_H hf₀_ne hδc_EU hδc_ne hw_mem hw2
    exact ⟨C, hCL₁, hC0, hsq_H⟩

/-- Single-step propagation across ANY leading letter `d` of `pJ : Path (d :: U)` (§12.3 & §13.4). -/
private theorem propagate_one_step (N : ℕ) (hInd : IndAll rm N)
    {a_lbl c_lbl : Label} (halg_c : S.kind c_lbl ≠ .nonalgebraic)
    {d : Letter Label} {U : List (Letter Label)} (pJ : rm.Path (d :: U))
    (hJ_leN : (d :: U).length ≤ N)
    (hnotq_av : S.kind a_lbl = .quadric → ¬ AvailableAtFront S a_lbl (d :: U))
    {xs : List Label} (hxs_nd : xs.Nodup) (ha_in : a_lbl ∈ xs)
    (hxs_alg : ∀ A ∈ xs, S.kind A ≠ .nonalgebraic)
    (hxs_inter : ∀ A ∈ xs, ∀ B ∈ xs, A ≠ B → S.Interch A B)
    (hsq : SqEq (rm.field pJ)
      (signProd (fun A => rm.signClass A (rm.startCut pJ)) xs)
      (rm.signClass c_lbl (rm.endCut pJ))) :
    S.Interch a_lbl d.label ∧
    ∃ xs' : List Label, xs'.Nodup ∧ a_lbl ∈ xs' ∧
      (∀ A ∈ xs', S.kind A ≠ .nonalgebraic) ∧
      (∀ A ∈ xs', ∀ B ∈ xs', A ≠ B → S.Interch A B) ∧
      SqEq (rm.field (rm.tailPath pJ))
        (signProd (fun A => rm.signClass A (rm.startCut (rm.tailPath pJ))) xs')
        (rm.signClass c_lbl (rm.endCut (rm.tailPath pJ))) := by
  let p_d := rm.headPath pJ
  let p_U := rm.tailPath pJ
  let L₀ := rm.startCut pJ
  let L₁ := rm.endCut p_d
  let L_end := rm.endCut pJ
  let H_d := rm.field p_d
  let E_U := rm.field p_U
  have hL₀_d : rm.startCut p_d = L₀ := rm.headPath_start pJ
  have hL₁_U : rm.startCut p_U = L₁ := (rm.head_tail_mid pJ).symm
  have hLend_U : rm.endCut p_U = L_end := rm.tailPath_end pJ
  have hfpJ : rm.field pJ = H_d ⊔ E_U := rm.head_tail_field pJ
  have hL₁_le_EU : rm.lineF L₁ ≤ E_U := by rw [← hL₁_U]; exact rm.start_le p_U
  let f₀ := signProd (fun A => rm.signClass A L₀) xs
  let f₁ := signProd (fun A => rm.signClass A L₁) xs
  let δ_c := rm.signClass c_lbl L_end
  have hf₀_H : f₀ ∈ H_d := rm.start_le p_d (hL₀_d.symm ▸ rm.signProd_mem L₀ hxs_alg)
  have hf₀_ne : f₀ ≠ 0 := rm.signProd_ne L₀ hxs_alg
  have hf₁_L₁ : f₁ ∈ rm.lineF L₁ := rm.signProd_mem L₁ hxs_alg
  have hf₁_ne : f₁ ≠ 0 := rm.signProd_ne L₁ hxs_alg
  have hδc_EU : δ_c ∈ E_U := rm.end_le p_U (hLend_U.symm ▸ rm.signClass_mem c_lbl L_end halg_c)
  have hδc_ne : δ_c ≠ 0 := rm.signClass_ne c_lbl L_end halg_c
  obtain ⟨z_sq, hz_mem, hz0, hz_eq⟩ := hsq
  have hsq_HE : SqEq (H_d ⊔ E_U) f₀ δ_c := ⟨z_sq, hfpJ ▸ hz_mem, hz0, hz_eq⟩
  let w : M := z_sq * δ_c
  have hw_mem : w ∈ H_d ⊔ E_U := (H_d ⊔ E_U).mul_mem (hfpJ ▸ hz_mem) (le_sup_right (a := H_d) (b := E_U) hδc_EU)
  have hw2 : w ^ 2 = f₀ * δ_c := by dsimp only [w, f₀, δ_c]; rw [mul_pow, hz_eq]; ring
  cases hkd : S.kind d.label with
  | nonalgebraic =>
    have hfree := hInd.1 pJ hJ_leN hkd
    obtain ⟨C, hCL₁, hC0, hsq_H, hsq_EU⟩ := hfree.free_descent hf₀_H hf₀_ne hδc_EU hδc_ne hw_mem hw2
    have htr := rm.nonalg_transfer p_d hkd xs hxs_nd hxs_alg hxs_inter C hCL₁ hC0 (hL₀_d.symm ▸ hsq_H)
    have hsq_next : SqEq E_U f₁ δ_c :=
      sqEq_trans (sqEq_symm (sqEq_mono hL₁_le_EU htr.2)) (sqEq_symm hsq_EU)
    exact ⟨htr.1 a_lbl ha_in, xs, hxs_nd, ha_in, hxs_alg, hxs_inter,
      by change SqEq E_U (signProd (fun A => rm.signClass A (rm.startCut p_U)) xs) (rm.signClass c_lbl (rm.endCut p_U))
         rw [hL₁_U, hLend_U]; exact hsq_next⟩
  | quadric =>
    have hnotav_d : ¬ AvailableAtFront S d.label U :=
      not_available_quadric_of_reduced S (rm.reduced pJ) hkd
    have halg_d : S.kind d.label ≠ .nonalgebraic := by rw [hkd]; intro hc; cases hc
    obtain ⟨hs_U, hdisj_U⟩ := (hInd.2.1 pJ hJ_leN halg_d).1 hnotav_d
    rw [hkd] at hs_U
    have hs_d := rm.single_alg_split_right p_d halg_d
    rw [hkd] at hs_d
    have hdisj_H : ∀ z : M, z ∈ H_d → z ∈ E_U → z ∈ rm.lineF L₁ :=
      fun z hzH hzE => hdisj_U z (hs_d.hHN hzH) hzE
    obtain ⟨τ₁, hτ₁_fix, hτ₁_ne, hτ₁_inv, hnorm_L₁, hnorm_sq⟩ :=
      hs_d.quad_involution_and_norm hL₁_le_EU hdisj_H
    obtain ⟨s', hs'EU, hs'2⟩ := hnorm_sq hf₀_H hf₀_ne hδc_EU hδc_ne hw_mem hw2
    have hnorm_ne : f₀ * (τ₁ ⟨f₀, hf₀_H⟩ : M) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with hf0 | hτ0
      · exact hf₀_ne hf0
      · have h1 := congrArg (fun q => (τ₁ q : M)) (Subtype.ext hτ0 : τ₁ ⟨f₀, hf₀_H⟩ = 0)
        rw [hτ₁_inv, map_zero] at h1
        exact hf₀_ne h1
    have hU_leN : U.length ≤ N := by simp at hJ_leN; omega
    obtain ⟨qs, hqs_nd, hqs_spec, hsq_qs⟩ :=
      (hInd.2.2.2.2 p_U hU_leN (f₀ * (τ₁ ⟨f₀, hf₀_H⟩ : M))
        (hL₁_U.symm ▸ hnorm_L₁ f₀ hf₀_H) hnorm_ne).mp ⟨s', hs'EU, hs'2⟩
    rw [hL₁_U] at hsq_qs
    have hnorm_one := rm.quadric_power_norm_zero_of_span p_d hkd τ₁ hτ₁_fix hτ₁_ne f₀
      (hL₀_d.symm ▸ rm.signProd_mem L₀ hxs_alg) hf₀_ne
      ⟨qs, hqs_nd, fun q hq => (hqs_spec q hq).1, hsq_qs⟩
    have hxs_inter_d := rm.quadric_power_norm_interch p_d hkd τ₁ hτ₁_fix hτ₁_ne xs hxs_nd hxs_alg hxs_inter
      (by rw [hL₀_d]; exact hf₀_H) (by simpa only [hL₀_d] using hnorm_one)
    have ha_ne_d : a_lbl ≠ d.label := fun hEq =>
      hnotq_av (hEq ▸ hkd) ⟨d :: U, swapEquiv_refl S _, d, U, rfl, hEq.symm⟩
    have ha_inter_d : S.Interch a_lbl d.label := hxs_inter_d a_lbl ha_in ha_ne_d
    have htr_H : SqEq H_d f₀ f₁ := by
      have hgen : ∀ ys : List Label, (∀ A ∈ ys, S.kind A ≠ .nonalgebraic) →
          (∀ A ∈ ys, A ≠ d.label → S.Interch A d.label) →
          SqEq H_d (signProd (fun A => rm.signClass A L₀) ys) (signProd (fun A => rm.signClass A L₁) ys) := by
        intro ys hys_alg hys_inter
        induction ys with
        | nil => exact sqEq_refl H_d 1
        | cons B ys ihys =>
          simp only [signProd_cons]
          have hB_alg := hys_alg B List.mem_cons_self
          have hB_sq : SqEq H_d (rm.signClass B L₀) (rm.signClass B L₁) := by
            by_cases hBd : B = d.label
            · subst hBd
              obtain ⟨d₀, hd₀H, hd₀2⟩ := rm.quadric_sign_sq_in_step p_d hkd
              let p_d_rev : rm.Path [Letter.rev S d] := rm.rev p_d
              obtain ⟨d₁, hd₁H, hd₁2⟩ := rm.quadric_sign_sq_in_step p_d_rev (by simpa using hkd)
              rw [hL₀_d] at hd₀2
              have hst1 : rm.startCut p_d_rev = L₁ := rm.rev_start p_d
              have hfd1 : rm.field p_d_rev = H_d := rm.rev_field p_d
              rw [hst1, Letter.rev_label] at hd₁2
              rw [hfd1] at hd₁H
              exact sqEq_trans ((sqEq_one_iff (rm.signClass_ne d.label L₀ hB_alg)).mpr ⟨d₀, hd₀H, hd₀2⟩)
                (sqEq_symm ((sqEq_one_iff (rm.signClass_ne d.label L₁ hB_alg)).mpr ⟨d₁, hd₁H, hd₁2⟩))
            · exact hL₀_d ▸ rm.interch_sign_transport p_d B hB_alg (hys_inter B List.mem_cons_self hBd)
          exact sqEq_mul hB_sq (ihys (fun C hC => hys_alg C (List.mem_cons_of_mem B hC))
            (fun C hC => hys_inter C (List.mem_cons_of_mem B hC)))
      exact hgen xs hxs_alg hxs_inter_d
    have hsq_f1_HE : SqEq (H_d ⊔ E_U) f₁ δ_c :=
      sqEq_trans (sqEq_symm (sqEq_mono le_sup_left htr_H)) hsq_HE
    have hprod_sq : ∃ v ∈ H_d ⊔ E_U, v ^ 2 = f₁ * δ_c := by
      obtain ⟨z, hz, _, hzf⟩ := hsq_f1_HE
      exact ⟨z * δ_c, (H_d ⊔ E_U).mul_mem hz (le_sup_right (a := H_d) (b := E_U) hδc_EU),
        by rw [mul_pow, hzf]; ring⟩
    rcases hs_U.quadratic_eq_and_sq_cases.2.2 (f₁ * δ_c) (E_U.mul_mem (hL₁_le_EU hf₁_L₁) hδc_EU)
        (mul_ne_zero hf₁_ne hδc_ne) (hfpJ.symm ▸ hprod_sq) with h1 | hΔ
    · exact ⟨ha_inter_d, xs, hxs_nd, ha_in, hxs_alg, hxs_inter,
        by change SqEq E_U (signProd (fun A => rm.signClass A (rm.startCut p_U)) xs) (rm.signClass c_lbl (rm.endCut p_U))
           rw [hL₁_U, hLend_U]; exact (sqEq_iff_mul_isSquare hδc_EU hδc_ne).mpr h1⟩
    · let xs' := toggleList d.label xs
      have hδd_mem := rm.signClass_mem d.label L₁ halg_d
      have hδd_ne := rm.signClass_ne d.label L₁ halg_d
      have hsq_tog_L1 := signProd_toggle_sqEq (δ := fun A => rm.signClass A L₁) d.label xs hδd_mem hδd_ne
      have hsq_mul_d : SqEq E_U (rm.signClass d.label L₁ * f₁) δ_c := by
        have h1 := sqEq_mul (sqEq_refl E_U (rm.signClass d.label L₁)) hΔ
        have h2 : SqEq E_U ((rm.signClass d.label L₁ * f₁) * δ_c) 1 := by
          have hmul : rm.signClass d.label L₁ * (f₁ * δ_c) = (rm.signClass d.label L₁ * f₁) * δ_c := by ring
          rw [← hmul]
          exact sqEq_trans h1 ⟨rm.signClass d.label L₁, hL₁_le_EU hδd_mem, hδd_ne, by ring⟩
        exact (sqEq_iff_mul_isSquare hδc_EU hδc_ne).mpr h2
      have hsq_next : SqEq E_U (signProd (fun A => rm.signClass A L₁) xs') δ_c :=
        sqEq_trans (sqEq_symm (sqEq_mono hL₁_le_EU hsq_tog_L1)) hsq_mul_d
      refine ⟨ha_inter_d, xs', toggleList_nodup d.label hxs_nd, (mem_toggleList_of_ne ha_ne_d hxs_nd).mpr ha_in,
        fun A hA => by
          rw [mem_toggleList d.label A hxs_nd] at hA
          rcases hA with ⟨hAxs, _⟩ | ⟨rfl, _⟩
          · exact hxs_alg A hAxs
          · exact halg_d,
        fun A hA B hB hAB => by
          rw [mem_toggleList d.label A hxs_nd] at hA
          rw [mem_toggleList d.label B hxs_nd] at hB
          rcases hA with ⟨hAxs, hAd⟩ | ⟨rfl, _⟩
          · rcases hB with ⟨hBxs, _⟩ | ⟨rfl, _⟩
            · exact hxs_inter A hAxs B hBxs hAB
            · exact hxs_inter_d A hAxs hAd
          · rcases hB with ⟨hBxs, hBd⟩ | ⟨rfl, _⟩
            · exact S.interch_symm (hxs_inter_d B hBxs hBd)
            · exact absurd rfl hAB,
        by change SqEq E_U (signProd (fun A => rm.signClass A (rm.startCut p_U)) xs') (rm.signClass c_lbl (rm.endCut p_U))
           rw [hL₁_U, hLend_U]; exact hsq_next⟩
  | nonquadric e he =>
    have halg_d : S.kind d.label ≠ .nonalgebraic := by rw [hkd]; intro hc; cases hc
    obtain ⟨C, hCL₁, hC0, hsq_H⟩ :=
      descend_nonquad_step rm N hInd halg_c pJ hJ_leN hkd hxs_alg (hfpJ ▸ hsq_HE)
    have htr := rm.alg_transfer p_d e he hkd xs hxs_nd hxs_alg hxs_inter C hCL₁ hC0 (hL₀_d.symm ▸ hsq_H)
    have ha_ne_d : a_lbl ≠ d.label := (htr.1 a_lbl ha_in).1
    have ha_inter_d : S.Interch a_lbl d.label := (htr.1 a_lbl ha_in).2
    have hsq_H_f1 : SqEq H_d f₀ f₁ := sqEq_trans hsq_H (sqEq_mono (rm.end_le p_d) htr.2)
    have hsq_f1_HE : SqEq (H_d ⊔ E_U) f₁ δ_c :=
      sqEq_trans (sqEq_symm (sqEq_mono le_sup_left hsq_H_f1)) hsq_HE
    have hprod_sq : ∃ v ∈ rm.field pJ, v ^ 2 = f₁ * δ_c := by
      obtain ⟨z, hz, _, hzf⟩ := hsq_f1_HE
      exact ⟨z * δ_c, hfpJ.symm ▸ (H_d ⊔ E_U).mul_mem hz (le_sup_right (a := H_d) (b := E_U) hδc_EU),
        by rw [mul_pow, hzf]; ring⟩
    by_cases hrem2 : AvailableAtFront S d.label U ∧ e = 3
    · obtain ⟨e', _, hke', hs_U, _⟩ := (hInd.2.1 pJ hJ_leN halg_d).2 hrem2.1
      have hee' : e' = 3 := by rw [hkd] at hke'; injection hke' with h; exact h.symm.trans hrem2.2
      subst hee'
      rcases hs_U.quadratic_eq_and_sq_cases.2.2 (f₁ * δ_c) (E_U.mul_mem (hL₁_le_EU hf₁_L₁) hδc_EU)
          (mul_ne_zero hf₁_ne hδc_ne) hprod_sq with h1 | hΔ
      · exact ⟨ha_inter_d, xs, hxs_nd, ha_in, hxs_alg, hxs_inter,
          by change SqEq E_U (signProd (fun A => rm.signClass A (rm.startCut p_U)) xs) (rm.signClass c_lbl (rm.endCut p_U))
             rw [hL₁_U, hLend_U]; exact (sqEq_iff_mul_isSquare hδc_EU hδc_ne).mpr h1⟩
      · let xs' := toggleList d.label xs
        have hδd_mem := rm.signClass_mem d.label L₁ halg_d
        have hδd_ne := rm.signClass_ne d.label L₁ halg_d
        have hsq_tog_L1 := signProd_toggle_sqEq (δ := fun A => rm.signClass A L₁) d.label xs hδd_mem hδd_ne
        have hsq_mul_d : SqEq E_U (rm.signClass d.label L₁ * f₁) δ_c := by
          have h1 := sqEq_mul (sqEq_refl E_U (rm.signClass d.label L₁)) hΔ
          have h2 : SqEq E_U ((rm.signClass d.label L₁ * f₁) * δ_c) 1 := by
            have hmul : rm.signClass d.label L₁ * (f₁ * δ_c) = (rm.signClass d.label L₁ * f₁) * δ_c := by ring
            rw [← hmul]
            exact sqEq_trans h1 ⟨rm.signClass d.label L₁, hL₁_le_EU hδd_mem, hδd_ne, by ring⟩
          exact (sqEq_iff_mul_isSquare hδc_EU hδc_ne).mpr h2
        have hsq_next : SqEq E_U (signProd (fun A => rm.signClass A L₁) xs') δ_c :=
          sqEq_trans (sqEq_symm (sqEq_mono hL₁_le_EU hsq_tog_L1)) hsq_mul_d
        refine ⟨ha_inter_d, xs', toggleList_nodup d.label hxs_nd, (mem_toggleList_of_ne ha_ne_d hxs_nd).mpr ha_in,
          fun A hA => by
            rw [mem_toggleList d.label A hxs_nd] at hA
            rcases hA with ⟨hAxs, _⟩ | ⟨rfl, _⟩
            · exact hxs_alg A hAxs
            · exact halg_d,
          fun A hA B hB hAB => by
            rw [mem_toggleList d.label A hxs_nd] at hA
            rw [mem_toggleList d.label B hxs_nd] at hB
            rcases hA with ⟨hAxs, _⟩ | ⟨rfl, _⟩
            · rcases hB with ⟨hBxs, _⟩ | ⟨rfl, _⟩
              · exact hxs_inter A hAxs B hBxs hAB
              · exact (htr.1 A hAxs).2
            · rcases hB with ⟨hBxs, _⟩ | ⟨rfl, _⟩
              · exact S.interch_symm (htr.1 B hBxs).2
              · exact absurd rfl hAB,
          by change SqEq E_U (signProd (fun A => rm.signClass A (rm.startCut p_U)) xs') (rm.signClass c_lbl (rm.endCut p_U))
             rw [hL₁_U, hLend_U]; exact hsq_next⟩
    · have hpres : PreservesSquares E_U (rm.field pJ) := by
        by_cases hav_d : AvailableAtFront S d.label U
        · have he4 : 4 ≤ e := by have hne3 : e ≠ 3 := fun h3 => hrem2 ⟨hav_d, h3⟩; omega
          obtain ⟨e', _, hke', hs_U, _⟩ := (hInd.2.1 pJ hJ_leN halg_d).2 hav_d
          have hee' : e' = e := by rw [hkd] at hke'; injection hke' with h; exact h.symm
          subst hee'
          exact hs_U.preservesSquares (by omega)
        · obtain ⟨hs_U, _⟩ := (hInd.2.1 pJ hJ_leN halg_d).1 hav_d
          have h3le : 3 ≤ (S.kind d.label).algDeg := by rw [hkd]; exact he
          exact hs_U.preservesSquares h3le
      obtain ⟨v, hv_mem, hv2⟩ := hprod_sq
      have hv_EU : v ∈ E_U := hpres.2 v hv_mem (hv2 ▸ E_U.mul_mem (hL₁_le_EU hf₁_L₁) hδc_EU)
      have hsq_next : SqEq E_U f₁ δ_c :=
        (sqEq_iff_mul_isSquare hδc_EU hδc_ne).mpr ((sqEq_one_iff (mul_ne_zero hf₁_ne hδc_ne)).mpr ⟨v, hv_EU, hv2⟩)
      exact ⟨ha_inter_d, xs, hxs_nd, ha_in, hxs_alg, hxs_inter,
        by change SqEq E_U (signProd (fun A => rm.signClass A (rm.startCut p_U)) xs) (rm.signClass c_lbl (rm.endCut p_U))
           rw [hL₁_U, hLend_U]; exact hsq_next⟩

/-- Core sign-sum propagation lemma for Assertion 2 (§12.3 & §13.4). -/
theorem propagate_sign_sum (N : ℕ) (hInd : IndAll rm N)
    {a_lbl c_lbl : Label} (halg_c : S.kind c_lbl ≠ .nonalgebraic) :
    ∀ (k : ℕ), k ≤ N →
    ∀ {J : List (Letter Label)} (pJ : rm.Path J), J.length = k →
      (S.kind a_lbl = .quadric → ¬ AvailableAtFront S a_lbl J) →
      ∀ (xs : List Label), xs.Nodup → a_lbl ∈ xs →
        (∀ A ∈ xs, S.kind A ≠ .nonalgebraic) →
        (∀ A ∈ xs, ∀ B ∈ xs, A ≠ B → S.Interch A B) →
        SqEq (rm.field pJ)
          (signProd (fun A => rm.signClass A (rm.startCut pJ)) xs)
          (rm.signClass c_lbl (rm.endCut pJ)) →
        a_lbl = c_lbl ∧ ∀ x ∈ J, S.Interch a_lbl x.label := by
  intro k
  induction k with
  | zero =>
    intro _ J pJ hlen _ xs hxs_nd ha_in hxs_alg _ hsq
    cases J with
    | nil =>
      have hnil := rm.nil_spec pJ
      rw [hnil.2, ← hnil.1] at hsq
      have hc_mem := rm.signClass_mem c_lbl (rm.startCut pJ) halg_c
      have hc_ne := rm.signClass_ne c_lbl (rm.startCut pJ) halg_c
      have hsq1 : SqEq (rm.lineF (rm.startCut pJ))
          (rm.signClass c_lbl (rm.startCut pJ) * signProd (fun A => rm.signClass A (rm.startCut pJ)) xs) 1 :=
        sqEq_trans (sqEq_mul (sqEq_refl (rm.lineF (rm.startCut pJ)) (rm.signClass c_lbl (rm.startCut pJ))) hsq)
          ⟨rm.signClass c_lbl (rm.startCut pJ), hc_mem, hc_ne, by ring⟩
      have hsq_tog : SqEq (rm.lineF (rm.startCut pJ))
          (signProd (fun A => rm.signClass A (rm.startCut pJ)) (toggleList c_lbl xs)) 1 :=
        sqEq_trans (sqEq_symm (signProd_toggle_sqEq c_lbl xs hc_mem hc_ne)) hsq1
      have hnil_tog : toggleList c_lbl xs = [] :=
        rm.signs_independent (rm.startCut pJ) (toggleList c_lbl xs) (toggleList_nodup c_lbl hxs_nd)
          (fun A hA => by
            rw [mem_toggleList c_lbl A hxs_nd] at hA
            rcases hA with ⟨hAxs, _⟩ | ⟨rfl, _⟩
            · exact hxs_alg A hAxs
            · exact halg_c) hsq_tog
      refine ⟨?_, fun _ h => absurd h List.not_mem_nil⟩
      by_contra hne
      have hmem : a_lbl ∈ toggleList c_lbl xs := (mem_toggleList_of_ne hne hxs_nd).mpr ha_in
      rw [hnil_tog] at hmem; exact List.not_mem_nil hmem
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro hkN J pJ hlen hnotq_av xs hxs_nd ha_in hxs_alg hxs_inter hsq
    cases J with
    | nil => simp at hlen
    | cons d U =>
      have hU_len : U.length = k := by simpa using hlen
      obtain ⟨ha_inter_d, xs', hxs'_nd, ha_in', hxs'_alg, hxs'_inter, hsq'⟩ :=
        propagate_one_step rm N hInd halg_c pJ (hlen ▸ hkN) hnotq_av hxs_nd ha_in hxs_alg hxs_inter hsq
      have hnotq_U : S.kind a_lbl = .quadric → ¬ AvailableAtFront S a_lbl U := fun hqa havU =>
        hnotq_av hqa (availableAtFront_cons_of_interch S ha_inter_d havU)
      obtain ⟨hac, hinter_U⟩ := ih (by omega) (rm.tailPath pJ) hU_len hnotq_U xs' hxs'_nd ha_in' hxs'_alg hxs'_inter hsq'
      exact ⟨hac, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxU
        · exact ha_inter_d
        · exact hinter_U x hxU⟩

/-- Assertion 2 at length `N + 1` (`OppEndsAt`, §§12.3, 13.4). -/
theorem step_oppEnds (N : ℕ) (hInd : IndAll rm N) : OppEndsAt rm (N + 1) := by
  intro a c I p hlen halg_a halg_c hno_exc
  by_cases hleN : (a :: (I ++ [c])).length ≤ N
  · exact hInd.2.2.1 p hleN halg_a halg_c hno_exc
  · have heqN : (a :: (I ++ [c])).length = N + 1 := by omega
    let p_ic : rm.Path (([a] ++ I) ++ [c]) := rm.castPath (List.append_assoc [a] I [c]).symm p
    let p_aI : rm.Path (a :: I) := rm.splitL p_ic
    obtain ⟨hhead, htail, _⟩ := cons_append_split rm p
    have hlen_aI : (a :: I).length ≤ N := by simp at heqN ⊢; omega
    have hs_a : ∃ m_a, SymSplit (rm.field (rm.initPath (rm.tailPath p))) (rm.field p_aI)
        (rm.splitF a (rm.endCut (rm.headPath p)) ⊔ rm.field (rm.initPath (rm.tailPath p)))
        m_a (rm.signClass a.label (rm.endCut (rm.headPath p))) := by
      by_cases hav : AvailableAtFront S a.label I
      · obtain ⟨e, _, _, hs, _⟩ := (hInd.2.1 p_aI hlen_aI halg_a).2 hav
        rw [hhead, htail] at hs; exact ⟨e - 1, hs⟩
      · obtain ⟨hs, _⟩ := (hInd.2.1 p_aI hlen_aI halg_a).1 hav
        rw [hhead, htail] at hs; exact ⟨(S.kind a.label).algDeg, hs⟩
    let qrev : rm.Path (Letter.rev S c :: wordRev S I) :=
      rm.castPath (wordRev_append S I [c]) (rm.rev (rm.tailPath p))
    have hsp_rev := rev_init_last rm (rm.tailPath p)
    have hq_end : rm.endCut (rm.headPath qrev) = rm.endCut (rm.initPath (rm.tailPath p)) := by
      rw [hsp_rev.1]
      exact (rev_singleton_end rm (rm.lastPath (rm.tailPath p))).trans (rm.init_last_mid (rm.tailPath p)).symm
    have hq_tail_fd : rm.field (rm.tailPath qrev) = rm.field (rm.initPath (rm.tailPath p)) := by
      rw [hsp_rev.2, rm.rev_field]
    have hlen_q : (Letter.rev S c :: wordRev S I).length ≤ N := by simp at heqN ⊢; omega
    have hs_c : ∃ m_c, SymSplit (rm.field (rm.initPath (rm.tailPath p))) (rm.field qrev)
        (rm.splitF c (rm.endCut (rm.initPath (rm.tailPath p))) ⊔ rm.field (rm.initPath (rm.tailPath p)))
        m_c (rm.signClass c.label (rm.endCut (rm.initPath (rm.tailPath p)))) := by
      by_cases hav : AvailableAtFront S (Letter.rev S c).label (wordRev S I)
      · obtain ⟨e, _, _, hs, _⟩ := (hInd.2.1 qrev hlen_q (by simpa using halg_c)).2 hav
        rw [hq_tail_fd, hq_end, rm.splitF_label_eq (Letter.rev S c) c _ rfl] at hs
        exact ⟨e - 1, hs⟩
      · obtain ⟨hs, _⟩ := (hInd.2.1 qrev hlen_q (by simpa using halg_c)).1 hav
        rw [hq_tail_fd, hq_end, rm.splitF_label_eq (Letter.rev S c) c _ rfl] at hs
        exact ⟨(S.kind c.label).algDeg, hs⟩
    obtain ⟨m_a, hsa⟩ := hs_a
    obtain ⟨m_c, hsc⟩ := hs_c
    rcases hsa.disjoint_or_sqEq hsc with hdisj | hsq_ends
    · exact hdisj
    · exfalso
      have hI_le : I.length ≤ N := by simp at heqN ⊢; omega
      have hnotq_I : S.kind a.label = .quadric → ¬ AvailableAtFront S a.label I := fun hqa =>
        not_available_quadric_of_reduced S (rm.reduced p_aI) hqa
      have hst_I : rm.startCut (rm.initPath (rm.tailPath p)) = rm.endCut (rm.headPath p) := by
        rw [rm.initPath_start, ← rm.head_tail_mid p]
      have hprop := propagate_sign_sum rm N hInd halg_c I.length hI_le
        (rm.initPath (rm.tailPath p)) rfl hnotq_I [a.label] (List.nodup_singleton _)
        List.mem_cons_self
        (fun A hA => by rwa [List.mem_singleton.mp hA])
        (fun A hA B hB hne => absurd ((List.mem_singleton.mp hA).trans (List.mem_singleton.mp hB).symm) hne)
        (by simpa [signProd, hst_I] using hsq_ends)
      exact hno_exc hprop

omit [DecidableEq Label] in
/-- Assertion 3 at length `N + 1` (`MarkedKernelAt`, §§12.4, 13.4). -/
theorem step_markedKernel (N : ℕ) (hInd : IndAll rm N)
    (hOpp : OppEndsAt rm (N + 1)) (hAlg : AlgSplitAt rm (N + 1)) :
    MarkedKernelAt rm (N + 1) := by
  intro m U p e he hlen hm p₀ L₀ L₁ H y hy hy0 hw
  by_cases hleN : (m :: U).length ≤ N
  · exact hInd.2.2.2.1 p e he hleN hm y hy hy0 hw
  · have heqN : (m :: U).length = N + 1 := by omega
    have hU_leN : U.length ≤ N := by simp at heqN; omega
    have halg_m : S.kind m.label ≠ .nonalgebraic := by rw [hm]; intro hc; cases hc
    obtain ⟨w, hw_mem, hw2⟩ := hw
    have hw_eq1 : w ^ 2 = y * 1 := by rw [mul_one]; exact hw2
    refine ⟨?_, ?_, ?_⟩
    · intro hnotav
      have hdisj := ((hAlg p hlen halg_m).1 hnotav).2
      obtain ⟨C, hCL₁, hC0, hsq_H, hsq_EU⟩ :=
        nonquad_one_sheet_descent_unavail rm p hm hnotav
          (fun q hq => hInd.1 q (hq.trans hU_leN))
          (fun q hq => hInd.2.1 q (hq.trans hU_leN))
          (fun q hq => hOpp q (hq.trans hlen))
          hdisj hy hy0 (rm.field (rm.tailPath p)).one_mem one_ne_zero hw_mem hw_eq1
      have hC_sq : ∃ s ∈ rm.field (rm.tailPath p), s ^ 2 = C :=
        (sqEq_one_iff hC0).mp (sqEq_symm hsq_EU)
      have hL₁_U : rm.startCut (rm.tailPath p) = L₁ := (rm.head_tail_mid p).symm
      obtain ⟨qs, hqs_nd, hqs_spec, hsq_qs⟩ :=
        (hInd.2.2.2.2 (rm.tailPath p) hU_leN C (hL₁_U.symm ▸ hCL₁) hC0).mp hC_sq
      rw [hL₁_U] at hsq_qs
      exact ⟨qs, hqs_nd, hqs_spec, sqEq_trans hsq_H (sqEq_mono (rm.end_le p₀) hsq_qs)⟩
    · intro hav he3
      subst he3
      obtain ⟨U', hswU, m', R, rfl, hm'⟩ := hav
      let p' : rm.Path (m :: m' :: R) := rm.swapTail hswU p
      have hp'_head : rm.headPath p' = p₀ := rm.swapTail_head hswU p
      have hp'_tail_fd : rm.field (rm.tailPath p') = rm.field (rm.tailPath p) := rm.swapTail_tail_field hswU p
      have hp'_fd : rm.field p' = rm.field p := rm.swapTail_field hswU p
      have hR_len : (m' :: R).length ≤ N := by
        have := swapEquiv_length S hswU; simp only [List.length_cons] at this hU_leN ⊢; omega
      have hdisj₁ : ∀ z : M, z ∈ rm.splitF m (rm.endCut (rm.headPath p')) →
          z ∈ rm.field (rm.tailPath p') → z ∈ rm.field (rm.headPath (rm.tailPath p')) := by
        obtain ⟨_, _, _, _, hdisj_raw⟩ := (hAlg p hlen halg_m).2 ⟨m' :: R, hswU, m', R, rfl, hm'⟩
        have h1 := hdisj_raw m' R hswU hm'
        rwa [hp'_head, hp'_tail_fd]
      obtain ⟨C, hCL₁, hC0, hsq_H⟩ := residual_cubic_descent rm p' he hm'.symm hm
        (⟨fun q hq => hInd.1 q (hq.trans hR_len), fun q hq => hInd.2.1 q (hq.trans hR_len),
          fun q hq => hInd.2.2.1 q (hq.trans hR_len),
          fun q e' he' hq => hInd.2.2.2.1 q e' he' (hq.trans hR_len),
          fun q hq => hInd.2.2.2.2 q (hq.trans hR_len)⟩)
        hdisj₁ (hp'_head.symm ▸ hy) hy0 (rm.field _).one_mem one_ne_zero (hp'_fd.symm ▸ hw_mem) hw_eq1
      rw [hp'_head] at hCL₁ hsq_H
      have hC_sq_W : ∃ w' ∈ rm.field p, w' ^ 2 = C := by
        obtain ⟨z, hzH, _, hzy⟩ := sqEq_symm hsq_H
        exact ⟨z * w, (rm.field p).mul_mem
            (by rw [rm.head_tail_field p]; exact le_sup_left (a := H) (b := rm.field (rm.tailPath p)) hzH) hw_mem,
          by rw [mul_pow, hw2, ← hzy]⟩
      obtain ⟨e', _, hke', hs_U, _⟩ := (hAlg p hlen halg_m).2 ⟨m' :: R, hswU, m', R, rfl, hm'⟩
      have hee' : e' = 3 := by rw [hm] at hke'; injection hke' with h; exact h.symm
      subst hee'
      have hL₁_U : rm.startCut (rm.tailPath p) = L₁ := (rm.head_tail_mid p).symm
      have hC_EU : C ∈ rm.field (rm.tailPath p) := rm.start_le (rm.tailPath p) (hL₁_U.symm ▸ hCL₁)
      rcases hs_U.quadratic_eq_and_sq_cases.2.2 C hC_EU hC0 hC_sq_W with h1 | hΔ
      · left
        obtain ⟨qs, hqs_nd, hqs_spec, hsq_qs⟩ :=
          (hInd.2.2.2.2 (rm.tailPath p) hU_leN C (hL₁_U.symm ▸ hCL₁) hC0).mp ((sqEq_one_iff hC0).mp h1)
        rw [hL₁_U] at hsq_qs
        exact ⟨qs, hqs_nd, hqs_spec, sqEq_trans hsq_H (sqEq_mono (rm.end_le p₀) hsq_qs)⟩
      · right
        have hδ_mem := rm.signClass_mem m.label L₁ halg_m
        have hδ_ne := rm.signClass_ne m.label L₁ halg_m
        have hCδ_sq : ∃ s ∈ rm.field (rm.tailPath p), s ^ 2 = C * rm.signClass m.label L₁ :=
          (sqEq_one_iff (mul_ne_zero hC0 hδ_ne)).mp
            ((sqEq_iff_mul_isSquare (rm.start_le (rm.tailPath p) (hL₁_U.symm ▸ hδ_mem)) hδ_ne).mp hΔ)
        obtain ⟨qs, hqs_nd, hqs_spec, hsq_qs⟩ :=
          (hInd.2.2.2.2 (rm.tailPath p) hU_leN (C * rm.signClass m.label L₁)
            (hL₁_U.symm ▸ (rm.lineF L₁).mul_mem hCL₁ hδ_mem) (mul_ne_zero hC0 hδ_ne)).mp hCδ_sq
        rw [hL₁_U] at hsq_qs
        exact ⟨qs, hqs_nd, hqs_spec,
          sqEq_trans (sqEq_mul hsq_H (sqEq_refl H (rm.signClass m.label L₁)))
            (sqEq_mono (rm.end_le p₀) hsq_qs)⟩
    · intro hav he4
      by_cases hspan : InQuadSpan S (fun A => rm.signClass A L₁) H U y
      · exact Or.inl hspan
      · right
        have hfor_any : ∀ (m' : Letter Label) (R : List (Letter Label))
            (hswU : SwapEquiv S U (m' :: R)), m'.label = m.label →
            e = 4 ∧ ¬ AvailableAtFront S m.label R ∧
            ∃ (qs : List Label), qs.Nodup ∧ qs ≠ [] ∧
              (∀ A ∈ qs, S.kind A = .quadric ∧ AvailableAtFront S A R) ∧
              SqEq H y (rm.signClass m.label L₁ * signProd (fun A => rm.signClass A L₀) qs) := by
          intro m' R hswU hm'
          let p' : rm.Path (m :: m' :: R) := rm.swapTail hswU p
          have hp'_head : rm.headPath p' = p₀ := rm.swapTail_head hswU p
          have hp'_tail_fd : rm.field (rm.tailPath p') = rm.field (rm.tailPath p) := rm.swapTail_tail_field hswU p
          have hp'_fd : rm.field p' = rm.field p := rm.swapTail_field hswU p
          have hp'_len : (m :: m' :: R).length = N + 1 := by
            have := swapEquiv_length S hswU; simp only [List.length_cons] at this heqN ⊢; omega
          have hR_len : (m' :: R).length ≤ N := by simp only [List.length_cons] at hp'_len ⊢; omega
          have hdisj₁ : ∀ z : M, z ∈ rm.splitF m (rm.endCut (rm.headPath p')) →
              z ∈ rm.field (rm.tailPath p') → z ∈ rm.field (rm.headPath (rm.tailPath p')) := by
            obtain ⟨_, _, _, _, hdisj_raw⟩ := (hAlg p hlen halg_m).2 hav
            have h1 := hdisj_raw m' R hswU hm'
            rwa [hp'_head, hp'_tail_fd]
          obtain ⟨b₁, hb₁_P₁, hb₁_ne, hsq_pair, hsq_EU_b1⟩ :=
            nonquad_residual_descent_ge4 rm p' he4 hm'.symm hm
              (fun q hq => hInd.1 q (hq.trans hR_len))
              (fun q hq => hInd.2.1 q (hq.trans hR_len))
              (fun q hq => hOpp q (hq.trans hp'_len.le))
              hdisj₁ (hp'_head.symm ▸ hy) hy0 (rm.field _).one_mem one_ne_zero
              (hp'_fd.symm ▸ hw_mem) hw_eq1
          let p_pair_R : rm.Path (([m] ++ [m']) ++ R) := rm.castPath rfl p'
          let p_pair : rm.Path [m, m'] := rm.splitL p_pair_R
          have hp0_eq : rm.splitL (W₁ := [m]) (W₂ := [m']) p_pair = p₀ :=
            (rm.split_assocL p_pair_R).symm.trans hp'_head
          have hp1_eq : rm.splitR (W₁ := [m]) (W₂ := [m']) p_pair = rm.headPath (rm.tailPath p') :=
            (rm.split_assocM p_pair_R).symm
          let p₁ := rm.headPath (rm.tailPath p')
          let P₁ := rm.field p₁
          let L₂ := rm.endCut p₁
          have hsp₁_raw := rm.pair_nonquad_split p_pair e he hm'.symm hm
          have hsp₁ : SymSplitPair (rm.lineF L₁) H P₁ (rm.splitF m L₁) e (rm.signClass m.label L₁) := by
            simpa only [hp0_eq, hp1_eq] using hsp₁_raw
          have hL₁_p1 : rm.startCut p₁ = L₁ := by
            have hmid := rm.split_mid (W₁ := [m]) (W₂ := [m']) p_pair
            rw [hp0_eq, hp1_eq] at hmid; exact hmid.symm
          have hL₀_pair : rm.startCut p_pair = L₀ := by
            have hst := rm.splitL_start (W₁ := [m]) (W₂ := [m']) p_pair
            rw [hp0_eq] at hst; exact hst.symm.trans (rm.headPath_start p)
          have hL₂_pair : rm.endCut p_pair = L₂ := by
            have hen := rm.splitR_end (W₁ := [m]) (W₂ := [m']) p_pair
            rw [hp1_eq] at hen; exact hen.symm
          have hb₁_sq : ∃ s ∈ rm.field (rm.tailPath p'), s ^ 2 = b₁ :=
            (sqEq_one_iff hb₁_ne).mp (sqEq_symm hsq_EU_b1)
          have hkm' : S.kind m'.label = .nonquadric e he := hm'.symm ▸ hm
          have hmk_b1 := hInd.2.2.2.1 (rm.tailPath p') e he hR_len hkm' b₁ hb₁_P₁ hb₁_ne hb₁_sq
          have hcase_b1 : InQuadSpan S (fun A => rm.signClass A L₂) P₁ R b₁ ∨
              (e = 4 ∧ ∃ (qs : List Label), qs.Nodup ∧ (∀ A ∈ qs, S.kind A = .quadric) ∧
                SqEq P₁ b₁ (rm.signClass m.label L₂ * signProd (fun A => rm.signClass A L₁) qs)) := by
            by_cases hav_R : AvailableAtFront S m'.label R
            · rcases hmk_b1.2.2 hav_R he4 with h1 | ⟨heq4, hrep⟩
              · exact Or.inl h1
              · obtain ⟨R₁, hswR, m'', R₂, rfl, hm''⟩ := hav_R
                obtain ⟨_, qs, hqs_nd, _, hqs_spec, hsq_rep⟩ := hrep m'' R₂ hswR hm''
                have hst_tail : rm.startCut (rm.tailPath p') = L₁ := by
                  rw [← rm.headPath_start (rm.tailPath p'), hL₁_p1]
                rw [hst_tail, hm'] at hsq_rep
                exact Or.inr ⟨heq4, qs, hqs_nd, fun A hA => (hqs_spec A hA).1, hsq_rep⟩
            · exact Or.inl (hmk_b1.1 hav_R)
          have hsq_pair' : SqEq (H ⊔ P₁) y b₁ := by
            change SqEq (rm.field (rm.headPath p') ⊔ P₁) y b₁ at hsq_pair
            rwa [hp'_head] at hsq_pair
          rcases hcase_b1 with ⟨qs, hqs_nd, hqs_spec, hsq_b1_qs⟩ | ⟨heq4, qs, hqs_nd, hqs_quad, hsq_b1_rep⟩
          · have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
              rw [(hqs_spec A hA).1]; intro hc; cases hc
            let β₂ := signProd (fun A => rm.signClass A L₂) qs
            have hβ₂_L₂ : β₂ ∈ rm.lineF L₂ := rm.signProd_mem L₂ hqs_alg
            have hβ₂_P₁ : β₂ ∈ P₁ := rm.end_le p₁ hβ₂_L₂
            have hβ₂_ne : β₂ ≠ 0 := rm.signProd_ne L₂ hqs_alg
            have hsq_pair_β : SqEq (H ⊔ P₁) y β₂ :=
              sqEq_trans hsq_pair' (sqEq_mono le_sup_right hsq_b1_qs)
            have hqs_ne_nil : qs ≠ [] := by
              intro hnil
              have hβ1 : β₂ = 1 := by simp [β₂, hnil, signProd]
              rw [hβ1] at hsq_pair_β
              obtain ⟨s, hsHP, hs2⟩ := (sqEq_one_iff hy0).mp hsq_pair_β
              have hpres : PreservesSquares H (H ⊔ P₁) := by
                have hp := hsp₁.symm.residual.preservesSquares (by omega)
                rwa [sup_comm P₁ H] at hp
              have hsH : s ∈ H := hpres.2 s hsHP (hs2 ▸ hy)
              exact hspan ⟨[], List.nodup_nil, by simp, (sqEq_one_iff hy0).mpr ⟨s, hsH, hs2⟩⟩
            have hnotav_R : ¬ AvailableAtFront S m.label R := by
              intro hav_R
              have hqs_inter : ∀ A ∈ qs, S.Interch A m.label := fun A hA => by
                have hne : A ≠ m.label := by
                  intro h; have hq := (hqs_spec A hA).1; rw [h, hm] at hq; cases hq
                exact available_pairwise_interch S hne (hqs_spec A hA).2 hav_R
              have htr := rm.interch_signProd_transport p₁ hqs_alg (fun A hA => hm'.symm ▸ hqs_inter A hA)
              rw [hL₁_p1] at htr
              let β₁ := signProd (fun A => rm.signClass A L₁) qs
              have hsq_y_β1 : SqEq (H ⊔ P₁) y β₁ :=
                sqEq_trans hsq_pair_β (sqEq_mono le_sup_right (sqEq_symm htr))
              have hβ₁_H : β₁ ∈ H := rm.end_le p₀ (rm.signProd_mem L₁ hqs_alg)
              have hβ₁_ne : β₁ ≠ 0 := rm.signProd_ne L₁ hqs_alg
              obtain ⟨s, hsHP, hs2⟩ := (sqEq_one_iff (mul_ne_zero hy0 hβ₁_ne)).mp
                ((sqEq_iff_mul_isSquare (le_sup_left (a := H) (b := P₁) hβ₁_H) hβ₁_ne).mp hsq_y_β1)
              have hpres : PreservesSquares H (H ⊔ P₁) := by
                have hp := hsp₁.symm.residual.preservesSquares (by omega)
                rwa [sup_comm P₁ H] at hp
              have hsH : s ∈ H := hpres.2 s hsHP (hs2 ▸ H.mul_mem hy hβ₁_H)
              have hsq_H : SqEq H y β₁ :=
                (sqEq_iff_mul_isSquare hβ₁_H hβ₁_ne).mpr ((sqEq_one_iff (mul_ne_zero hy0 hβ₁_ne)).mpr ⟨s, hsH, hs2⟩)
              exact hspan ⟨qs, hqs_nd, fun A hA =>
                ⟨(hqs_spec A hA).1, (swapEquiv_available_iff S hswU).mpr
                  (availableAtFront_cons_of_interch S (hm'.symm ▸ hqs_inter A hA) (hqs_spec A hA).2)⟩, hsq_H⟩
            obtain ⟨zβ, hzβ_mem, _, hzβ_eq⟩ := hsq_pair_β
            let wβ : M := zβ * β₂
            have hwβ_mem : wβ ∈ H ⊔ P₁ := (H ⊔ P₁).mul_mem hzβ_mem (le_sup_right (a := H) (b := P₁) hβ₂_P₁)
            have hwβ2 : wβ ^ 2 = y * β₂ := by dsimp only [wβ]; rw [mul_pow, hzβ_eq]; ring
            have hexch := two_sheet_even_val_transport rm p_pair he4 hm'.symm hm
              (congrArg rm.endCut hp0_eq) (congrArg rm.field hp0_eq) (congrArg rm.field hp1_eq)
              hsp₁.hEP₀ hβ₂_P₁ (Or.inl (hL₂_pair.symm ▸ hβ₂_L₂))
            rcases hsp₁.two_sheet_descent he4 hy hy0 hβ₂_P₁ hβ₂_ne hwβ_mem hwβ2 hexch with
              ⟨C, hCL₁, hC0, hsq_yC, hsq_βC⟩ | ⟨heq4, τ, hτ_K, hτ_inv, hτ_10, hτ_01, _, hsq_yτ⟩
            · exfalso
              let p₁rev : rm.Path [Letter.rev S m'] := rm.rev p₁
              have hst1 : rm.startCut p₁rev = L₂ := rm.rev_start p₁
              have hen1 : rm.endCut p₁rev = L₁ := (rm.rev_end p₁).trans hL₁_p1
              have hfd1 : rm.field p₁rev = P₁ := rm.rev_field p₁
              have hqs_pw : ∀ A ∈ qs, ∀ B ∈ qs, A ≠ B → S.Interch A B := fun A hA B hB hAB =>
                available_pairwise_interch S hAB (hqs_spec A hA).2 (hqs_spec B hB).2
              have htr := rm.alg_transfer p₁rev e he (by simpa [hm'] using hm) qs hqs_nd hqs_alg hqs_pw
                C (hen1.symm ▸ hCL₁) hC0 (by rwa [hfd1, hst1])
              rw [hen1] at htr
              have hsq_H : SqEq H y (signProd (fun A => rm.signClass A L₁) qs) :=
                sqEq_trans hsq_yC (sqEq_mono (rm.end_le p₀) htr.2)
              exact hspan ⟨qs, hqs_nd, fun A hA =>
                ⟨(hqs_spec A hA).1, (swapEquiv_available_iff S hswU).mpr
                  (availableAtFront_cons_of_interch S (htr.1 A hA).2 (hqs_spec A hA).2)⟩, hsq_H⟩
            · have hτβ₂ : (τ ⟨β₂, le_sup_right (a := H) (b := P₁) hβ₂_P₁⟩ : M) =
                  signProd (fun A => rm.signClass A L₀) qs := by
                have hpe := (pair_exchange_signProd rm p_pair he4 hm'.symm hm
                  (congrArg rm.endCut hp0_eq) (congrArg rm.field hp0_eq) (congrArg rm.field hp1_eq)
                  hsp₁.hEP₀ τ hτ_K hτ_inv hτ_10 hτ_01 qs hqs_alg
                  (by rw [hL₀_pair]; exact le_sup_left (a := H) (b := P₁) (rm.start_le p₀ (rm.headPath_start p ▸ rm.signProd_mem L₀ hqs_alg)))
                  (by rw [hL₂_pair]; exact le_sup_right (a := H) (b := P₁) hβ₂_P₁)).2
                have harg : (⟨signProd (fun A => rm.signClass A (rm.endCut p_pair)) qs,
                    by rw [hL₂_pair]; exact le_sup_right (a := H) (b := P₁) hβ₂_P₁⟩ : ↥(H ⊔ P₁)) =
                    ⟨β₂, le_sup_right (a := H) (b := P₁) hβ₂_P₁⟩ :=
                  Subtype.ext (show signProd (fun A => rm.signClass A (rm.endCut p_pair)) qs = β₂ by rw [hL₂_pair])
                rw [harg, hL₀_pair] at hpe
                exact hpe
              rw [hτβ₂] at hsq_yτ
              exact ⟨heq4, hnotav_R, qs, hqs_nd, hqs_ne_nil, hqs_spec, hsq_yτ⟩
          · exfalso
            subst heq4
            have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
              rw [hqs_quad A hA]; intro hc; cases hc
            let γ := signProd (fun A => rm.signClass A L₁) qs
            have hγ_L₁ : γ ∈ rm.lineF L₁ := rm.signProd_mem L₁ hqs_alg
            have hγ0 : γ ≠ 0 := rm.signProd_ne L₁ hqs_alg
            have hsq_pair_rep : SqEq (H ⊔ P₁) y (rm.signClass m.label L₂ * γ) :=
              sqEq_trans hsq_pair' (sqEq_mono le_sup_right hsq_b1_rep)
            obtain ⟨zr, hzr_mem, _, hzr_eq⟩ := hsq_pair_rep
            let wr : M := zr * (rm.signClass m.label L₂ * γ)
            have hδ₂_P₁ : rm.signClass m.label L₂ ∈ P₁ :=
              rm.end_le p₁ (rm.signClass_mem m.label L₂ halg_m)
            have hwr_mem : wr ∈ H ⊔ P₁ :=
              (H ⊔ P₁).mul_mem hzr_mem (le_sup_right (a := H) (b := P₁) (P₁.mul_mem hδ₂_P₁ (hsp₁.hEP₁ hγ_L₁)))
            have hwr2 : wr ^ 2 = y * (rm.signClass m.label L₂ * γ) := by
              dsimp only [wr]; rw [mul_pow, hzr_eq]; ring
            have hp0_hd : rm.headPath p_pair = p₀ := hp0_eq
            have hp1_tl : rm.tailPath p_pair = p₁ := hp1_eq
            exact two_sheet_quartic_contradiction rm p_pair le_rfl hm'.symm hm
              (hp0_hd.symm ▸ hy) hy0 (by rw [hp0_hd]; exact hγ_L₁) hγ0
              (by rw [hp0_hd, hp1_tl]; exact hwr_mem)
              (by rw [hL₂_pair]; exact hwr2)
        obtain ⟨U', hsw0, m'0, R0, rfl, hm'0⟩ := hav
        exact ⟨(hfor_any m'0 R0 hsw0 hm'0).1, fun m' R hsw hm' => (hfor_any m' R hsw hm').2⟩

omit [DecidableEq Label] in
/-- Assertion 4 at length `N + 1` (`LineKernelAt`, §§12.4, 13.4). -/
theorem step_lineKernel (N : ℕ) (hInd : IndAll rm N)
    (hFree : NonalgFreeAt rm (N + 1)) (hAlg : AlgSplitAt rm (N + 1))
    (hMark : MarkedKernelAt rm (N + 1)) :
    LineKernelAt rm (N + 1) := by
  intro W p hlen y hy hy0
  constructor
  · intro hw
    by_cases hleN : W.length ≤ N
    · exact (hInd.2.2.2.2 p hleN y hy hy0).mp hw
    · cases W with
      | nil => exact (hInd.2.2.2.2 p (by simp) y hy hy0).mp hw
      | cons a U =>
        have hU_leN : U.length ≤ N := by simp at hlen; omega
        let p_a := rm.headPath p
        let p_U := rm.tailPath p
        let L₀ := rm.startCut p
        let L₁ := rm.endCut p_a
        let H := rm.field p_a
        let E_U := rm.field p_U
        have hL₀_a : rm.startCut p_a = L₀ := rm.headPath_start p
        have hL₁_U : rm.startCut p_U = L₁ := (rm.head_tail_mid p).symm
        have hfp : rm.field p = H ⊔ E_U := rm.head_tail_field p
        have hyH : y ∈ H := rm.start_le p_a (hL₀_a.symm ▸ hy)
        obtain ⟨w, hw_mem, hw2⟩ := hw
        cases hka : S.kind a.label with
        | nonalgebraic =>
          have hfree := hFree p hlen hka
          obtain ⟨C, hCL₁, hC0, hsq_H, hsq_EU⟩ :=
            hfree.free_descent hyH hy0 E_U.one_mem one_ne_zero (hfp ▸ hw_mem) (by rw [mul_one]; exact hw2)
          obtain ⟨qs, hqs_nd, hqs_spec, hsq_qs⟩ :=
            (hInd.2.2.2.2 p_U hU_leN C (hL₁_U.symm ▸ hCL₁) hC0).mp ((sqEq_one_iff hC0).mp (sqEq_symm hsq_EU))
          rw [hL₁_U] at hsq_qs
          have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
            rw [(hqs_spec A hA).1]; intro hc; cases hc
          have hqs_pw : ∀ A ∈ qs, ∀ B ∈ qs, A ≠ B → S.Interch A B := fun A hA B hB hAB =>
            available_pairwise_interch S hAB (hqs_spec A hA).2 (hqs_spec B hB).2
          let p_a_rev : rm.Path [Letter.rev S a] := rm.rev p_a
          have hst_r : rm.startCut p_a_rev = L₁ := rm.rev_start p_a
          have hen_r : rm.endCut p_a_rev = L₀ := (rm.rev_end p_a).trans hL₀_a
          have hfd_r : rm.field p_a_rev = H := rm.rev_field p_a
          have hsq_rev : SqEq (rm.field p_a_rev)
              (signProd (fun A => rm.signClass A (rm.startCut p_a_rev)) qs) y := by
            rw [hfd_r, hst_r]
            exact sqEq_trans (sqEq_symm (sqEq_mono (rm.end_le p_a) hsq_qs)) (sqEq_symm hsq_H)
          have htr := rm.nonalg_transfer p_a_rev (by simpa using hka) qs hqs_nd hqs_alg hqs_pw
            y (hen_r.symm ▸ hy) hy0 hsq_rev
          rw [hen_r] at htr
          exact ⟨qs, hqs_nd, fun A hA =>
            ⟨(hqs_spec A hA).1, availableAtFront_cons_of_interch S (htr.1 A hA) (hqs_spec A hA).2⟩, htr.2⟩
        | nonquadric e he =>
          have halg_a : S.kind a.label ≠ .nonalgebraic := by rw [hka]; intro hc; cases hc
          have hmk := hMark p e he hlen hka y hyH hy0 ⟨w, hw_mem, hw2⟩
          have hspan_U : InQuadSpan S (fun A => rm.signClass A L₁) H U y := by
            by_cases hav : AvailableAtFront S a.label U
            · by_cases he3 : e = 3
              · rcases hmk.2.1 hav he3 with h1 | h2
                · exact h1
                · exfalso
                  obtain ⟨qs, hqs_nd, hqs_spec, hsq_yδ⟩ := h2
                  have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
                    rw [(hqs_spec A hA).1]; intro hc; cases hc
                  have hqs_inter : ∀ A ∈ qs, S.Interch A a.label := fun A hA => by
                    have hne : A ≠ a.label := by
                      intro h; have hq := (hqs_spec A hA).1; rw [h, hka] at hq; cases hq
                    exact available_pairwise_interch S hne (hqs_spec A hA).2 hav
                  have htr := rm.interch_signProd_transport p_a hqs_alg hqs_inter
                  rw [hL₀_a] at htr
                  let p_a_rev : rm.Path [Letter.rev S a] := rm.rev p_a
                  have hst_r : rm.startCut p_a_rev = L₁ := rm.rev_start p_a
                  have hen_r : rm.endCut p_a_rev = L₀ := (rm.rev_end p_a).trans hL₀_a
                  have hfd_r : rm.field p_a_rev = H := rm.rev_field p_a
                  have hsq_self : SqEq (rm.field p_a_rev) (rm.signClass (Letter.rev S a).label (rm.startCut p_a_rev))
                      (y * signProd (fun A => rm.signClass A L₀) qs) := by
                    rw [hfd_r, hst_r, Letter.rev_label]
                    have h1 := sqEq_trans hsq_yδ (sqEq_symm htr)
                    have h2' := sqEq_mul (sqEq_refl H y) h1
                    have h3 : SqEq H (rm.signClass a.label L₁) (y * (y * rm.signClass a.label L₁)) :=
                      sqEq_symm (sqEq_mul_self_left hyH hy0)
                    exact sqEq_trans h3 h2'
                  exact rm.no_self_transfer p_a_rev (by simpa using hka)
                    ⟨y * signProd (fun A => rm.signClass A L₀) qs,
                      hen_r.symm ▸ (rm.lineF L₀).mul_mem hy (rm.signProd_mem L₀ hqs_alg),
                      mul_ne_zero hy0 (rm.signProd_ne L₀ hqs_alg), hsq_self⟩
              · rcases hmk.2.2 hav (by omega) with h1 | ⟨_, hrep⟩
                · exact h1
                · exfalso
                  obtain ⟨U', hswU, a', R, rfl, ha'⟩ := hav
                  obtain ⟨_, qs, hqs_nd, _, hqs_spec, hsq_rep⟩ := hrep a' R hswU ha'
                  have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
                    rw [(hqs_spec A hA).1]; intro hc; cases hc
                  let p_a_rev : rm.Path [Letter.rev S a] := rm.rev p_a
                  have hst_r : rm.startCut p_a_rev = L₁ := rm.rev_start p_a
                  have hen_r : rm.endCut p_a_rev = L₀ := (rm.rev_end p_a).trans hL₀_a
                  have hfd_r : rm.field p_a_rev = H := rm.rev_field p_a
                  have hsq_self : SqEq (rm.field p_a_rev) (rm.signClass (Letter.rev S a).label (rm.startCut p_a_rev))
                      (y * signProd (fun A => rm.signClass A L₀) qs) := by
                    rw [hfd_r, hst_r, Letter.rev_label]
                    have hq_mem : signProd (fun A => rm.signClass A L₀) qs ∈ H :=
                      rm.start_le p_a (hL₀_a.symm ▸ rm.signProd_mem L₀ hqs_alg)
                    have hq_ne : signProd (fun A => rm.signClass A L₀) qs ≠ 0 := rm.signProd_ne L₀ hqs_alg
                    have h1 := sqEq_mul (sqEq_symm hsq_rep) (sqEq_refl H (signProd (fun A => rm.signClass A L₀) qs))
                    have h2 : SqEq H (rm.signClass a.label L₁)
                        (rm.signClass a.label L₁ * signProd (fun A => rm.signClass A L₀) qs *
                          signProd (fun A => rm.signClass A L₀) qs) :=
                      ⟨(signProd (fun A => rm.signClass A L₀) qs)⁻¹, H.inv_mem hq_mem, inv_ne_zero hq_ne,
                        by field_simp [hq_ne]⟩
                    exact sqEq_trans h2 h1
                  exact rm.no_self_transfer p_a_rev (by simpa using hka)
                    ⟨y * signProd (fun A => rm.signClass A L₀) qs,
                      hen_r.symm ▸ (rm.lineF L₀).mul_mem hy (rm.signProd_mem L₀ hqs_alg),
                      mul_ne_zero hy0 (rm.signProd_ne L₀ hqs_alg), hsq_self⟩
            · exact hmk.1 hav
          obtain ⟨qs, hqs_nd, hqs_spec, hsq_y⟩ := hspan_U
          have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
            rw [(hqs_spec A hA).1]; intro hc; cases hc
          have hqs_pw : ∀ A ∈ qs, ∀ B ∈ qs, A ≠ B → S.Interch A B := fun A hA B hB hAB =>
            available_pairwise_interch S hAB (hqs_spec A hA).2 (hqs_spec B hB).2
          let p_a_rev : rm.Path [Letter.rev S a] := rm.rev p_a
          have hst_r : rm.startCut p_a_rev = L₁ := rm.rev_start p_a
          have hen_r : rm.endCut p_a_rev = L₀ := (rm.rev_end p_a).trans hL₀_a
          have hfd_r : rm.field p_a_rev = H := rm.rev_field p_a
          have htr := rm.alg_transfer p_a_rev e he (by simpa using hka) qs hqs_nd hqs_alg hqs_pw
            y (hen_r.symm ▸ hy) hy0 (by rw [hfd_r, hst_r]; exact sqEq_symm hsq_y)
          rw [hen_r] at htr
          exact ⟨qs, hqs_nd, fun A hA =>
            ⟨(hqs_spec A hA).1, availableAtFront_cons_of_interch S (htr.1 A hA).2 (hqs_spec A hA).2⟩, htr.2⟩
        | quadric =>
          have hnotav : ¬ AvailableAtFront S a.label U :=
            not_available_quadric_of_reduced S (rm.reduced p) hka
          have halg_a : S.kind a.label ≠ .nonalgebraic := by rw [hka]; intro hc; cases hc
          obtain ⟨_, hdisj_U⟩ := (hAlg p hlen halg_a).1 hnotav
          have hs_a := rm.single_alg_split_right p_a halg_a
          rw [hka] at hs_a
          have hdisj_H : ∀ z : M, z ∈ H → z ∈ E_U → z ∈ rm.lineF L₁ :=
            fun z hzH hzE => hdisj_U z (hs_a.hHN hzH) hzE
          have hL₁_le_EU : rm.lineF L₁ ≤ E_U := by rw [← hL₁_U]; exact rm.start_le p_U
          obtain ⟨τ₁, hτ₁_fix, hτ₁_ne, hτ₁_inv, hnorm_L₁, hnorm_sq⟩ :=
            hs_a.quad_involution_and_norm hL₁_le_EU hdisj_H
          obtain ⟨s', hs'EU, hs'2⟩ := hnorm_sq hyH hy0 E_U.one_mem one_ne_zero (hfp ▸ hw_mem) (by rw [mul_one]; exact hw2)
          have hnorm_ne : y * (τ₁ ⟨y, hyH⟩ : M) ≠ 0 := by
            intro h0
            rcases mul_eq_zero.mp h0 with hy0' | hτ0
            · exact hy0 hy0'
            · have h1 := congrArg (fun q => (τ₁ q : M)) (Subtype.ext hτ0 : τ₁ ⟨y, hyH⟩ = 0)
              rw [hτ₁_inv, map_zero] at h1
              exact hy0 h1
          obtain ⟨qs_n, hqsn_nd, hqsn_spec, hsq_qsn⟩ :=
            (hInd.2.2.2.2 p_U hU_leN (y * (τ₁ ⟨y, hyH⟩ : M)) (hL₁_U.symm ▸ hnorm_L₁ y hyH) hnorm_ne).mp
              ⟨s', hs'EU, hs'2⟩
          rw [hL₁_U] at hsq_qsn
          have hnorm_one := rm.quadric_power_norm_zero_of_span p_a hka τ₁ hτ₁_fix hτ₁_ne y
            (hL₀_a.symm ▸ hy) hy0 ⟨qs_n, hqsn_nd, fun q hq => (hqsn_spec q hq).1, hsq_qsn⟩
          obtain ⟨u, huL₁, hu2⟩ := (sqEq_one_iff hnorm_ne).mp hnorm_one
          obtain ⟨β, hβL₁, hβ0, hβ_sq_EU, hsq_yβ⟩ :=
            hs_a.quadric_involution_descent hL₁_le_EU hdisj_H τ₁ hτ₁_fix hτ₁_ne
              hyH hy0 (hfp ▸ hw_mem) hw2 huL₁ hu2.symm
          obtain ⟨qs, hqs_nd, hqs_spec, hsq_βqs⟩ :=
            (hInd.2.2.2.2 p_U hU_leN β (hL₁_U.symm ▸ hβL₁) hβ0).mp hβ_sq_EU
          rw [hL₁_U] at hsq_βqs
          have hqs_alg : ∀ A ∈ qs, S.kind A ≠ .nonalgebraic := fun A hA => by
            rw [(hqs_spec A hA).1]; intro hc; cases hc
          have hqs_pw : ∀ A ∈ qs, ∀ B ∈ qs, A ≠ B → S.Interch A B := fun A hA B hB hAB =>
            available_pairwise_interch S hAB (hqs_spec A hA).2 (hqs_spec B hB).2
          have hsq_y_qs : SqEq H y (signProd (fun A => rm.signClass A L₁) qs) :=
            sqEq_trans hsq_yβ (sqEq_mono (rm.end_le p_a) hsq_βqs)
          let p_a_rev : rm.Path [Letter.rev S a] := rm.rev p_a
          have hst_r : rm.startCut p_a_rev = L₁ := rm.rev_start p_a
          have hen_r : rm.endCut p_a_rev = L₀ := (rm.rev_end p_a).trans hL₀_a
          have hfd_r : rm.field p_a_rev = H := rm.rev_field p_a
          have hs_a_L0 := rm.single_alg_split p_a halg_a
          rw [hka, hL₀_a] at hs_a_L0
          obtain ⟨τ₀, hτ₀_fix, hτ₀_ne, _, hnorm_L0, _⟩ :=
            hs_a_L0.quad_involution_and_norm le_rfl (fun _ _ hz => hz)
          have hβ1_H : signProd (fun A => rm.signClass A L₁) qs ∈ H :=
            rm.end_le p_a (rm.signProd_mem L₁ hqs_alg)
          have hnorm_opp_one : SqEq (rm.lineF L₀)
              (signProd (fun A => rm.signClass A L₁) qs * (τ₀ ⟨signProd (fun A => rm.signClass A L₁) qs, hβ1_H⟩ : M)) 1 := by
            obtain ⟨z, hzH, hz0, hy_eq⟩ := sqEq_symm hsq_y_qs
            have hτ0_y : (τ₀ ⟨y, hyH⟩ : M) = y := hτ₀_fix y hy
            have hτ_eq : (τ₀ ⟨signProd (fun A => rm.signClass A L₁) qs, hβ1_H⟩ : M) =
                (τ₀ ⟨z, hzH⟩ : M) ^ 2 * y := by
              have hel : (⟨signProd (fun A => rm.signClass A L₁) qs, hβ1_H⟩ : ↥H) =
                  ⟨z, hzH⟩ ^ 2 * ⟨y, hyH⟩ := Subtype.ext hy_eq
              have h1 := congrArg (fun q => (τ₀ q : M)) hel
              rw [map_mul, map_pow, Subfield.coe_mul, SubmonoidClass.coe_pow, hτ0_y] at h1
              exact h1
            have hprod : signProd (fun A => rm.signClass A L₁) qs *
                (τ₀ ⟨signProd (fun A => rm.signClass A L₁) qs, hβ1_H⟩ : M) =
                (z * (τ₀ ⟨z, hzH⟩ : M) * y) ^ 2 := by
              rw [hτ_eq, hy_eq]; ring
            have hz_norm_L0 : z * (τ₀ ⟨z, hzH⟩ : M) ∈ rm.lineF L₀ := hnorm_L0 z hzH
            have hne_zτ : z * (τ₀ ⟨z, hzH⟩ : M) * y ≠ 0 := by
              intro h0
              have : signProd (fun A => rm.signClass A L₁) qs *
                  (τ₀ ⟨signProd (fun A => rm.signClass A L₁) qs, hβ1_H⟩ : M) = 0 := by
                rw [hprod, h0]; ring
              exact mul_ne_zero (rm.signProd_ne L₁ hqs_alg) (by
                rw [hτ_eq]; exact mul_ne_zero (pow_ne_zero 2 (fun hzτ0 => by
                  have hτ0_0 : τ₀ ⟨z, hzH⟩ = τ₀ 0 :=
                    Subtype.ext (by rw [hzτ0, map_zero]; rfl)
                  exact hz0 (congrArg (Subtype.val : ↥H → M) (τ₀.injective hτ0_0)))) hy0) this
            exact ⟨z * (τ₀ ⟨z, hzH⟩ : M) * y, (rm.lineF L₀).mul_mem hz_norm_L0 hy, hne_zτ, by rw [hprod, mul_one]⟩
          let eH : ↥(rm.field p_a_rev) ≃+* ↥H :=
            { toFun := fun z => ⟨z.1, hfd_r ▸ z.2⟩, invFun := fun z => ⟨z.1, hfd_r.symm ▸ z.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl,
              map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
          let τ₀' : ↥(rm.field p_a_rev) ≃+* ↥(rm.field p_a_rev) := (eH.trans τ₀).trans eH.symm
          have hβ1_rev : signProd (fun A => rm.signClass A (rm.startCut p_a_rev)) qs ∈ rm.field p_a_rev := by
            rw [hfd_r, hst_r]; exact hβ1_H
          have hnorm_opp_rev : SqEq (rm.lineF (rm.endCut p_a_rev))
              (signProd (fun A => rm.signClass A (rm.startCut p_a_rev)) qs *
                (τ₀' ⟨signProd (fun A => rm.signClass A (rm.startCut p_a_rev)) qs, hβ1_rev⟩ : M)) 1 := by
            have hval : (τ₀' ⟨signProd (fun A => rm.signClass A (rm.startCut p_a_rev)) qs, hβ1_rev⟩ : M) =
                (τ₀ ⟨signProd (fun A => rm.signClass A L₁) qs, hβ1_H⟩ : M) :=
              congrArg (fun q => (τ₀ q : M))
                (Subtype.ext (by change signProd (fun A => rm.signClass A (rm.startCut p_a_rev)) qs = _; rw [hst_r]))
            rw [hen_r, hval, hst_r]
            exact hnorm_opp_one
          have hqs_inter : ∀ A ∈ qs, A ≠ a.label → S.Interch A a.label :=
            rm.quadric_power_norm_interch p_a_rev (by simpa using hka) τ₀'
              (fun x hx => by
                have h1 := hτ₀_fix x (hen_r ▸ hx)
                simpa [τ₀', eH] using h1)
              (fun h1 => hτ₀_ne (RingEquiv.ext fun z => Subtype.ext (by
                have := congrArg (fun f : ↥(rm.field p_a_rev) ≃+* ↥(rm.field p_a_rev) => (f (eH.symm z) : M)) h1
                simpa [τ₀', eH] using this)))
              qs hqs_nd hqs_alg hqs_pw hβ1_rev hnorm_opp_rev
          have hqs_ne_a : ∀ A ∈ qs, A ≠ a.label := fun A hA hAa => hnotav (hAa ▸ (hqs_spec A hA).2)
          have hqs_inter_a : ∀ A ∈ qs, S.Interch A a.label := fun A hA => hqs_inter A hA (hqs_ne_a A hA)
          have htr := rm.interch_signProd_transport p_a hqs_alg hqs_inter_a
          rw [hL₀_a] at htr
          have hsq_H_L0 : SqEq H y (signProd (fun A => rm.signClass A L₀) qs) :=
            sqEq_trans hsq_y_qs (sqEq_symm htr)
          let β₀ := signProd (fun A => rm.signClass A L₀) qs
          have hβ₀_L0 : β₀ ∈ rm.lineF L₀ := rm.signProd_mem L₀ hqs_alg
          have hβ₀_ne : β₀ ≠ 0 := rm.signProd_ne L₀ hqs_alg
          have hprod_sq : ∃ v ∈ H, v ^ 2 = y * β₀ :=
            (sqEq_one_iff (mul_ne_zero hy0 hβ₀_ne)).mp
              ((sqEq_iff_mul_isSquare (rm.start_le p_a (hL₀_a.symm ▸ hβ₀_L0)) hβ₀_ne).mp hsq_H_L0)
          rcases hs_a_L0.quadratic_eq_and_sq_cases.2.2 (y * β₀)
              ((rm.lineF L₀).mul_mem hy hβ₀_L0) (mul_ne_zero hy0 hβ₀_ne) hprod_sq with h1 | hΔ
          · exact ⟨qs, hqs_nd, fun A hA =>
              ⟨(hqs_spec A hA).1, availableAtFront_cons_of_interch S (hqs_inter_a A hA) (hqs_spec A hA).2⟩,
              (sqEq_iff_mul_isSquare hβ₀_L0 hβ₀_ne).mpr h1⟩
          · have ha_notin : a.label ∉ qs := fun h => hqs_ne_a a.label h rfl
            have hδa_L0 : rm.signClass a.label L₀ ∈ rm.lineF L₀ := rm.signClass_mem a.label L₀ halg_a
            have hδa_ne : rm.signClass a.label L₀ ≠ 0 := rm.signClass_ne a.label L₀ halg_a
            have hsq_aqs : SqEq (rm.lineF L₀) y (rm.signClass a.label L₀ * β₀) := by
              have h1 := sqEq_mul (sqEq_refl (rm.lineF L₀) (rm.signClass a.label L₀)) hΔ
              have h2 : SqEq (rm.lineF L₀) (y * (rm.signClass a.label L₀ * β₀)) 1 := by
                have hmul : rm.signClass a.label L₀ * (y * β₀) = y * (rm.signClass a.label L₀ * β₀) := by ring
                rw [← hmul]
                exact sqEq_trans h1 ⟨rm.signClass a.label L₀, hδa_L0, hδa_ne, by ring⟩
              exact (sqEq_iff_mul_isSquare ((rm.lineF L₀).mul_mem hδa_L0 hβ₀_L0) (mul_ne_zero hδa_ne hβ₀_ne)).mpr h2
            refine ⟨a.label :: qs, List.nodup_cons.mpr ⟨ha_notin, hqs_nd⟩, ?_, by simpa [signProd_cons] using hsq_aqs⟩
            intro A hA
            rcases List.mem_cons.mp hA with rfl | hAqs
            · exact ⟨hka, ⟨a :: U, swapEquiv_refl S _, a, U, rfl, rfl⟩⟩
            · exact ⟨(hqs_spec A hAqs).1, availableAtFront_cons_of_interch S (hqs_inter_a A hAqs) (hqs_spec A hAqs).2⟩
  · exact rm.inQuadSpan_to_square p

/-- Master Joint Length Induction (§§12–13 & §18.1–18.2):
given the §18.1 two-nonalgebraic-ends freeness input `h_two_nonalg`, all five simultaneous
assertions hold for reduced words of EVERY length `N`. -/
theorem joint_word_induction
    (h_two_nonalg : ∀ N, IndAll rm N →
      ∀ {a c : Letter Label} {I : List (Letter Label)} (p : rm.Path (a :: (I ++ [c]))),
        (a :: (I ++ [c])).length = N + 1 →
        S.kind a.label = .nonalgebraic → S.kind c.label = .nonalgebraic →
        FreeOver (rm.lineF (rm.endCut (rm.headPath p))) (rm.field (rm.headPath p)) (rm.field (rm.tailPath p))) :
    ∀ N : ℕ, IndAll rm N := by
  intro N
  induction N with
  | zero => exact indAll_zero rm
  | succ N ih =>
    have h0 : NonalgFreeAt rm (N + 1) := step_nonalgFree rm N ih (h_two_nonalg N ih)
    have h2 : OppEndsAt rm (N + 1) := step_oppEnds rm N ih
    have h1 : AlgSplitAt rm (N + 1) := step_algSplit rm N ih.1 ih.2.1 h2
    have h3 : MarkedKernelAt rm (N + 1) := step_markedKernel rm N ih h2 h1
    have h4 : LineKernelAt rm (N + 1) := step_lineKernel rm N ih h0 h1 h3
    exact ⟨h0, h1, h2, h3, h4⟩

/-- Exact Line-Kernel Corollary (§12.5 & §13.4): on EVERY reduced mixed billiard path `p`,
an element `y ∈ lineF (startCut p)ˣ` becomes a square in `field p` iff it lies in `V(W)`. -/
theorem line_kernel_exact
    (h_two_nonalg : ∀ N, IndAll rm N →
      ∀ {a c : Letter Label} {I : List (Letter Label)} (p : rm.Path (a :: (I ++ [c]))),
        (a :: (I ++ [c])).length = N + 1 →
        S.kind a.label = .nonalgebraic → S.kind c.label = .nonalgebraic →
        FreeOver (rm.lineF (rm.endCut (rm.headPath p))) (rm.field (rm.headPath p)) (rm.field (rm.tailPath p)))
    {W : List (Letter Label)} (p : rm.Path W) {y : M}
    (hy : y ∈ rm.lineF (rm.startCut p)) (hy0 : y ≠ 0) :
    (∃ w ∈ rm.field p, w ^ 2 = y) ↔
      InQuadSpan S (fun A => rm.signClass A (rm.startCut p)) (rm.lineF (rm.startCut p)) W y :=
  (joint_word_induction rm h_two_nonalg W.length).2.2.2.2 p le_rfl y hy hy0

end JointInductionCore

end Ivrii.Formal
