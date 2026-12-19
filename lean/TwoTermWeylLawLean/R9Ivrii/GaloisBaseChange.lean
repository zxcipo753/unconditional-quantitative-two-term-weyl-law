module
public import TwoTermWeylLawLean.R9Ivrii.WordCombinatorics
public import TwoTermWeylLawLean.R9Ivrii.SymmetricGroupSign
public import TwoTermWeylLawLean.R9Ivrii.OneSheetDescent
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! ## Square-class algebra, quadric involution descent, and Galois base change (§§12.1–12.4, §13.4)

Bridging infrastructure for `JointWordInduction`:
1. Square-class equivalence `SqEq F a b`, toggle/symmetric-difference arithmetic for products
   of mirror sign classes (`signProd`, `toggleList`, `InQuadSpan`), and `AvailableAtFront`
   compatibility with appending a non-matching end letter;
2. Quadric involution descent (`quadric_involution_descent`, §12.4 lines 3300–3309);
3. Natural irrationalities / Galois base change (`galois_base_change`), regular base change
   (`regular_disjoint_of_finite`), and residual `S_{e-1}` splitting over one marked sheet
   (`sym_residual_splitting`). -/

@[expose] public section
noncomputable section

open Equiv

namespace Ivrii.Formal

section SquareClassAlgebra

variable {M : Type*} [Field M]

/-- Two elements `a, b ∈ M` have the same square class over subfield `F ≤ M`
if `a = z^2 * b` for some nonzero `z ∈ F`. -/
def SqEq (F : Subfield M) (a b : M) : Prop :=
  ∃ z ∈ F, z ≠ 0 ∧ a = z ^ 2 * b

theorem sqEq_refl (F : Subfield M) (a : M) : SqEq F a a :=
  ⟨1, F.one_mem, one_ne_zero, by ring⟩

theorem sqEq_symm {F : Subfield M} {a b : M} (h : SqEq F a b) : SqEq F b a := by
  obtain ⟨z, hzF, hz0, hab⟩ := h
  refine ⟨z⁻¹, F.inv_mem hzF, inv_ne_zero hz0, ?_⟩
  rw [hab, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hz0), one_mul]

theorem sqEq_trans {F : Subfield M} {a b c : M} (h1 : SqEq F a b) (h2 : SqEq F b c) :
    SqEq F a c := by
  obtain ⟨z1, hz1F, hz10, h1⟩ := h1
  obtain ⟨z2, hz2F, hz20, h2⟩ := h2
  refine ⟨z1 * z2, F.mul_mem hz1F hz2F, mul_ne_zero hz10 hz20, ?_⟩
  rw [h1, h2]; ring

theorem sqEq_mul {F : Subfield M} {a₁ b₁ a₂ b₂ : M}
    (h1 : SqEq F a₁ b₁) (h2 : SqEq F a₂ b₂) : SqEq F (a₁ * a₂) (b₁ * b₂) := by
  obtain ⟨z1, hz1F, hz10, h1⟩ := h1
  obtain ⟨z2, hz2F, hz20, h2⟩ := h2
  refine ⟨z1 * z2, F.mul_mem hz1F hz2F, mul_ne_zero hz10 hz20, ?_⟩
  rw [h1, h2]; ring

theorem sqEq_mono {F₁ F₂ : Subfield M} (hle : F₁ ≤ F₂) {a b : M} (h : SqEq F₁ a b) :
    SqEq F₂ a b := by
  obtain ⟨z, hz, hz0, heq⟩ := h
  exact ⟨z, hle hz, hz0, heq⟩

theorem sqEq_one_iff {F : Subfield M} {a : M} (ha : a ≠ 0) :
    SqEq F a 1 ↔ ∃ z ∈ F, z ^ 2 = a := by
  constructor
  · rintro ⟨z, hzF, _, heq⟩
    exact ⟨z, hzF, by rw [heq, mul_one]⟩
  · rintro ⟨z, hzF, hz2⟩
    refine ⟨z, hzF, fun h0 => ha (by rw [← hz2, h0]; ring), ?_⟩
    rw [hz2, mul_one]

theorem sqEq_iff_mul_isSquare {F : Subfield M} {a b : M} (hb : b ∈ F) (hb0 : b ≠ 0) :
    SqEq F a b ↔ SqEq F (a * b) 1 := by
  constructor
  · rintro ⟨z, hzF, hz0, hab⟩
    refine ⟨z * b, F.mul_mem hzF hb, mul_ne_zero hz0 hb0, ?_⟩
    rw [hab]; ring
  · rintro ⟨z, hzF, hz0, hab⟩
    refine ⟨z / b, F.div_mem hzF hb, div_ne_zero hz0 hb0, ?_⟩
    rw [mul_one] at hab
    rw [div_pow, div_mul_eq_mul_div, ← hab]
    field_simp [hb0]

theorem sqEq_mul_self_left {F : Subfield M} {c a : M} (hc : c ∈ F) (hc0 : c ≠ 0) :
    SqEq F (c * (c * a)) a :=
  ⟨c, hc, hc0, by ring⟩

/-- Product of sign classes over a list of labels. -/
def signProd {Label : Type*} (δ : Label → M) (L : List Label) : M :=
  (L.map δ).prod

theorem signProd_nil {Label : Type*} (δ : Label → M) : signProd δ [] = 1 := rfl

theorem signProd_cons {Label : Type*} (δ : Label → M) (a : Label) (L : List Label) :
    signProd δ (a :: L) = δ a * signProd δ L := rfl

theorem signProd_mem {Label : Type*} {F : Subfield M} {δ : Label → M} {L : List Label}
    (hmem : ∀ a ∈ L, δ a ∈ F) : signProd δ L ∈ F := by
  induction L with
  | nil => exact F.one_mem
  | cons a L ih =>
    exact F.mul_mem (hmem a List.mem_cons_self) (ih fun b hb => hmem b (List.mem_cons_of_mem a hb))

theorem signProd_ne_zero {Label : Type*} {δ : Label → M} {L : List Label}
    (hne : ∀ a ∈ L, δ a ≠ 0) : signProd δ L ≠ 0 := by
  induction L with
  | nil => exact one_ne_zero
  | cons a L ih =>
    exact mul_ne_zero (hne a List.mem_cons_self) (ih fun b hb => hne b (List.mem_cons_of_mem a hb))

theorem signProd_perm {Label : Type*} (δ : Label → M) {L₁ L₂ : List Label}
    (hp : L₁.Perm L₂) : signProd δ L₁ = signProd δ L₂ :=
  (hp.map δ).prod_eq

/-- Toggle membership of `a` in a nodup list `L` (modulo `𝔽₂` addition of labels). -/
def toggleList {Label : Type*} [DecidableEq Label] (a : Label) (L : List Label) : List Label :=
  if a ∈ L then L.erase a else a :: L

theorem toggleList_nodup {Label : Type*} [DecidableEq Label] (a : Label) {L : List Label}
    (hL : L.Nodup) : (toggleList a L).Nodup := by
  unfold toggleList
  split_ifs with ha
  · exact hL.erase a
  · exact List.nodup_cons.mpr ⟨ha, hL⟩

theorem mem_toggleList {Label : Type*} [DecidableEq Label] (a b : Label) {L : List Label}
    (hL : L.Nodup) :
    b ∈ toggleList a L ↔ (b ∈ L ∧ b ≠ a) ∨ (b = a ∧ a ∉ L) := by
  unfold toggleList
  split_ifs with ha
  · rw [hL.mem_erase_iff]
    constructor
    · intro ⟨hne, hb⟩; exact Or.inl ⟨hb, hne⟩
    · rintro (⟨hb, hne⟩ | ⟨_, hna⟩)
      · exact ⟨hne, hb⟩
      · exact absurd ha hna
  · simp only [List.mem_cons]
    constructor
    · rintro (rfl | hb)
      · exact Or.inr ⟨rfl, ha⟩
      · exact Or.inl ⟨hb, fun h => ha (h ▸ hb)⟩
    · rintro (⟨hb, _⟩ | ⟨rfl, _⟩)
      · exact Or.inr hb
      · exact Or.inl rfl

theorem mem_toggleList_of_ne {Label : Type*} [DecidableEq Label] {a b : Label} (hba : b ≠ a)
    {L : List Label} (hL : L.Nodup) :
    b ∈ toggleList a L ↔ b ∈ L := by
  rw [mem_toggleList a b hL]
  constructor
  · rintro (⟨hb, _⟩ | ⟨rfl, _⟩)
    · exact hb
    · exact absurd rfl hba
  · intro hb; exact Or.inl ⟨hb, hba⟩

theorem signProd_toggle_sqEq {Label : Type*} [DecidableEq Label] {F : Subfield M}
    {δ : Label → M} (a : Label) (L : List Label)
    (haF : δ a ∈ F) (ha0 : δ a ≠ 0) :
    SqEq F (δ a * signProd δ L) (signProd δ (toggleList a L)) := by
  unfold toggleList
  split_ifs with ha
  · have hperm : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
    rw [signProd_perm δ hperm, signProd_cons]
    exact sqEq_mul_self_left haF ha0
  · exact sqEq_refl F _

/-- Symmetric difference of two nodup lists of labels, computed by toggling elements of `A` into `B`. -/
def symmDiffList {Label : Type*} [DecidableEq Label] (A B : List Label) : List Label :=
  A.foldr toggleList B

theorem symmDiffList_nodup {Label : Type*} [DecidableEq Label] (A : List Label) {B : List Label}
    (hB : B.Nodup) : (symmDiffList A B).Nodup := by
  induction A with
  | nil => exact hB
  | cons a A ih => exact toggleList_nodup a ih

theorem mem_symmDiffList_subset {Label : Type*} [DecidableEq Label] (A : List Label)
    {B : List Label} (hB : B.Nodup) {x : Label} (hx : x ∈ symmDiffList A B) :
    x ∈ A ∨ x ∈ B := by
  induction A with
  | nil => exact Or.inr hx
  | cons a A ih =>
    have hnd := symmDiffList_nodup A hB
    change x ∈ toggleList a (symmDiffList A B) at hx
    rw [mem_toggleList a x hnd] at hx
    rcases hx with ⟨hx', _⟩ | ⟨rfl, _⟩
    · rcases ih hx' with hA | hB'
      · exact Or.inl (List.mem_cons_of_mem a hA)
      · exact Or.inr hB'
    · exact Or.inl List.mem_cons_self

theorem signProd_mul_sqEq {Label : Type*} [DecidableEq Label] {F : Subfield M}
    {δ : Label → M} (A B : List Label)
    (hAF : ∀ a ∈ A, δ a ∈ F) (hA0 : ∀ a ∈ A, δ a ≠ 0) :
    SqEq F (signProd δ A * signProd δ B) (signProd δ (symmDiffList A B)) := by
  induction A with
  | nil =>
    rw [signProd_nil, one_mul]
    exact sqEq_refl F _
  | cons a A ih =>
    rw [signProd_cons, mul_assoc]
    have h1 := ih (fun x hx => hAF x (List.mem_cons_of_mem a hx))
      (fun x hx => hA0 x (List.mem_cons_of_mem a hx))
    have h2 : SqEq F (δ a * (signProd δ A * signProd δ B)) (δ a * signProd δ (symmDiffList A B)) :=
      sqEq_mul (sqEq_refl F (δ a)) h1
    exact sqEq_trans h2
      (signProd_toggle_sqEq a (symmDiffList A B) (hAF a List.mem_cons_self) (hA0 a List.mem_cons_self))

/-- The square-class span `V(W)` of available quadric sign classes at the front of `W` (§12.1). -/
def InQuadSpan {Label : Type*} (S : WordSystem Label) (δ : Label → M)
    (K : Subfield M) (W : List (Letter Label)) (x : M) : Prop :=
  ∃ Qs : List Label, Qs.Nodup ∧
    (∀ q ∈ Qs, S.kind q = .quadric ∧ AvailableAtFront S q W) ∧
    SqEq K x (signProd δ Qs)

theorem inQuadSpan_one {Label : Type*} (S : WordSystem Label) (δ : Label → M)
    (K : Subfield M) (W : List (Letter Label)) : InQuadSpan S δ K W 1 :=
  ⟨[], List.nodup_nil, by simp, sqEq_refl K 1⟩

theorem inQuadSpan_of_sqEq {Label : Type*} {S : WordSystem Label} {δ : Label → M}
    {K : Subfield M} {W : List (Letter Label)} {x y : M}
    (hxy : SqEq K x y) (hy : InQuadSpan S δ K W y) : InQuadSpan S δ K W x := by
  obtain ⟨Qs, hnd, hQ, hsq⟩ := hy
  exact ⟨Qs, hnd, hQ, sqEq_trans hxy hsq⟩

theorem inQuadSpan_of_swapEquiv {Label : Type*} {S : WordSystem Label} {δ : Label → M}
    {K : Subfield M} {W₁ W₂ : List (Letter Label)} (hsw : SwapEquiv S W₁ W₂) {x : M}
    (hx : InQuadSpan S δ K W₁ x) : InQuadSpan S δ K W₂ x := by
  obtain ⟨Qs, hnd, hQ, hsq⟩ := hx
  exact ⟨Qs, hnd, fun q hq => ⟨(hQ q hq).1, (swapEquiv_available_iff S hsw).mp (hQ q hq).2⟩, hsq⟩

theorem inQuadSpan_mul {Label : Type*} [DecidableEq Label] {S : WordSystem Label}
    {δ : Label → M} {K : Subfield M} {W : List (Letter Label)} {x y : M}
    (hδF : ∀ q, S.kind q = .quadric → δ q ∈ K)
    (hδ0 : ∀ q, S.kind q = .quadric → δ q ≠ 0)
    (hx : InQuadSpan S δ K W x) (hy : InQuadSpan S δ K W y) :
    InQuadSpan S δ K W (x * y) := by
  obtain ⟨Q₁, hnd₁, hQ₁, hsq₁⟩ := hx
  obtain ⟨Q₂, hnd₂, hQ₂, hsq₂⟩ := hy
  refine ⟨symmDiffList Q₁ Q₂, symmDiffList_nodup Q₁ hnd₂, ?_, ?_⟩
  · intro q hq
    rcases mem_symmDiffList_subset Q₁ hnd₂ hq with h1 | h2
    · exact hQ₁ q h1
    · exact hQ₂ q h2
  · exact sqEq_trans (sqEq_mul hsq₁ hsq₂)
      (signProd_mul_sqEq Q₁ Q₂ (fun q hq => hδF q (hQ₁ q hq).1) (fun q hq => hδ0 q (hQ₁ q hq).1))

/-- Combinatorial helper for §12.2 / §13.4: appending a letter `c` whose label differs from `a`
does not change whether `a` is available at the front. -/
theorem availableAtFront_append_singleton_of_ne {Label : Type*} (S : WordSystem Label)
    {a : Label} {I : List (Letter Label)} {c : Letter Label} (hne : a ≠ c.label) :
    AvailableAtFront S a (I ++ [c]) ↔ AvailableAtFront S a I := by
  rw [availableAtFront_iff_canMoveFront, availableAtFront_iff_canMoveFront]
  constructor
  · rintro ⟨pre, x, post, heq, hxa, hpre⟩
    have hlt : pre.length < I.length := by
      have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      by_contra hge
      have hpeq : pre.length = I.length := by omega
      have hidx := congrArg (fun L => L[pre.length]?) heq
      have hL : (I ++ [c])[pre.length]? = some c := by rw [hpeq]; simp
      have hR : (pre ++ x :: post)[pre.length]? = some x := by simp
      rw [hL, hR] at hidx
      cases hidx
      exact hne hxa.symm
    have hpre_eq : pre = I.take pre.length := by
      have h1 := congrArg (List.take pre.length) heq
      rw [List.take_append_of_le_length (by omega), List.take_left] at h1
      exact h1.symm
    have hx_eq : I[pre.length]? = some x := by
      have h1 := congrArg (fun L => L[pre.length]?) heq
      rw [List.getElem?_append_left hlt] at h1
      simpa using h1
    have hI_eq : I = pre ++ x :: I.drop (pre.length + 1) := by
      have hdrop : I.drop pre.length = x :: I.drop (pre.length + 1) := by
        have hx' : I[pre.length] = x := by
          have := List.getElem?_eq_getElem hlt
          rw [this] at hx_eq
          exact Option.some.inj hx_eq
        rw [← hx']
        exact List.drop_eq_getElem_cons hlt
      calc I = I.take pre.length ++ I.drop pre.length := (List.take_append_drop pre.length I).symm
        _ = pre ++ x :: I.drop (pre.length + 1) := by rw [← hpre_eq, hdrop]
    exact ⟨pre, x, I.drop (pre.length + 1), hI_eq, hxa, hpre⟩
  · rintro ⟨pre, x, post, rfl, hxa, hpre⟩
    exact ⟨pre, x, post ++ [c], by simp [List.append_assoc], hxa, hpre⟩

/-- If `a` is available at the front of `I ++ [c]` with `a = c.label`, then either `a` is
already available at the front of `I`, OR every letter of `I` is interchangeable with `a`. -/
theorem availableAtFront_append_singleton_cases {Label : Type*} (S : WordSystem Label)
    {a : Label} {I : List (Letter Label)} {c : Letter Label}
    (hav : AvailableAtFront S a (I ++ [c])) :
    AvailableAtFront S a I ∨ (c.label = a ∧ ∀ y ∈ I, S.Interch a y.label) := by
  obtain ⟨pre, x, post, heq, hxa, hpre⟩ := (availableAtFront_iff_canMoveFront S a (I ++ [c])).mp hav
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  by_cases hlt : pre.length < I.length
  · left
    rw [availableAtFront_iff_canMoveFront]
    have hpre_eq : pre = I.take pre.length := by
      have h1 := congrArg (List.take pre.length) heq
      rw [List.take_append_of_le_length (by omega), List.take_left] at h1
      exact h1.symm
    have hx_eq : I[pre.length]? = some x := by
      have h1 := congrArg (fun L => L[pre.length]?) heq
      rw [List.getElem?_append_left hlt] at h1
      simpa using h1
    have hI_eq : I = pre ++ x :: I.drop (pre.length + 1) := by
      have hx' : I[pre.length] = x := by
        have := List.getElem?_eq_getElem hlt
        rw [this] at hx_eq
        exact Option.some.inj hx_eq
      have hdrop : I.drop pre.length = x :: I.drop (pre.length + 1) := by
        rw [← hx']; exact List.drop_eq_getElem_cons hlt
      calc I = I.take pre.length ++ I.drop pre.length := (List.take_append_drop pre.length I).symm
        _ = pre ++ x :: I.drop (pre.length + 1) := by rw [← hpre_eq, hdrop]
    exact ⟨pre, x, I.drop (pre.length + 1), hI_eq, hxa, hpre⟩
  · right
    have hpeq : pre.length = I.length := by omega
    have hpreI : pre = I := by
      have h1 := congrArg (List.take I.length) heq
      rw [List.take_left, ← hpeq, List.take_left] at h1
      exact h1.symm
    subst hpreI
    have htail := List.append_cancel_left heq
    cases htail
    exact ⟨hxa, hpre⟩

end SquareClassAlgebra

section QuadricInvolutionDescent

variable {M : Type*} [Field M] [CharZero M]

/-- Quadric involution descent (§12.4 lines 3300–3309):
if `H` is a quadratic extension of `K₁` disjoint from `E` over `K₁` (`H ⊓ E = K₁`),
with involution `τ` of `H ⊔ E` fixing `E` and preserving `H`, and `a ∈ Hˣ` becomes a square
in `H ⊔ E` (`w^2 = a`) while its `H/K₁`-norm `a * τ a` is a square in `K₁`, then `[a]`
in `H` agrees with `[β]` for some `β ∈ K₁ˣ` which becomes a square in `E`. -/
theorem quadric_involution_descent {K₁ H E : Subfield M}
    (hKH : K₁ ≤ H)
    (τ : ↥(H ⊔ E) ≃+* ↥(H ⊔ E))
    (hτ_inv : ∀ z : ↥(H ⊔ E), τ (τ z) = z)
    (hτ_H : ∀ z : ↥(H ⊔ E), (z : M) ∈ H → (τ z : M) ∈ H)
    (hfix_E : ∀ z : ↥(H ⊔ E), τ z = z → (z : M) ∈ E)
    (hcap : ∀ x : M, x ∈ H → x ∈ E → x ∈ K₁)
    {d : M} (hdH : d ∈ H) (hd0 : d ≠ 0)
    (hd_neg : (τ ⟨d, le_sup_left (a := H) (b := E) hdH⟩ : M) = -d)
    {a w u : M} (haH : a ∈ H) (ha0 : a ≠ 0)
    (hwHE : w ∈ H ⊔ E) (hw2 : w ^ 2 = a)
    (huK : u ∈ K₁)
    (hnorm : a * (τ ⟨a, le_sup_left (a := H) (b := E) haH⟩ : M) = u ^ 2) :
    ∃ β ∈ K₁, β ≠ 0 ∧ (∃ s ∈ E, s ^ 2 = β) ∧ SqEq H a β := by
  let aE : ↥(H ⊔ E) := ⟨a, le_sup_left (a := H) (b := E) haH⟩
  let wE : ↥(H ⊔ E) := ⟨w, hwHE⟩
  let dE : ↥(H ⊔ E) := ⟨d, le_sup_left (a := H) (b := E) hdH⟩
  have hw0 : w ≠ 0 := fun h0 => ha0 (by rw [← hw2, h0]; ring)
  have hτw2 : (τ wE : M) ^ 2 = (τ aE : M) := by
    have h1 : wE ^ 2 = aE := Subtype.ext hw2
    have h2 := congrArg τ h1
    rw [map_pow] at h2
    exact congrArg Subtype.val h2
  have hprod2 : (w * (τ wE : M)) ^ 2 = u ^ 2 := by
    rw [mul_pow, hw2, hτw2, hnorm]
  have hprodH : w * (τ wE : M) ∈ H := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod2 with h | h
    · rw [h]; exact hKH huK
    · rw [h]; exact H.neg_mem (hKH huK)
  let r : M := (τ wE : M) / w
  have hrH : r ∈ H := by
    have hreq : r = (w * (τ wE : M)) / a := by
      simp only [r]; rw [← hw2]; field_simp [hw0]
    rw [hreq]
    exact H.div_mem hprodH haH
  -- Choose `v ∈ H` such that `s = v * w + τ (v * w) ≠ 0`
  have hex_v : ∃ (v : M) (hv : v ∈ H),
      v + (τ ⟨v, le_sup_left (a := H) (b := E) hv⟩ : M) * r ≠ 0 := by
    by_cases h1r : 1 + r = 0
    · refine ⟨d, hdH, ?_⟩
      have hr_neg : r = -1 := by linear_combination h1r
      rw [hd_neg, hr_neg]
      have h2d : d + -d * -1 = 2 * d := by ring
      rw [h2d]
      exact mul_ne_zero two_ne_zero hd0
    · refine ⟨1, H.one_mem, ?_⟩
      have hτ1 : (τ ⟨1, le_sup_left (a := H) (b := E) H.one_mem⟩ : M) = 1 :=
        congrArg Subtype.val (map_one τ)
      rw [hτ1, one_mul]
      exact h1r
  obtain ⟨v, hvH, hvr_ne⟩ := hex_v
  let vE : ↥(H ⊔ E) := ⟨v, le_sup_left (a := H) (b := E) hvH⟩
  let sE : ↥(H ⊔ E) := vE * wE + τ (vE * wE)
  have hsE_fix : τ sE = sE := by
    simp only [sE, map_add, hτ_inv, add_comm]
  have hs_memE : (sE : M) ∈ E := hfix_E sE hsE_fix
  have hs_eq : (sE : M) = (v + (τ vE : M) * r) * w := by
    have hτvw : (τ (vE * wE) : M) = (τ vE : M) * (τ wE : M) := congrArg Subtype.val (map_mul τ vE wE)
    change v * w + (τ (vE * wE) : M) = (v + (τ vE : M) * ((τ wE : M) / w)) * w
    rw [hτvw]
    field_simp [hw0]
  have hs_ne : (sE : M) ≠ 0 := by
    rw [hs_eq]
    exact mul_ne_zero hvr_ne hw0
  have hqH : v + (τ vE : M) * r ∈ H :=
    H.add_mem hvH (H.mul_mem (hτ_H vE hvH) hrH)
  let β : M := (sE : M) ^ 2
  have hβ_eq : β = (v + (τ vE : M) * r) ^ 2 * a := by
    simp only [β, hs_eq, mul_pow, hw2]
  have hβH : β ∈ H := by
    rw [hβ_eq]
    exact H.mul_mem (H.pow_mem hqH 2) haH
  have hβE : β ∈ E := E.pow_mem hs_memE 2
  have hβK : β ∈ K₁ := hcap β hβH hβE
  have hβ0 : β ≠ 0 := pow_ne_zero 2 hs_ne
  refine ⟨β, hβK, hβ0, ⟨(sE : M), hs_memE, rfl⟩, sqEq_symm ⟨v + (τ vE : M) * r, hqH, hvr_ne, hβ_eq⟩⟩

end QuadricInvolutionDescent

section GaloisBaseChange

variable {E M : Type*} [Field E] [CharZero E] [Field M] [Algebra E M]

omit [CharZero E] in
/-- Every element of a normal `E`-subextension `N` maps into `N` under any `E`-automorphism
of any larger extension `NE / E`. -/
theorem normal_subfield_stable {N NE : IntermediateField E M} (hN_le : N ≤ NE)
    [FiniteDimensional E N] [Normal E N] (σ : NE ≃ₐ[E] NE) {x : M} (hxN : x ∈ N) :
    (σ ⟨x, hN_le hxN⟩ : M) ∈ N := by
  let xN : N := ⟨x, hxN⟩
  have hsplits : ((minpoly E xN).map (algebraMap E N)).Splits :=
    Normal.splits (inferInstance : Normal E N) xN
  have hmp_eq : minpoly E xN = minpoly E (⟨x, hN_le hxN⟩ : NE) := by
    have h1 : minpoly E (N.val xN) = minpoly E xN := minpoly.algHom_eq N.val N.val.injective xN
    have h2 : minpoly E (NE.val ⟨x, hN_le hxN⟩) = minpoly E (⟨x, hN_le hxN⟩ : NE) :=
      minpoly.algHom_eq NE.val NE.val.injective ⟨x, hN_le hxN⟩
    exact h1.symm.trans h2
  have hrootM : Polynomial.aeval (σ ⟨x, hN_le hxN⟩ : M) (minpoly E xN) = 0 := by
    rw [hmp_eq]
    change Polynomial.aeval (NE.val (σ ⟨x, hN_le hxN⟩)) (minpoly E (⟨x, hN_le hxN⟩ : NE)) = 0
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
  obtain ⟨roots, hfac⟩ := Polynomial.splits_iff_exists_multiset.mp hsplits
  have hmon : ((minpoly E xN).map (algebraMap E N)).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral xN)).map (algebraMap E N)
  rw [hmon.leadingCoeff, map_one, one_mul] at hfac
  have hfacM : (minpoly E xN).map (algebraMap E M) =
      (roots.map fun r => Polynomial.X - Polynomial.C (N.val.toRingHom r)).prod := by
    have hmap := congrArg (Polynomial.map N.val.toRingHom) hfac
    rw [Polynomial.map_map] at hmap
    have hcomp : N.val.toRingHom.comp (algebraMap E N) = algebraMap E M := by
      ext r; exact N.val.commutes r
    rw [hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at hmap
    simpa only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hmap
  have heval : ((minpoly E xN).map (algebraMap E M)).eval (σ ⟨x, hN_le hxN⟩ : M) = 0 := by
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hrootM
  rw [hfacM, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at heval
  obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.mp heval
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
  rw [hq0]
  exact r.2

omit [CharZero E] in
/-- If `E' / E` is regular (`IsIntegrallyClosedIn E E'`) and `N / E` is finite algebraic,
then `N ⊓ E' = ⊥`. -/
theorem regular_disjoint_of_finite {N E' : IntermediateField E M}
    [FiniteDimensional E N]
    (hreg : ∀ x ∈ E', IsAlgebraic E x → x ∈ (⊥ : IntermediateField E M)) :
    N ⊓ E' = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxN, hxE'⟩
  have halgN : IsAlgebraic E (⟨x, hxN⟩ : N) := Algebra.IsAlgebraic.isAlgebraic (⟨x, hxN⟩ : N)
  have halgM : IsAlgebraic E x := halgN.algHom N.val
  exact hreg x hxE' halgM

private theorem splits_multiset_prod_X_sub_C {K : Type*} [Field K] (S : Multiset K) :
    (S.map fun r => Polynomial.X - Polynomial.C r).prod.Splits := by
  induction S using Multiset.induction_on with
  | empty => simp [Polynomial.Splits.one]
  | cons r S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.Splits.X_sub_C r).mul ih

private theorem algebra_adjoin_eq_top_of_intermediateField {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (s : Set L)
    (hF : IntermediateField.adjoin K s = ⊤) : Algebra.adjoin K s = ⊤ := by
  let A := Algebra.adjoin K s
  have hinv : ∀ x : L, x ∈ A → x⁻¹ ∈ A := by
    intro x hxA
    by_cases hx0 : x = 0
    · subst hx0; simp
    · let Lx : A →ₗ[K] A :=
        { toFun := fun a => ⟨x * a.1, A.mul_mem hxA a.2⟩
          map_add' := fun a b => Subtype.ext (mul_add _ _ _)
          map_smul' := fun c a => Subtype.ext (Algebra.mul_smul_comm c _ _) }
      have hLx_inj : Function.Injective Lx := fun a b hab =>
        Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val hab))
      obtain ⟨y, hy⟩ := Lx.surjective_of_injective hLx_inj ⟨1, A.one_mem⟩
      exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)) ▸ y.2
  let AF : IntermediateField K L := { A with inv_mem' := fun {x} hx => hinv x hx }
  have htopF : IntermediateField.adjoin K s ≤ AF := by
    rw [IntermediateField.adjoin_le_iff]
    exact fun y hy => Algebra.subset_adjoin hy
  rw [hF, top_le_iff] at htopF
  rw [eq_top_iff]
  intro x _
  change x ∈ AF
  rw [htopF]; trivial

private theorem span_eq_top_of_fin_alg_closure {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (F : IntermediateField K L) (s : Set L)
    (h1 : (1 : L) ∈ Submodule.span F s)
    (hmul : ∀ a ∈ Submodule.span F s, ∀ b ∈ Submodule.span F s, a * b ∈ Submodule.span F s)
    (hgen : ∀ (I : IntermediateField K L), F ≤ I → s ⊆ (I : Set L) → I = ⊤) :
    Submodule.span F s = ⊤ := by
  let W := Submodule.span F s
  have hK_mem : ∀ r : K, algebraMap K L r ∈ W := fun r => by
    have hr : algebraMap K L r = (algebraMap K F r) • (1 : L) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [hr]
    exact W.smul_mem _ h1
  have hinv : ∀ x ∈ W, x⁻¹ ∈ W := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
      let mp : Polynomial K := minpoly K x
      have hmp_irred : Irreducible mp := minpoly.irreducible hint
      have hc0_ne : mp.coeff 0 ≠ 0 := by
        intro hc0
        obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr hc0
        rcases hmp_irred.isUnit_or_isUnit hg with hu | hu
        · exact Polynomial.not_isUnit_X hu
        · obtain ⟨c, hcU, hcg⟩ := Polynomial.isUnit_iff.mp hu
          have haev := minpoly.aeval K x
          change Polynomial.aeval x mp = 0 at haev
          rw [hg, ← hcg, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at haev
          have hcnz : algebraMap K L c ≠ 0 :=
            fun h0 => (isUnit_iff_ne_zero.mp hcU)
              ((algebraMap K L).injective (h0.trans (map_zero _).symm))
          exact hx0 ((mul_eq_zero.mp haev).resolve_right hcnz)
      have hdivX : Polynomial.C (mp.coeff 0) + Polynomial.X * mp.divX = mp := by
        ext i
        cases i with
        | zero => simp
        | succ i => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]
      have haev0 : algebraMap K L (mp.coeff 0) + x * Polynomial.aeval x mp.divX = 0 := by
        have h1' := congrArg (Polynomial.aeval x) hdivX
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1'
        exact h1'.trans (minpoly.aeval K x)
      have hinv_formula : x⁻¹ = algebraMap K L (-(mp.coeff 0)⁻¹) * Polynomial.aeval x mp.divX := by
        have hcne : algebraMap K L (mp.coeff 0) ≠ 0 :=
          fun h0 => hc0_ne ((algebraMap K L).injective (h0.trans (map_zero _).symm))
        symm
        apply eq_inv_of_mul_eq_one_right
        rw [mul_left_comm, map_neg, map_inv₀, neg_mul]
        have h2 : x * Polynomial.aeval x mp.divX = -algebraMap K L (mp.coeff 0) :=
          eq_neg_of_add_eq_zero_right haev0
        rw [h2, mul_neg, neg_neg, inv_mul_cancel₀ hcne]
      have haev_in : Polynomial.aeval x mp.divX ∈ W := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        refine W.sum_mem fun k hk => ?_
        clear hk
        have hpow : x ^ k ∈ W := by
          induction k with
          | zero => simpa only [pow_zero] using h1
          | succ k ihk => rw [pow_succ]; exact hmul _ ihk _ hx
        exact hmul _ (hK_mem _) _ hpow
      rw [hinv_formula]
      exact hmul _ (hK_mem _) _ haev_in
  let WF : IntermediateField K L :=
    { carrier := W
      mul_mem' := fun hx hy => hmul _ hx _ hy
      one_mem' := h1
      add_mem' := fun hx hy => W.add_mem hx hy
      zero_mem' := W.zero_mem
      algebraMap_mem' := hK_mem
      inv_mem' := fun {x} hx => hinv x hx }
  have hF_le : F ≤ WF := fun c hc => by
    change c ∈ W
    have hc1 : c = (⟨c, hc⟩ : F) • (1 : L) := by change c = c * 1; ring
    rw [hc1]
    exact W.smul_mem _ h1
  have hs_sub : s ⊆ (WF : Set L) := fun x hx => Submodule.subset_span hx
  have htop : WF = ⊤ := hgen WF hF_le hs_sub
  rw [eq_top_iff]
  intro x _
  change x ∈ WF
  rw [htop]; trivial

private theorem algEquiv_eq_of_eq_on_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    (α : L) (hgen : IntermediateField.adjoin K ({α} : Set L) = ⊤)
    (σ τ : L ≃ₐ[K] L) (hα : σ α = τ α) : σ = τ := by
  apply AlgEquiv.ext
  intro z
  have hz : z ∈ IntermediateField.adjoin K ({α} : Set L) := by rw [hgen]; trivial
  let eqF : IntermediateField K L :=
    { carrier := {x : L | σ x = τ x}
      mul_mem' := fun {x y} hx hy => by change σ (x * y) = τ (x * y); rw [map_mul, map_mul, hx, hy]
      one_mem' := by change σ 1 = τ 1; rw [map_one, map_one]
      add_mem' := fun {x y} hx hy => by change σ (x + y) = τ (x + y); rw [map_add, map_add, hx, hy]
      zero_mem' := by change σ 0 = τ 0; rw [map_zero, map_zero]
      algebraMap_mem' := fun r => by change σ (algebraMap K L r) = τ (algebraMap K L r); rw [σ.commutes, τ.commutes]
      inv_mem' := fun {x} hx => by change σ x⁻¹ = τ x⁻¹; rw [map_inv₀, map_inv₀, hx] }
  have hle : IntermediateField.adjoin K ({α} : Set L) ≤ eqF := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hα
  exact hle hz

omit [CharZero E] in
private theorem galois_base_change_fixed_abstract {N E' : IntermediateField E M}
    [FiniteDimensional E N] [IsGalois E N]
    {L : Type*} [Field L] [Algebra E' L] [FiniteDimensional E' L] [IsGalois E' L]
    (val : L →+* M) (hval_inj : Function.Injective val)
    (hval_mem : ∀ z : L, val z ∈ N ⊔ E')
    (hval_surj : ∀ x ∈ N ⊔ E', ∃ z : L, val z = x)
    (hval_E' : ∀ r : E', val (algebraMap E' L r) = (r : M))
    (hrank_eq : Module.finrank E' L = Module.finrank E N)
    (res : (L ≃ₐ[E'] L) ≃* (N ≃ₐ[E] N))
    (hres : ∀ σ (x : N) (z : L), val z = (x : M) → val (σ z) = (res σ x : M))
    (H : IntermediateField E M) (hHN : H ≤ N)
    (z : L)
    (hz_fix : ∀ σ : L ≃ₐ[E'] L,
      (∀ y : N, (y : M) ∈ H → res σ y = y) → σ z = z) :
    val z ∈ H ⊔ E' := by
  let HN : IntermediateField E N :=
    { carrier := {y : N | (y : M) ∈ H}
      mul_mem' := fun hx hy => H.mul_mem hx hy
      one_mem' := H.one_mem
      add_mem' := fun hx hy => H.add_mem hx hy
      zero_mem' := H.zero_mem
      algebraMap_mem' := fun r => H.algebraMap_mem r
      inv_mem' := fun {y} hy => H.inv_mem hy }
  let HE_L : IntermediateField E' L :=
    { carrier := {w : L | val w ∈ H ⊔ E'}
      mul_mem' := fun {a b} ha hb => by change val (a * b) ∈ H ⊔ E'; rw [map_mul]; exact (H ⊔ E').mul_mem ha hb
      one_mem' := by change val 1 ∈ H ⊔ E'; rw [map_one]; exact (H ⊔ E').one_mem
      add_mem' := fun {a b} ha hb => by change val (a + b) ∈ H ⊔ E'; rw [map_add]; exact (H ⊔ E').add_mem ha hb
      zero_mem' := by change val 0 ∈ H ⊔ E'; rw [map_zero]; exact (H ⊔ E').zero_mem
      algebraMap_mem' := fun r => by change val (algebraMap E' L r) ∈ H ⊔ E'; rw [hval_E' r]; exact le_sup_right (a := H) (b := E') r.2
      inv_mem' := fun {w} hw => by change val w⁻¹ ∈ H ⊔ E'; rw [map_inv₀]; exact (H ⊔ E').inv_mem hw }
  let G_H : Subgroup (N ≃ₐ[E] N) := HN.fixingSubgroup
  let G'_H : Subgroup (L ≃ₐ[E'] L) := G_H.comap res.toMonoidHom
  have hHE_le_fix : HE_L ≤ IntermediateField.fixedField G'_H := by
    intro w hw
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσG'
    let fixS : IntermediateField E M :=
      { carrier := {x : M | ∃ u : L, val u = x ∧ σ u = u}
        mul_mem' := fun ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩ => ⟨u * v, by rw [map_mul, hu, hv], by rw [map_mul, hu', hv']⟩
        one_mem' := ⟨1, map_one val, map_one σ⟩
        add_mem' := fun ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩ => ⟨u + v, by rw [map_add, hu, hv], by rw [map_add, hu', hv']⟩
        zero_mem' := ⟨0, map_zero val, map_zero σ⟩
        algebraMap_mem' := fun r =>
          ⟨algebraMap E' L ⟨algebraMap E M r, E'.algebraMap_mem r⟩, hval_E' _, σ.commutes _⟩
        inv_mem' := fun {_} ⟨u, hu, hu'⟩ => ⟨u⁻¹, by rw [map_inv₀, hu], by rw [map_inv₀, hu']⟩ }
    have hH_fix : H ≤ fixS := fun x hxH => by
      obtain ⟨u, hu⟩ := hval_surj x (le_sup_left (a := N) (b := E') (hHN hxH))
      refine ⟨u, hu, hval_inj ?_⟩
      rw [hres σ ⟨x, hHN hxH⟩ u hu, hu]
      exact congrArg Subtype.val (hσG' ⟨⟨x, hHN hxH⟩, hxH⟩)
    have hE'_fix : E' ≤ fixS := fun x hxE' =>
      ⟨algebraMap E' L ⟨x, hxE'⟩, hval_E' ⟨x, hxE'⟩, σ.commutes ⟨x, hxE'⟩⟩
    obtain ⟨u, hu, hu'⟩ := (sup_le hH_fix hE'_fix : H ⊔ E' ≤ fixS) hw
    have hwu : u = w := hval_inj hu
    exact hwu ▸ hu'
  have hfin_fix : Module.finrank E' (IntermediateField.fixedField G'_H) = Module.finrank E HN := by
    have hcardG : Nat.card G'_H = Nat.card G_H := by
      refine Nat.card_congr
        { toFun := fun ⟨σ, hσ⟩ => ⟨res σ, hσ⟩
          invFun := fun ⟨τ, hτ⟩ => ⟨res.symm τ, by change res (res.symm τ) ∈ G_H; rwa [res.apply_symm_apply]⟩
          left_inv := fun ⟨σ, _⟩ => Subtype.ext (res.symm_apply_apply σ)
          right_inv := fun ⟨τ, _⟩ => Subtype.ext (res.apply_symm_apply τ) }
    have h1 : Module.finrank E' (IntermediateField.fixedField G'_H) * Nat.card G'_H = Module.finrank E' L := by
      rw [← IntermediateField.finrank_fixedField_eq_card G'_H, Module.finrank_mul_finrank]
    have h2 : Module.finrank E HN * Nat.card G_H = Module.finrank E N := by
      have hfix : IntermediateField.fixedField G_H = HN := IsGalois.fixedField_fixingSubgroup HN
      rw [← hfix, ← IntermediateField.finrank_fixedField_eq_card G_H, Module.finrank_mul_finrank]
    rw [hcardG, hrank_eq, ← h2] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have hfin_top_le : Module.finrank HE_L L ≤ Module.finrank HN N := by
    let B := Module.finBasis HN N
    let liftN : N → L := fun y => (hval_surj (y : M) (le_sup_left (a := N) (b := E') y.2)).choose
    have hliftN_val : ∀ y : N, val (liftN y) = (y : M) := fun y =>
      (hval_surj (y : M) (le_sup_left (a := N) (b := E') y.2)).choose_spec
    let v : Fin (Module.finrank HN N) → L := fun i => liftN (B i)
    have hN_span : ∀ y : N, liftN y ∈ Submodule.span HE_L (Set.range v) := by
      intro y
      have hcomb := B.sum_repr y
      have hval_eq : liftN y =
          ∑ i : Fin (Module.finrank HN N),
            (⟨liftN (B.repr y i).1, by
              change val (liftN (B.repr y i).1) ∈ H ⊔ E'
              rw [hliftN_val]
              exact le_sup_left (a := H) (b := E') (B.repr y i).2⟩ : HE_L) • v i := by
        apply hval_inj
        rw [hliftN_val, map_sum]
        have h1 := congrArg Subtype.val hcomb
        simp only [← h1, AddSubmonoidClass.coe_finsetSum]
        apply Finset.sum_congr rfl
        intro i _
        change (B.repr y i : M) * (B i : M) = val (liftN (B.repr y i).1 * liftN (B i))
        rw [map_mul, hliftN_val, hliftN_val]
      rw [hval_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have h1_in : (1 : L) ∈ Submodule.span HE_L (Set.range v) := by
      have h1eq : liftN 1 = 1 := hval_inj ((hliftN_val 1).trans (map_one val).symm)
      exact h1eq ▸ hN_span 1
    have hspan_mul : ∀ a ∈ Submodule.span HE_L (Set.range v),
        ∀ b ∈ Submodule.span HE_L (Set.range v), a * b ∈ Submodule.span HE_L (Set.range v) := by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨i, rfl⟩ b hb
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨j, rfl⟩
          have hm : v i * v j = liftN (B i * B j) :=
            hval_inj (by rw [map_mul, hliftN_val, hliftN_val, hliftN_val]; rfl)
          rw [hm]; exact hN_span (B i * B j)
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro b₁ b₂ _ _ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
        · intro c b₁ _ h₁; rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c h₁
      · intro b _; rw [zero_mul]; exact Submodule.zero_mem _
      · intro a₁ a₂ _ _ h₁ h₂ b hb; rw [add_mul]; exact Submodule.add_mem _ (h₁ b hb) (h₂ b hb)
      · intro c a₁ _ h₁ b hb; rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c (h₁ b hb)
    have hspan : Submodule.span HE_L (Set.range v) = ⊤ := by
      refine span_eq_top_of_fin_alg_closure HE_L (Set.range v) h1_in hspan_mul ?_
      intro I hFI hvI
      rw [eq_top_iff]
      intro w _
      let SI : IntermediateField E M :=
        { carrier := {x : M | ∃ u : L, val u = x ∧ u ∈ I}
          mul_mem' := fun ⟨u, hu, huI⟩ ⟨v, hv, hvI'⟩ => ⟨u * v, by rw [map_mul, hu, hv], I.mul_mem huI hvI'⟩
          one_mem' := ⟨1, map_one val, I.one_mem⟩
          add_mem' := fun ⟨u, hu, huI⟩ ⟨v, hv, hvI'⟩ => ⟨u + v, by rw [map_add, hu, hv], I.add_mem huI hvI'⟩
          zero_mem' := ⟨0, map_zero val, I.zero_mem⟩
          algebraMap_mem' := fun r =>
            ⟨algebraMap E' L ⟨algebraMap E M r, E'.algebraMap_mem r⟩, hval_E' _, I.algebraMap_mem _⟩
          inv_mem' := fun {_} ⟨u, hu, huI⟩ => ⟨u⁻¹, by rw [map_inv₀, hu], I.inv_mem huI⟩ }
      have hN_SI : N ≤ SI := fun x hxN => by
        refine ⟨liftN ⟨x, hxN⟩, hliftN_val ⟨x, hxN⟩, ?_⟩
        have hcomb := B.sum_repr ⟨x, hxN⟩
        have hval_eq : liftN ⟨x, hxN⟩ =
            ∑ i : Fin (Module.finrank HN N), liftN (B.repr ⟨x, hxN⟩ i).1 * v i := by
          apply hval_inj
          rw [hliftN_val, map_sum]
          have h1 : (⟨x, hxN⟩ : N).1 = (∑ i, (B.repr ⟨x, hxN⟩) i • B i : N).1 :=
            congrArg Subtype.val hcomb.symm
          change (⟨x, hxN⟩ : N).1 = _
          rw [h1, AddSubmonoidClass.coe_finsetSum]
          apply Finset.sum_congr rfl
          intro i _
          change (B.repr ⟨x, hxN⟩ i : M) * (B i : M) = val (liftN (B.repr ⟨x, hxN⟩ i).1 * liftN (B i))
          rw [map_mul, hliftN_val, hliftN_val]
        rw [hval_eq]
        refine I.sum_mem fun i _ => I.mul_mem (hFI ?_) (hvI (Set.mem_range_self i))
        change val (liftN (B.repr ⟨x, hxN⟩ i).1) ∈ H ⊔ E'
        rw [hliftN_val]
        exact le_sup_left (a := H) (b := E') (B.repr ⟨x, hxN⟩ i).2
      have hE'_SI : E' ≤ SI := fun x hxE' =>
        ⟨algebraMap E' L ⟨x, hxE'⟩, hval_E' ⟨x, hxE'⟩, I.algebraMap_mem ⟨x, hxE'⟩⟩
      obtain ⟨u, hu, huI⟩ := (sup_le hN_SI hE'_SI : N ⊔ E' ≤ SI) (hval_mem w)
      exact (hval_inj hu) ▸ huI
    have hsurj : Function.Surjective (Fintype.linearCombination HE_L v) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
      exact hspan
    calc Module.finrank HE_L L
        ≤ Module.finrank HE_L (Fin (Module.finrank HN N) → HE_L) :=
          LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = Module.finrank HN N := Module.finrank_fin_fun HE_L
  have hfin_ge : Module.finrank E' (IntermediateField.fixedField G'_H) ≤ Module.finrank E' HE_L := by
    have hmul1 := Module.finrank_mul_finrank E' HE_L L
    have hmul2 := Module.finrank_mul_finrank E HN N
    rw [hfin_fix]
    have hpos : 0 < Module.finrank HE_L L := Module.finrank_pos
    have h1 : Module.finrank E HN * Module.finrank HN N = Module.finrank E' HE_L * Module.finrank HE_L L := by
      rw [hmul2, hmul1, hrank_eq]
    nlinarith
  have hHE_eq : HE_L = IntermediateField.fixedField G'_H :=
    IntermediateField.eq_of_le_of_finrank_le hHE_le_fix hfin_ge
  have hz_in_fix : z ∈ IntermediateField.fixedField G'_H := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσG'
    exact hz_fix σ (fun y hyH => hσG' ⟨y, hyH⟩)
  rw [← hHE_eq] at hz_in_fix
  exact hz_in_fix

private theorem mulEquiv_of_injective_galois {K₁ L₁ K₂ L₂ : Type*}
    [Field K₁] [Field L₁] [Algebra K₁ L₁] [FiniteDimensional K₁ L₁] [IsGalois K₁ L₁]
    [Field K₂] [Field L₂] [Algebra K₂ L₂] [FiniteDimensional K₂ L₂] [IsGalois K₂ L₂]
    (hrank : Module.finrank K₁ L₁ = Module.finrank K₂ L₂)
    (f : (L₁ ≃ₐ[K₁] L₁) →* (L₂ ≃ₐ[K₂] L₂)) (hinj : Function.Injective f) :
    ∃ e : (L₁ ≃ₐ[K₁] L₁) ≃* (L₂ ≃ₐ[K₂] L₂), ∀ σ, e σ = f σ := by
  classical
  have hcard : Fintype.card (L₁ ≃ₐ[K₁] L₁) = Fintype.card (L₂ ≃ₐ[K₂] L₂) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank K₁ L₁, IsGalois.card_aut_eq_finrank K₂ L₂, hrank]
  exact ⟨MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩),
    fun _ => rfl⟩

omit [CharZero E] in
private theorem galois_base_change_minpoly (N E' : IntermediateField E M)
    [FiniteDimensional E N] [IsGalois E N] (hdisj : N ⊓ E' = ⊥)
    (α : N) (hα_gen : IntermediateField.adjoin E ({α} : Set N) = ⊤) :
    let NE : IntermediateField E M := N ⊔ E'
    let _ : Algebra E' NE := RingHom.toAlgebra (IntermediateField.inclusion (le_sup_right : E' ≤ NE)).toRingHom
    let _ : IsScalarTower E E' NE := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let αNE : NE := ⟨(α : M), (le_sup_left : N ≤ NE) α.2⟩
    IntermediateField.adjoin E' ({αNE} : Set NE) = ⊤ ∧
    IsIntegral E' αNE ∧
    minpoly E' αNE = (minpoly E α).map (algebraMap E E') := by
  intro NE
  have hN_NE : N ≤ NE := le_sup_left
  have hE'_NE : E' ≤ NE := le_sup_right
  let instAlg : Algebra E' NE := RingHom.toAlgebra (IntermediateField.inclusion hE'_NE).toRingHom
  let instTower : IsScalarTower E E' NE := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let αNE : NE := ⟨(α : M), hN_NE α.2⟩
  let p : Polynomial E := minpoly E α
  have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hp_splits_N : (p.map (algebraMap E N)).Splits := Normal.splits (inferInstance : Normal E N) α
  obtain ⟨roots, hfacN⟩ := Polynomial.splits_iff_exists_multiset.mp hp_splits_N
  have hpN_monic : (p.map (algebraMap E N)).Monic := hp_monic.map (algebraMap E N)
  rw [hpN_monic.leadingCoeff, map_one, one_mul] at hfacN
  have hfacM : p.map (algebraMap E M) =
      (roots.map fun r => Polynomial.X - Polynomial.C (N.val.toRingHom r)).prod := by
    have hmap := congrArg (Polynomial.map N.val.toRingHom) hfacN
    rw [Polynomial.map_map] at hmap
    have hcomp : N.val.toRingHom.comp (algebraMap E N) = algebraMap E M := by
      ext r; exact N.val.commutes r
    rw [hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at hmap
    simpa only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hmap
  have hNE_eq_adjoin : IntermediateField.adjoin E' ({αNE} : Set NE) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz_mem : (z : M) ∈ N ⊔ E' := z.2
    let S : IntermediateField E M :=
      { carrier := {x : M | ∃ hx : x ∈ NE, (⟨x, hx⟩ : NE) ∈ IntermediateField.adjoin E' ({αNE} : Set NE)}
        mul_mem' := fun ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨NE.mul_mem hx hy, IntermediateField.mul_mem _ hx' hy'⟩
        one_mem' := ⟨NE.one_mem, IntermediateField.one_mem _⟩
        add_mem' := fun ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨NE.add_mem hx hy, IntermediateField.add_mem _ hx' hy'⟩
        zero_mem' := ⟨NE.zero_mem, IntermediateField.zero_mem _⟩
        algebraMap_mem' := fun r =>
          ⟨hE'_NE (E'.algebraMap_mem r), IntermediateField.algebraMap_mem _ (algebraMap E E' r)⟩
        inv_mem' := fun {_} ⟨hx, hx'⟩ => ⟨NE.inv_mem hx, IntermediateField.inv_mem _ hx'⟩ }
    have hE'_le : E' ≤ S := fun x hx =>
      ⟨hE'_NE hx, IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : E')⟩
    have hα_in_S : (α : M) ∈ S :=
      ⟨hN_NE α.2, IntermediateField.subset_adjoin E' _ (Set.mem_singleton αNE)⟩
    have hN_le : N ≤ S := by
      intro x hxN
      have hx_adj : (⟨x, hxN⟩ : N) ∈ IntermediateField.adjoin E ({α} : Set N) := by
        rw [hα_gen]; trivial
      let SN : IntermediateField E N :=
        { carrier := {y : N | (y : M) ∈ S}
          mul_mem' := fun hx hy => S.mul_mem hx hy
          one_mem' := S.one_mem
          add_mem' := fun hx hy => S.add_mem hx hy
          zero_mem' := S.zero_mem
          algebraMap_mem' := fun r => hE'_le (E'.algebraMap_mem r)
          inv_mem' := fun {y} hy => S.inv_mem hy }
      have htop : IntermediateField.adjoin E ({α} : Set N) ≤ SN := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact hα_in_S
      exact htop hx_adj
    obtain ⟨_, hz'⟩ := (sup_le hN_le hE'_le : N ⊔ E' ≤ S) hz_mem
    exact hz'
  have hα_eval_p : Polynomial.eval₂ (algebraMap E NE) αNE p = 0 := by
    apply Subtype.ext
    have h1 : NE.val.toRingHom (Polynomial.eval₂ (algebraMap E NE) αNE p) =
        Polynomial.eval₂ (NE.val.toRingHom.comp (algebraMap E NE)) (NE.val.toRingHom αNE) p :=
      Polynomial.hom_eval₂ p (algebraMap E NE) NE.val.toRingHom αNE
    have hcomp : NE.val.toRingHom.comp (algebraMap E NE) = algebraMap E M :=
      RingHom.ext fun r => NE.val.commutes r
    rw [hcomp] at h1
    change NE.val.toRingHom (Polynomial.eval₂ (algebraMap E NE) αNE p) = 0
    rw [h1]
    change Polynomial.aeval (N.val α) p = 0
    rw [Polynomial.aeval_algHom_apply N.val α p, minpoly.aeval, map_zero]
  have hα_int_E' : IsIntegral E' αNE := by
    refine ⟨p.map (algebraMap E E'), hp_monic.map (algebraMap E E'), ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap E' NE).comp (algebraMap E E') = algebraMap E NE :=
      (IsScalarTower.algebraMap_eq E E' NE).symm
    rw [hcomp]
    exact hα_eval_p
  let q : Polynomial E' := minpoly E' αNE
  have hq_monic : q.Monic := minpoly.monic hα_int_E'
  have hq_dvd_p : q ∣ p.map (algebraMap E E') := by
    apply minpoly.dvd E' αNE
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap E' NE).comp (algebraMap E E') = algebraMap E NE :=
      (IsScalarTower.algebraMap_eq E E' NE).symm
    rw [hcomp]
    exact hα_eval_p
  have hq_eq_p : q = p.map (algebraMap E E') := by
    have hqM_dvd : q.map E'.val.toRingHom ∣ p.map (algebraMap E M) := by
      have h1 := Polynomial.map_dvd E'.val.toRingHom hq_dvd_p
      rw [Polynomial.map_map] at h1
      have hcomp : E'.val.toRingHom.comp (algebraMap E E') = algebraMap E M :=
        RingHom.ext fun r => E'.val.commutes r
      rwa [hcomp] at h1
    have hqM_splits : (q.map E'.val.toRingHom).Splits := by
      have hpM_splits : (p.map (algebraMap E M)).Splits := by
        rw [hfacM]
        have hrew : (roots.map fun r => Polynomial.X - Polynomial.C (N.val.toRingHom r)) =
            (roots.map N.val.toRingHom).map fun r => Polynomial.X - Polynomial.C r := by
          rw [Multiset.map_map]; rfl
        rw [hrew]
        exact splits_multiset_prod_X_sub_C _
      exact hpM_splits.of_dvd (hp_monic.map (algebraMap E M)).ne_zero hqM_dvd
    obtain ⟨qroots, hqfac⟩ := Polynomial.splits_iff_exists_multiset.mp hqM_splits
    have hqM_monic : (q.map E'.val.toRingHom).Monic := hq_monic.map E'.val.toRingHom
    rw [hqM_monic.leadingCoeff, map_one, one_mul] at hqfac
    have hqroots_in_N : ∀ r ∈ qroots, r ∈ N := by
      intro r hr
      have hroot_q : (q.map E'.val.toRingHom).eval r = 0 := by
        rw [hqfac, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
        refine Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C r,
          Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩
      obtain ⟨g, hg⟩ := hqM_dvd
      have hroot_p : (p.map (algebraMap E M)).eval r = 0 := by
        rw [hg, Polynomial.eval_mul, hroot_q, zero_mul]
      rw [hfacM, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hroot_p
      obtain ⟨f, hf, hf0⟩ := Multiset.mem_map.mp hroot_p
      obtain ⟨rN, _, rfl⟩ := Multiset.mem_map.mp hf
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf0
      rw [hf0]
      exact rN.2
    have hqM_coeff_N : ∀ i, (q.map E'.val.toRingHom).coeff i ∈ N := by
      have hprod_N : ∀ (S : Multiset M), (∀ r ∈ S, r ∈ N) →
          ∀ i, (S.map fun r => Polynomial.X - Polynomial.C r).prod.coeff i ∈ N := by
        intro S
        induction S using Multiset.induction_on with
        | empty =>
          intro _ i
          simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
          split_ifs
          · exact N.one_mem
          · exact N.zero_mem
        | cons r S ih =>
          intro hS i
          rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul]
          refine N.sum_mem fun jk _ => N.mul_mem ?_ (ih (fun s hs => hS s (Multiset.mem_cons_of_mem hs)) jk.2)
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          refine N.sub_mem ?_ ?_
          · split_ifs; exact N.one_mem; exact N.zero_mem
          · split_ifs; exact hS r (Multiset.mem_cons_self r S); exact N.zero_mem
      rw [hqfac]
      exact hprod_N qroots hqroots_in_N
    have hq_coeff_E : ∀ i, ∃ c : E, algebraMap E E' c = q.coeff i := by
      intro i
      have hN_mem : (q.coeff i : M) ∈ N := by
        simpa [Polynomial.coeff_map] using hqM_coeff_N i
      have hinf : (q.coeff i : M) ∈ N ⊓ E' := ⟨hN_mem, (q.coeff i).2⟩
      rw [hdisj, IntermediateField.mem_bot] at hinf
      obtain ⟨c, hc⟩ := hinf
      exact ⟨c, Subtype.ext hc⟩
    let q₀ : Polynomial E :=
      ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.monomial i (hq_coeff_E i).choose
    have hq₀_map : q₀.map (algebraMap E E') = q := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro i
      rw [Polynomial.coeff_map]
      simp only [q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq,
        Finset.mem_range]
      split_ifs with hi
      · exact (hq_coeff_E i).choose_spec
      · rw [map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega)).symm
    have hq₀_root : Polynomial.aeval α q₀ = 0 := by
      apply N.val.injective
      change N.val (Polynomial.aeval α q₀) = N.val 0
      rw [map_zero, ← Polynomial.aeval_algHom_apply N.val α q₀]
      have h1 : Polynomial.aeval (N.val α) q₀ = Polynomial.eval₂ (algebraMap E' M) (NE.val αNE) (q₀.map (algebraMap E E')) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap E' M).comp (algebraMap E E') = algebraMap E M :=
          RingHom.ext fun r => E'.val.commutes r
        rw [hcomp]
        rfl
      rw [h1, hq₀_map]
      have h2 : Polynomial.eval₂ (algebraMap E' M) (NE.val αNE) q =
          NE.val.toRingHom (Polynomial.eval₂ (algebraMap E' NE) αNE q) := by
        rw [Polynomial.hom_eval₂ q (algebraMap E' NE) NE.val.toRingHom αNE]
        congr 1
      rw [h2]
      have h3 : Polynomial.eval₂ (algebraMap E' NE) αNE q = 0 := minpoly.aeval E' αNE
      rw [h3, map_zero]
    have hp_dvd_q₀ : p ∣ q₀ := minpoly.dvd E α hq₀_root
    have hdeg_le : p.natDegree ≤ q.natDegree := by
      have hq₀_ne : q₀ ≠ 0 := fun h0 => hq_monic.ne_zero (by rw [← hq₀_map, h0, Polynomial.map_zero])
      have h1 := Polynomial.natDegree_le_of_dvd hp_dvd_q₀ hq₀_ne
      rwa [← hq₀_map, Polynomial.natDegree_map_eq_of_injective (algebraMap E E').injective]
    have hdeg_ge : q.natDegree ≤ p.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hq_dvd_p (hp_monic.map (algebraMap E E')).ne_zero
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap E E').injective] at h1
    have hdeg_eq : q.natDegree = (p.map (algebraMap E E')).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E E').injective]
      omega
    obtain ⟨u, hu⟩ := hq_dvd_p
    have hu_monic : u.Monic := by
      have hpm : (p.map (algebraMap E E')).Monic := hp_monic.map (algebraMap E E')
      have hlc := congrArg Polynomial.leadingCoeff hu
      rw [hpm.leadingCoeff, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hu_deg : u.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_mul hq_monic.ne_zero hu_monic.ne_zero, ← hdeg_eq] at h1
      omega
    have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_monic hu_deg
    rw [hu, hu1, mul_one]
  exact ⟨hNE_eq_adjoin, hα_int_E', hq_eq_p⟩

set_option maxHeartbeats 2000000 in
/-- Natural irrationalities (Galois base change, §§12.2, 13.4):
if `N / E` is finite Galois inside `M` and `E'` is an intermediate field over `E` with
`N ⊓ E' = ⊥`, then `N ⊔ E'` is finite Galois over `E'`, restriction gives a group
isomorphism `Gal((N ⊔ E') / E') ≃* Gal(N / E)`, and for every intermediate field `H ≤ N`
over `E`, the fixed field in `N ⊔ E'` of the corresponding subgroup is `H ⊔ E'`. -/
theorem galois_base_change (N E' : IntermediateField E M)
    [FiniteDimensional E N] [IsGalois E N] (hdisj : N ⊓ E' = ⊥) :
    let NE : IntermediateField E M := N ⊔ E'
    let _ : Algebra E' NE := RingHom.toAlgebra (IntermediateField.inclusion (le_sup_right : E' ≤ NE)).toRingHom
    let _ : IsScalarTower E E' NE := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    FiniteDimensional E' NE ∧ IsGalois E' NE ∧
    ∃ res : (NE ≃ₐ[E'] NE) ≃* (N ≃ₐ[E] N),
      (∀ σ (x : N), (res σ x : M) = (σ ⟨(x : M), (le_sup_left : N ≤ NE) x.2⟩ : M)) ∧
      (∀ (H : IntermediateField E M) (_hHN : H ≤ N),
        ∀ z : NE, (∀ σ : NE ≃ₐ[E'] NE, (∀ y : N, (y : M) ∈ H → res σ y = y) → σ z = z) →
          (z : M) ∈ H ⊔ E') := by
  intro NE
  have hN_NE : N ≤ NE := le_sup_left
  have hE'_NE : E' ≤ NE := le_sup_right
  let instAlg : Algebra E' NE := RingHom.toAlgebra (IntermediateField.inclusion hE'_NE).toRingHom
  let instTower : IsScalarTower E E' NE := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : CharZero N := charZero_of_injective_algebraMap (algebraMap E N).injective
  let _ : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  let _ : CharZero NE := charZero_of_injective_algebraMap (algebraMap E NE).injective
  obtain ⟨α, hα_gen⟩ := Field.exists_primitive_element E N
  let αNE : NE := ⟨(α : M), hN_NE α.2⟩
  let p : Polynomial E := minpoly E α
  have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hp_splits_N : (p.map (algebraMap E N)).Splits := Normal.splits (inferInstance : Normal E N) α
  obtain ⟨roots, hfacN⟩ := Polynomial.splits_iff_exists_multiset.mp hp_splits_N
  have hpN_monic : (p.map (algebraMap E N)).Monic := hp_monic.map (algebraMap E N)
  rw [hpN_monic.leadingCoeff, map_one, one_mul] at hfacN
  obtain ⟨hNE_eq_adjoin, hα_int_E', hq_eq_p⟩ :=
    galois_base_change_minpoly N E' hdisj α hα_gen
  let q : Polynomial E' := minpoly E' αNE
  -- Step 3: `FiniteDimensional E' NE`, `finrank E' NE = finrank E N`, and `IsGalois E' NE`
  have hfin_NE : FiniteDimensional E' NE := by
    have _ : FiniteDimensional E' (IntermediateField.adjoin E' ({αNE} : Set NE)) :=
      IntermediateField.adjoin.finiteDimensional hα_int_E'
    exact Module.Finite.equiv
      ((IntermediateField.equivOfEq hNE_eq_adjoin).trans IntermediateField.topEquiv).toLinearEquiv
  have hrank_eq : Module.finrank E' NE = Module.finrank E N := by
    have h1 : Module.finrank E' NE = q.natDegree := by
      have heq := LinearEquiv.finrank_eq
        ((IntermediateField.equivOfEq hNE_eq_adjoin).trans IntermediateField.topEquiv).toLinearEquiv
      rw [← heq, IntermediateField.adjoin.finrank hα_int_E']
    have h2 : Module.finrank E N = p.natDegree := by
      have heq := LinearEquiv.finrank_eq
        ((IntermediateField.equivOfEq hα_gen).trans IntermediateField.topEquiv).toLinearEquiv
      rw [← heq, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
    rw [h1, h2]
    dsimp only [q, p, αNE]
    rw [hq_eq_p, Polynomial.natDegree_map_eq_of_injective (algebraMap E E').injective]
  have hsplit_NE : Polynomial.IsSplittingField E' NE (p.map (algebraMap E E')) := by
    refine ⟨?_, ?_⟩
    · have hmap : (p.map (algebraMap E E')).map (algebraMap E' NE) = p.map (algebraMap E NE) := by
        rw [Polynomial.map_map]
        exact congrArg (fun f => p.map f) (IsScalarTower.algebraMap_eq E E' NE).symm
      rw [hmap]
      let hincl : N →+* NE := (IntermediateField.inclusion hN_NE).toRingHom
      have hfacNE : p.map (algebraMap E NE) =
          (roots.map fun (r : N) => Polynomial.X - Polynomial.C (hincl r)).prod := by
        have h1 := congrArg (Polynomial.map hincl) hfacN
        rw [Polynomial.map_map] at h1
        have hcomp : hincl.comp (algebraMap E N) = algebraMap E NE :=
          RingHom.ext fun r => Subtype.ext rfl
        rw [hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at h1
        simpa only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h1
      rw [hfacNE]
      have hrew : (roots.map fun (r : N) => Polynomial.X - Polynomial.C (hincl r)) =
          (roots.map hincl).map fun r => Polynomial.X - Polynomial.C r := by
        rw [Multiset.map_map]; rfl
      rw [hrew]
      exact splits_multiset_prod_X_sub_C _
    · rw [eq_top_iff, ← algebra_adjoin_eq_top_of_intermediateField ({αNE} : Set NE) hNE_eq_adjoin]
      apply Algebra.adjoin_mono
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      rw [Polynomial.mem_rootSet_of_ne (hp_monic.map (algebraMap E E')).ne_zero]
      rw [← hq_eq_p]
      exact minpoly.aeval E' αNE
  have hnorm_NE : Normal E' NE := Normal.of_isSplittingField (p.map (algebraMap E E'))
  have hgal_NE : IsGalois E' NE := IsGalois.mk
  -- Step 4: Restriction `res : Gal(NE/E') ≃* Gal(N/E)`
  let hres_fun : (NE ≃ₐ[E'] NE) → (N ≃ₐ[E] N) := fun σ => by
    let σE : NE ≃ₐ[E] NE := σ.restrictScalars E
    let f : N →ₐ[E] N :=
      { toFun := fun x => ⟨(σ ⟨(x : M), hN_NE x.2⟩ : M), normal_subfield_stable hN_NE σE x.2⟩
        map_one' := Subtype.ext (congrArg (Subtype.val : NE → M) (map_one σ))
        map_mul' := fun x y => Subtype.ext (congrArg (Subtype.val : NE → M) (map_mul σ ⟨(x : M), hN_NE x.2⟩ ⟨(y : M), hN_NE y.2⟩))
        map_zero' := Subtype.ext (congrArg (Subtype.val : NE → M) (map_zero σ))
        map_add' := fun x y => Subtype.ext (congrArg (Subtype.val : NE → M) (map_add σ ⟨(x : M), hN_NE x.2⟩ ⟨(y : M), hN_NE y.2⟩))
        commutes' := fun r => Subtype.ext (by
          change (σ (algebraMap E NE r) : M) = algebraMap E M r
          rw [IsScalarTower.algebraMap_apply E E' NE r, σ.commutes]
          rfl) }
    exact AlgEquiv.ofBijective f ⟨f.injective, f.toLinearMap.surjective_of_injective f.injective⟩
  let resHom : (NE ≃ₐ[E'] NE) →* (N ≃ₐ[E] N) :=
    { toFun := hres_fun
      map_one' := AlgEquiv.ext fun x => Subtype.ext rfl
      map_mul' := fun σ τ => AlgEquiv.ext fun x => Subtype.ext (by
        change (σ (τ ⟨(x : M), hN_NE x.2⟩) : M) = _
        rfl) }
  have hres_inj : Function.Injective resHom := by
    intro σ τ hst
    exact algEquiv_eq_of_eq_on_adjoin αNE hNE_eq_adjoin σ τ
      (Subtype.ext (congrArg (fun f : N ≃ₐ[E] N => (f α : M)) hst))
  obtain ⟨res, hres_eq⟩ := mulEquiv_of_injective_galois hrank_eq resHom hres_inj
  have hres_val : ∀ σ (x : N), (res σ x : M) = (σ ⟨(x : M), hN_NE x.2⟩ : M) := fun σ x => by
    rw [hres_eq σ]; rfl
  refine ⟨hfin_NE, hgal_NE, res, hres_val, ?_⟩
  exact galois_base_change_fixed_abstract NE.val.toRingHom NE.val.injective (fun z => z.2)
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun _ => rfl) hrank_eq res
    (fun σ x z hz => by
      have hz_eq : z = ⟨(x : M), hN_NE x.2⟩ := Subtype.ext hz
      rw [hz_eq]
      exact (hres_val σ x).symm)

omit [CharZero E] in
/-- Residual `S_{e-1}` Galois splitting over one marked sheet (`e ≥ 3`, §12.2):
given a finite Galois extension `N / E` with `Gal(N/E) ≃* Perm (Fin e)` (`e ≥ 3`),
distinct roots `x : Fin e → N` permuted by `Gal(N/E)`, discriminant root `d ∈ N`
transforming by `Perm.sign`, and marked sheets `P₀ = Fix(Stab(0))`, `P₁ = Fix(Stab(1))`,
over `P₁` the Galois group `Gal(N / P₁)` is isomorphic to `Perm (Fin (e - 1))`,
`P₀ ⊔ P₁` is the fixed field of its `Stab(0)`, and `d` still transforms by `Perm.sign`! -/
theorem sym_residual_splitting {e : ℕ} (he : 3 ≤ e)
    (N : IntermediateField E M) [FiniteDimensional E N] [IsGalois E N]
    (eqG : (N ≃ₐ[E] N) ≃* Perm (Fin e))
    (x : Fin e → N) (hx_inj : Function.Injective x)
    (hx_eq : ∀ σ : N ≃ₐ[E] N, ∀ i, σ (x i) = x (eqG σ i))
    {d : N} (hd_act : ∀ σ : N ≃ₐ[E] N, σ d = (Perm.sign (eqG σ) : N) * d) :
    let z0 : Fin e := ⟨0, by omega⟩
    let z1 : Fin e := ⟨1, by omega⟩
    let P₀ : IntermediateField E N := IntermediateField.fixedField
      ((MulAction.stabilizer (Perm (Fin e)) z0).comap eqG.toMonoidHom)
    let P₁ : IntermediateField E N := IntermediateField.fixedField
      ((MulAction.stabilizer (Perm (Fin e)) z1).comap eqG.toMonoidHom)
    ∃ eqR : (N ≃ₐ[P₁] N) ≃* Perm (Fin (e - 1)),
      (∀ τ : N ≃ₐ[P₁] N, τ d = (Perm.sign (eqR τ) : N) * d) ∧
      (∃ x' : Fin (e - 1) → N, Function.Injective x' ∧
        (∀ τ : N ≃ₐ[P₁] N, ∀ i, τ (x' i) = x' (eqR τ i))) ∧
      (∀ z : N, z ∈ P₀ ⊔ P₁ ↔ ∀ τ : N ≃ₐ[P₁] N, eqR τ ⟨0, by omega⟩ = ⟨0, by omega⟩ → τ z = z) := by
  intro z0 z1 P₀ P₁
  -- Embedding `ι : Fin (e - 1) → Fin e` skipping `z1 = 1` (mapping `0 ↦ 0` and `k ≥ 1 ↦ k + 1`)
  let ι : Fin (e - 1) → Fin e := fun i =>
    if h : i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hι_ne1 : ∀ i, ι i ≠ z1 := by
    intro i; simp only [ι, z1]; split_ifs with h
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]; omega
  have hι_inj : Function.Injective ι := by
    intro i j hij
    simp only [ι] at hij
    split_ifs at hij with hi hj hj <;> simp [Fin.ext_iff] at hij ⊢ <;> omega
  have hι0 : ι ⟨0, by omega⟩ = z0 := rfl
  have hι_surj : ∀ j : Fin e, j ≠ z1 → ∃ i : Fin (e - 1), ι i = j := by
    intro j hj
    by_cases h0 : j.val = 0
    · exact ⟨⟨0, by omega⟩, Fin.ext h0.symm⟩
    · have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
      have hsub : j.val - 1 ≠ 0 := by omega
      refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
      simp only [ι, hsub, ↓reduceDIte, Fin.ext_iff]
      omega
  -- Map `Gal(N/P₁) → Stab(z1) → Perm (Fin (e - 1))`
  let restrictAut : (N ≃ₐ[P₁] N) →* (N ≃ₐ[E] N) :=
    { toFun := fun τ => τ.restrictScalars E
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hfix1 : ∀ τ : N ≃ₐ[P₁] N, eqG (restrictAut τ) z1 = z1 := by
    intro τ
    have hx1P : x z1 ∈ P₁ := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      rw [hx_eq σ z1]
      exact congrArg x hσ
    have h1 : τ (x z1) = x z1 := τ.commutes ⟨x z1, hx1P⟩
    have h2 : (restrictAut τ) (x z1) = x (eqG (restrictAut τ) z1) := hx_eq _ z1
    exact hx_inj (h2.symm.trans h1)
  let rawPerm : (N ≃ₐ[P₁] N) → Fin (e - 1) → Fin (e - 1) := fun τ i =>
    (hι_surj (eqG (restrictAut τ) (ι i))
      (fun h => hι_ne1 i ((eqG (restrictAut τ)).injective (h.trans (hfix1 τ).symm)))).choose
  have hraw_spec : ∀ τ i, ι (rawPerm τ i) = eqG (restrictAut τ) (ι i) := fun τ i =>
    (hι_surj (eqG (restrictAut τ) (ι i))
      (fun h => hι_ne1 i ((eqG (restrictAut τ)).injective (h.trans (hfix1 τ).symm)))).choose_spec
  let toPermFun : (N ≃ₐ[P₁] N) → Perm (Fin (e - 1)) := fun τ =>
    Equiv.ofBijective (rawPerm τ)
      ((Finite.injective_iff_bijective).mp fun i j hij =>
        hι_inj ((eqG (restrictAut τ)).injective (by rw [← hraw_spec τ i, ← hraw_spec τ j, hij])))
  have htoPerm_spec : ∀ τ i, ι (toPermFun τ i) = eqG (restrictAut τ) (ι i) := hraw_spec
  let toPerm : (N ≃ₐ[P₁] N) →* Perm (Fin (e - 1)) :=
    { toFun := toPermFun
      map_one' := by
        apply Equiv.ext; intro i; apply hι_inj
        rw [htoPerm_spec, map_one, map_one]; rfl
      map_mul' := fun τ₁ τ₂ => by
        apply Equiv.ext; intro i; apply hι_inj
        rw [Perm.mul_apply, htoPerm_spec, htoPerm_spec, htoPerm_spec, map_mul, map_mul]; rfl }
  have htoPerm_inj : Function.Injective toPerm := by
    intro τ₁ τ₂ h12
    apply AlgEquiv.ext; intro z
    have hG_eq : eqG (restrictAut τ₁) = eqG (restrictAut τ₂) := by
      apply Equiv.ext; intro j
      by_cases hj : j = z1
      · rw [hj, hfix1, hfix1]
      · obtain ⟨i, rfl⟩ := hι_surj j hj
        rw [← htoPerm_spec τ₁ i, ← htoPerm_spec τ₂ i]
        exact congrArg (fun π => ι (π i)) h12
    exact congrFun (congrArg DFunLike.coe (eqG.injective hG_eq)) z
  -- Surjectivity: any `π : Perm (Fin (e - 1))` extends to `Perm (Fin e)` fixing `z1`!
  have htoPerm_surj : Function.Surjective toPerm := by
    intro π
    let f : Fin e → Fin e := fun j =>
      if hj : j = z1 then z1 else ι (π (hι_surj j hj).choose)
    have hfinj : Function.Injective f := by
      intro a b hab
      by_cases ha : a = z1 <;> by_cases hb : b = z1
      · exact ha.trans hb.symm
      · exfalso; simp only [f, ha, hb, ↓reduceDIte] at hab; exact hι_ne1 _ hab.symm
      · exfalso; simp only [f, ha, hb, ↓reduceDIte] at hab; exact hι_ne1 _ hab
      · simp only [f, ha, hb, ↓reduceDIte] at hab
        have h1 := π.injective (hι_inj hab)
        have h2 := (hι_surj a ha).choose_spec
        have h3 := (hι_surj b hb).choose_spec
        rw [← h2, ← h3, h1]
    let πE : Perm (Fin e) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
    have hπE1 : πE z1 = z1 := by change f z1 = z1; simp [f]
    have hπEι : ∀ i, πE (ι i) = ι (π i) := by
      intro i
      change f (ι i) = ι (π i)
      simp only [f, hι_ne1 i, ↓reduceDIte]
      congr 2
      exact hι_inj (hι_surj (ι i) (hι_ne1 i)).choose_spec
    let σ : N ≃ₐ[E] N := eqG.symm πE
    have hσ_fix : ∀ y : P₁, σ y = y := by
      intro y
      have hy := y.2
      rw [IntermediateField.mem_fixedField_iff] at hy
      exact hy σ (by change eqG σ z1 = z1; rw [eqG.apply_symm_apply]; exact hπE1)
    let τ : N ≃ₐ[P₁] N :=
      AlgEquiv.ofCommutes σ.toRingEquiv (fun y => hσ_fix y)
    refine ⟨τ, ?_⟩
    apply Equiv.ext; intro i; apply hι_inj
    change ι (toPermFun τ i) = ι (π i)
    rw [htoPerm_spec]
    have hreq : restrictAut τ = σ := AlgEquiv.ext fun _ => rfl
    rw [hreq, eqG.apply_symm_apply, hπEι]
  let eqR : (N ≃ₐ[P₁] N) ≃* Perm (Fin (e - 1)) :=
    MulEquiv.ofBijective toPerm ⟨htoPerm_inj, htoPerm_surj⟩
  -- Sign preservation: extending a permutation by fixing `z1` preserves `Perm.sign`!
  have hsign_eq : ∀ τ : N ≃ₐ[P₁] N, Perm.sign (eqG (restrictAut τ)) = Perm.sign (eqR τ) := by
    intro τ
    -- Build the embedding `Perm (Fin (e - 1)) →* Perm (Fin e)` fixing `z1`
    let embFun : Perm (Fin (e - 1)) → Perm (Fin e) := fun π =>
      Equiv.ofBijective
        (fun j => if hj : j = z1 then z1 else ι (π (hι_surj j hj).choose))
        ((Finite.injective_iff_bijective).mp fun a b hab => by
          by_cases ha : a = z1 <;> by_cases hb : b = z1
          · exact ha.trans hb.symm
          · exfalso; simp only [ha, hb, ↓reduceDIte] at hab; exact hι_ne1 _ hab.symm
          · exfalso; simp only [ha, hb, ↓reduceDIte] at hab; exact hι_ne1 _ hab
          · simp only [ha, hb, ↓reduceDIte] at hab
            have h1 := π.injective (hι_inj hab)
            rw [← (hι_surj a ha).choose_spec, ← (hι_surj b hb).choose_spec, h1])
    have hemb_ι : ∀ π i, embFun π (ι i) = ι (π i) := fun π i => by
      change (if hj : ι i = z1 then z1 else ι (π (hι_surj (ι i) hj).choose)) = ι (π i)
      simp only [hι_ne1 i, ↓reduceDIte]
      congr 2
      exact hι_inj (hι_surj (ι i) (hι_ne1 i)).choose_spec
    have hemb_1 : ∀ π, embFun π z1 = z1 := fun π => by
      dsimp only [embFun]
      rw [Equiv.ofBijective_apply]
      simp
    have hemb_mul : ∀ π₁ π₂, embFun (π₁ * π₂) = embFun π₁ * embFun π₂ := by
      intro π₁ π₂; apply Equiv.ext; intro j
      by_cases hj : j = z1
      · rw [hj, Perm.mul_apply, hemb_1, hemb_1, hemb_1]
      · obtain ⟨i, rfl⟩ := hι_surj j hj
        rw [Perm.mul_apply, hemb_ι, hemb_ι, hemb_ι]; rfl
    have hemb_swap : ∀ a b : Fin (e - 1), embFun (swap a b) = swap (ι a) (ι b) := by
      intro a b; apply Equiv.ext; intro j
      by_cases hj : j = z1
      · rw [hj, hemb_1, swap_apply_of_ne_of_ne (hι_ne1 a).symm (hι_ne1 b).symm]
      · obtain ⟨i, rfl⟩ := hι_surj j hj
        rw [hemb_ι]
        by_cases hia : i = a
        · subst hia; rw [swap_apply_left, swap_apply_left]
        · by_cases hib : i = b
          · subst hib; rw [swap_apply_right, swap_apply_right]
          · rw [swap_apply_of_ne_of_ne hia hib,
              swap_apply_of_ne_of_ne (fun h => hia (hι_inj h)) (fun h => hib (hι_inj h))]
    have hemb_sign : ∀ π : Perm (Fin (e - 1)), Perm.sign (embFun π) = Perm.sign π := by
      intro π
      induction π using Perm.swap_induction_on with
      | one =>
        have h1 : embFun 1 = 1 := by
          apply Equiv.ext; intro j
          by_cases hj : j = z1
          · rw [hj, hemb_1]; rfl
          · obtain ⟨i, rfl⟩ := hι_surj j hj; rw [hemb_ι]; rfl
        rw [h1, map_one, map_one]
      | swap_mul f a b hab ih =>
        rw [hemb_mul, hemb_swap, map_mul, map_mul, ih, Perm.sign_swap hab,
          Perm.sign_swap (fun h => hab (hι_inj h))]
    have hmatch : eqG (restrictAut τ) = embFun (eqR τ) := by
      apply Equiv.ext; intro j
      by_cases hj : j = z1
      · rw [hj, hfix1, hemb_1]
      · obtain ⟨i, rfl⟩ := hι_surj j hj
        rw [hemb_ι, ← htoPerm_spec τ i]; rfl
    rw [hmatch, hemb_sign]
  refine ⟨eqR, ?_, ⟨fun i => x (ι i), hx_inj.comp hι_inj, fun τ i => ?_⟩, ?_⟩
  · intro τ
    rw [← hsign_eq τ]
    exact hd_act (restrictAut τ)
  · change (restrictAut τ) (x (ι i)) = x (ι (toPermFun τ i))
    rw [hx_eq, htoPerm_spec]
  · -- Fixed field of `Stab_{Gal(N/P₁)}(0)` equals `P₀ ⊔ P₁`!
    intro z
    constructor
    · intro hzSup τ hτ0
      have hfix0 : eqG (restrictAut τ) z0 = z0 := by
        rw [← hι0, ← htoPerm_spec τ ⟨0, by omega⟩]
        exact congrArg ι hτ0
      let fixS : IntermediateField E N :=
        { carrier := {y : N | τ y = y}
          mul_mem' := fun {a b} ha hb => by change τ (a * b) = a * b; rw [map_mul, ha, hb]
          one_mem' := map_one τ
          add_mem' := fun {a b} ha hb => by change τ (a + b) = a + b; rw [map_add, ha, hb]
          zero_mem' := map_zero τ
          algebraMap_mem' := fun r => τ.commutes (algebraMap E P₁ r)
          inv_mem' := fun {a} ha => by change τ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
      have hP₀_le : P₀ ≤ fixS := fun y hy => by
        rw [IntermediateField.mem_fixedField_iff] at hy
        exact hy (restrictAut τ) hfix0
      have hP₁_le : P₁ ≤ fixS := fun y hy => τ.commutes ⟨y, hy⟩
      exact (sup_le hP₀_le hP₁_le : P₀ ⊔ P₁ ≤ fixS) hzSup
    · intro hz
      have hfix_sub : IntermediateField.fixingSubgroup (P₀ ⊔ P₁) =
          P₀.fixingSubgroup ⊓ P₁.fixingSubgroup :=
        IntermediateField.fixingSubgroup_sup
      rw [← IsGalois.fixedField_fixingSubgroup (P₀ ⊔ P₁), hfix_sub, IntermediateField.mem_fixedField_iff]
      intro σ ⟨hσ0, hσ1⟩
      have hσP₁ : ∀ y : P₁, σ y = y := fun y => hσ1 y
      let τ : N ≃ₐ[P₁] N := AlgEquiv.ofCommutes σ.toRingEquiv (hσP₁)
      have hτ0 : eqR τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        apply hι_inj
        rw [hι0]
        change ι (toPermFun τ ⟨0, by omega⟩) = z0
        rw [htoPerm_spec, hι0]
        have hreq : restrictAut τ = σ := AlgEquiv.ext fun _ => rfl
        rw [hreq]
        have hx0P : x z0 ∈ P₀ := by
          rw [IntermediateField.mem_fixedField_iff]
          intro π hπ; rw [hx_eq π z0]; exact congrArg x hπ
        have h1 : σ (x z0) = x z0 := hσ0 ⟨x z0, hx0P⟩
        exact hx_inj ((hx_eq σ z0).symm.trans h1)
      exact hz τ hτ0

end GaloisBaseChange

end Ivrii.Formal
