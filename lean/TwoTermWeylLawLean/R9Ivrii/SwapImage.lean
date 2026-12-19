module
public import TwoTermWeylLawLean.R9Ivrii.SwapTest
import all TwoTermWeylLawLean.R9Ivrii.SwapTest

/-! # Transpositions under automorphisms in degree at least seven -/
public section
noncomputable section
namespace Ivrii.Formal
open Equiv Equiv.Perm
variable {m : ℕ} {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem ShortProducts.orbit {t : Perm α} (h : ShortProducts t) (p : Perm α)
    {a b c d : α} (hab : t (p (t (p⁻¹ a))) = b) (hbc : t (p (t (p⁻¹ b))) = c)
    (hcd : t (p (t (p⁻¹ c))) = d) : a = c ∨ a = d := by
  let s := t * (p * t * p⁻¹)
  have h1 : s a = b := hab
  have h2 : s b = c := hbc
  have h3 : s c = d := hcd
  rcases (show s ^ 2 = 1 ∨ s ^ 3 = 1 from h p) with h'|h'
  · left
    simpa only [sq,Perm.mul_apply,h1,h2,one_apply] using (congrArg (fun z : Perm α => z a) h').symm
  · right
    simpa only [pow_succ,Perm.mul_apply,h1,h2,h3,one_apply,pow_zero,one_mul] using
      (congrArg (fun z : Perm α => z a) h').symm

theorem ShortProducts.transposition (hm : 7 ≤ m) {t : Perm (Fin m)}
    (h : ShortProducts t) (hi : ∀ x, t (t x) = x) (hn : t ≠ 1) :
    ∃ a b, a ≠ b ∧ t = swap a b := by
  obtain ⟨a,ha⟩ : ∃ a, t a ≠ a := by
    by_contra! hh
    exact hn (Equiv.ext hh)
  refine ⟨a,t a,Ne.symm ha,?_⟩
  apply Equiv.ext
  intro c
  by_cases hc : c = a
  · subst c; rw [swap_apply_left]
  by_cases hd : c = t a
  · subst c; rw [swap_apply_right,hi]
  rw [swap_apply_of_ne_of_ne hc hd]
  by_contra hm'
  have ha' := hi a
  have hc' := hi c
  by_cases hf : ∃ e, t e = e
  · obtain ⟨e,he⟩ := hf
    let p := swap a c * swap c e
    have ep : p e = a := by simp only [p,mul_apply,swap_apply_right]
    have ap : p a = c := by
      unfold p
      rw [mul_apply,swap_apply_of_ne_of_ne (Ne.symm hc) (show a ≠ e by grind),
        swap_apply_left]
    have cp : p c = e := by
      simp only [p,mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (show e ≠ a by grind)
        (show e ≠ c by grind)]
    have free (x : Fin m) (hx : x ≠ a) (hy : x ≠ c) (hz : x ≠ e) : p⁻¹ x = x := by
      apply p.symm_apply_eq.mpr
      simp only [p,mul_apply,swap_apply_of_ne_of_ne hy hz,swap_apply_of_ne_of_ne hx hy]
    have hx := h.orbit p (a := a) (b := t a) (c := t c) (d := e)
      (by rw [show p⁻¹ a = e from p.symm_apply_eq.mpr ep.symm,he,ep])
      (by rw [free _ ha (by grind) (by grind),ha',ap])
      (by rw [free _ (by grind) hm' (by grind),hc',cp,he])
    grind
  push Not at hf
  have fresh (x y : Fin m) : ∃ z, z ≠ a ∧ z ≠ t a ∧ z ≠ c ∧ z ≠ t c ∧ z ≠ x ∧ z ≠ y := by
    let S : Finset (Fin m) := {a,t a,c,t c,x,y}
    have hcard : S.card ≤ 6 := by
      unfold S
      repeat' (apply le_trans (Finset.card_insert_le _ _); apply Nat.succ_le_succ)
      exact (Finset.card_singleton _).le
    obtain ⟨z,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (Finset.univ : Finset (Fin m)).card by rw [Finset.card_univ,Fintype.card_fin]; omega)
    exact ⟨z,by simpa [S] using hz.2⟩
  obtain ⟨e,hea,heb,hec,hed,_,_⟩ := fresh a c
  obtain ⟨g,hga,hgb,hgc,hgd,hge,hgf⟩ := fresh e (t e)
  have he := hi e
  have hg := hi g
  let p := swap a c * (swap c e * swap e g)
  have free (x : Fin m) (hx : x ≠ a) (hy : x ≠ c) (hz : x ≠ e) (hw : x ≠ g) : p⁻¹ x = x := by
    apply p.symm_apply_eq.mpr
    simp only [p,mul_apply,swap_apply_of_ne_of_ne hz hw,swap_apply_of_ne_of_ne hy hz,
      swap_apply_of_ne_of_ne hx hy]
  have h₁ := hf e
  have h₂ := hf g
  have hx := h.orbit p (a := t a) (b := t c) (c := t e) (d := t g)
    (by rw [free _ ha (by grind) (by grind) (by grind),ha']; simp only [p,mul_apply,
          swap_apply_of_ne_of_ne (Ne.symm hea) (Ne.symm hga),
          swap_apply_of_ne_of_ne (Ne.symm hc) (Ne.symm hea),swap_apply_left])
    (by rw [free _ (by grind) hm' (by grind) (by grind),hc']; simp only [p,mul_apply,
          swap_apply_of_ne_of_ne (Ne.symm hec) (Ne.symm hgc),swap_apply_left,
          swap_apply_of_ne_of_ne hea hec])
    (by rw [free _ (by grind) (by grind) h₁ (by grind),he]; simp only [p,mul_apply,
          swap_apply_left,swap_apply_of_ne_of_ne hgc hge,swap_apply_of_ne_of_ne hga hgc])
  grind

theorem image_swap (hm : 7 ≤ m) (f : Perm (Fin m) ≃* Perm (Fin m))
    {i j : Fin m} (hne : i ≠ j) : ∃ a b, a ≠ b ∧ f (swap i j) = swap a b := by
  apply ShortProducts.transposition hm
  · rintro p
    obtain ⟨p,rfl⟩ := f.surjective p
    exact (swap_short i j p).imp (fun hh => by simpa using congrArg f hh)
      (fun hh => by simpa using congrArg f hh)
  · intro x
    exact congrArg (fun z : Perm (Fin m) => z x)
      (show f (swap i j) * f (swap i j) = 1 by rw [← map_mul,swap_mul_self,map_one])
  · rw [← map_one f,f.injective.ne_iff,Ne,swap_eq_one_iff]
    exact hne

end Ivrii.Formal
