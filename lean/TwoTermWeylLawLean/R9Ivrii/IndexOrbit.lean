module
public import TwoTermWeylLawLean.R9Ivrii.EightAlgebraic

/-! # Orbits under a permutation action of smaller or equal degree -/
public section
namespace Ivrii.Formal
open Equiv
variable {m r : ℕ}

/-- A subgroup of index at most m stabilizing a proper nonempty subset either fixes
one letter or fixes its complement pointwise. Count translates obtained by
swapping one inside and one outside letter. -/
theorem index_orbit (hr : r ≤ m) (f : Perm (Fin m) →* Perm (Fin r)) (a : Fin m) (b : Fin r)
    (h : ∃ p, f p b = b ∧ p a ≠ a) :
    m - 1 ≤ Nat.card {j // ∃ p, f p b = b ∧ p a = j} := by
  classical
  let S : Set (Fin m) := {j | ∃ p, f p b = b ∧ p a = j}
  have ha : a ∈ S := ⟨1,by rw [map_one]; rfl,rfl⟩
  have keep (p : Perm (Fin m)) (hp : f p b = b) {j} (hj : j ∈ S) : p j ∈ S := by
    obtain ⟨q,hq,rfl⟩ := hj
    exact ⟨p*q,by rw [map_mul,Perm.mul_apply,hq,hp],rfl⟩
  have ne (x : S) (y : ↥Sᶜ) : (x : Fin m) ≠ y.val :=
    fun he => y.2 (he ▸ x.2)
  let F (v : S × ↥Sᶜ) : {i : Fin r // i ≠ b} :=
    ⟨f (swap v.1.val v.2.val) b,fun he => v.2.2 (by
      simpa only [swap_apply_left] using keep _ he v.1.2)⟩
  have inj : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    have he' : f (swap x.val y.val) b = f (swap u.val v.val) b := congrArg Subtype.val he
    have hp : f (swap u.val v.val * swap x.val y.val) b = b := by
      rw [map_mul,Perm.mul_apply,he',← Perm.mul_apply,← map_mul,swap_mul_self,map_one]
      rfl
    have hh := keep _ hp x.2
    rw [Perm.mul_apply,swap_apply_left] at hh
    have hy : y.val = v.val := by
      by_contra hn
      rw [swap_apply_of_ne_of_ne (ne u y).symm hn] at hh
      exact y.2 hh
    have hx : x.val = u.val := by
      by_contra hn
      have hu := keep _ hp u.2
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne (Ne.symm hn) (ne u y),swap_apply_left] at hu
      exact v.2 hu
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  have hi := Nat.card_le_card_of_injective F inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fin] at hi
  have hc' : Fintype.card ↥Sᶜ = m - Fintype.card S := by
    exact (Fintype.card_subtype_compl (fun i => i ∈ S)).trans (by rw [Fintype.card_fin])
  rw [show Fintype.card {x // x = b} = 1 from Fintype.card_unique,hc'] at hi
  obtain ⟨p,hp,hpa⟩ := h
  have htwo : 1 < Fintype.card S := Fintype.one_lt_card_iff.mpr
    ⟨⟨p a,⟨p,hp,rfl⟩⟩,⟨a,ha⟩,fun he => hpa (congrArg Subtype.val he)⟩
  change m - 1 ≤ Nat.card S
  rw [Nat.card_eq_fintype_card]
  by_contra hlt
  have he : Fintype.card S + (m - Fintype.card S) = m := by omega
  have hlt' : 2 ≤ m - Fintype.card S := by omega
  have hi' : Fintype.card S * (m - Fintype.card S) < m := by omega
  nlinarith [Nat.mul_le_mul (show 2 ≤ Fintype.card S by omega) hlt',
    Nat.mul_le_mul_left (Fintype.card S) hlt',
    Nat.mul_le_mul_right (m - Fintype.card S) (show 2 ≤ Fintype.card S by omega)]

end Ivrii.Formal

