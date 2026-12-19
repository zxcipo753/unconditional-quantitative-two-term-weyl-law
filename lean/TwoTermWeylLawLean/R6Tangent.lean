module
public import TwoTermWeylLawLean.JetOrientation

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

abbrev Coord (n : ℕ) (F : Type) := Fin n → F

/-- Two independent tangency constraints account for exactly the
two missing dimensions. The complements need not be normal vectors. -/
theorem chart (hd : 1 ≤ d) (P U : Coord (2*(d-1)) F →ₗ[F] Coord d F)
    (N M v w : Coord d F) (hn : N ⬝ᵥ v ≠ 0) (hm : M ⬝ᵥ w ≠ 0)
    (hp : ∀ x, N ⬝ᵥ P x = 0) (hu : ∀ x, M ⬝ᵥ U x = 0)
    (hj : ∀ x, P x = 0 → U x = 0 → x = 0)
    (a b : Coord d F) (ha : N ⬝ᵥ a = 0) (hb : M ⬝ᵥ b = 0) :
    ∃ x, P x = a ∧ U x = b := by
  let L : (Coord (2*(d-1)) F × F × F) →ₗ[F] (Coord d F × Coord d F) :=
    { toFun := fun x => (P x.1 + x.2.1 • v, U x.1 + x.2.2 • w)
      map_add' := by intro x y; simp [add_smul,add_add_add_comm]
      map_smul' := by intro c x; simp [smul_add,smul_smul] }
  have split (x) (h : L x = (a,b)) : x.2.1 = 0 ∧ x.2.2 = 0 := by
    have h₁ : P x.1 + x.2.1 • v = a := congrArg Prod.fst h
    have h₂ : U x.1 + x.2.2 • w = b := congrArg Prod.snd h
    rw [← h₁,dotProduct_add,dotProduct_smul,hp,zero_add,smul_eq_mul] at ha
    rw [← h₂,dotProduct_add,dotProduct_smul,hu,zero_add,smul_eq_mul] at hb
    exact ⟨(mul_eq_zero.mp ha).resolve_right hn,(mul_eq_zero.mp hb).resolve_right hm⟩
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have h₁ : P x.1 + x.2.1 • v = 0 := congrArg Prod.fst hx
    have h₂ : U x.1 + x.2.2 • w = 0 := congrArg Prod.snd hx
    have hv := congrArg (fun z => N ⬝ᵥ z) h₁
    have hw := congrArg (fun z => M ⬝ᵥ z) h₂
    simp only [dotProduct_add,dotProduct_smul,hp,hu,zero_add,smul_eq_mul,
      dotProduct_zero] at hv hw
    have hv' := (mul_eq_zero.mp hv).resolve_right hn
    have hw' := (mul_eq_zero.mp hw).resolve_right hm
    rw [hv',zero_smul,add_zero] at h₁
    rw [hw',zero_smul,add_zero] at h₂
    exact Prod.ext (hj _ h₁ h₂) (Prod.ext hv' hw')
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Coord,finrank_prod]; omega)).mp hi
  obtain ⟨x,hx⟩ := hs (a,b)
  obtain ⟨h₁,h₂⟩ := split x hx
  change (P x.1 + x.2.1 • v, U x.1 + x.2.2 • w) = (a,b) at hx
  refine ⟨x.1,?_⟩
  simpa only [h₁,h₂,zero_smul,add_zero,Prod.mk.injEq] using hx

end Weyl.Jet.Infinite
