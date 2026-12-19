module
public import TwoTermWeylLawLean.R6Tangent

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

theorem orth_zero {u v x : Coord d F} (hv : v ⬝ᵥ u ≠ 0) (hx : x ⬝ᵥ u = 0)
    (he : ∀ a, v ⬝ᵥ a = 0 → x ⬝ᵥ a = 0) : x = 0 := by
  apply dotProduct_eq_zero_iff.mp
  intro a
  have h := he (a - ((v ⬝ᵥ a)/(v ⬝ᵥ u)) • u) (by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self])
  rwa [dotProduct_sub,dotProduct_smul,hx,smul_zero,sub_zero] at h

theorem regular (hd : 1 ≤ d) (P U : Coord (2*(d-1)) F →ₗ[F] Coord d F)
    (N u : Coord d F) (hn : N ⬝ᵥ u ≠ 0) (hu : u ⬝ᵥ u = 1)
    (hp : ∀ x, N ⬝ᵥ P x = 0) (hv : ∀ x, u ⬝ᵥ U x = 0)
    (hj : ∀ x, P x = 0 → U x = 0 → x = 0)
    (x) (hx : ∀ y, U x ⬝ᵥ P y = P x ⬝ᵥ U y) : x = 0 := by
  have ht := chart hd P U N u u u hn (by rw [hu]; exact one_ne_zero) hp hv hj
  apply hj
  · refine orth_zero (u:=N) (v:=u) (by rw [dotProduct_comm]; exact hn)
      (by rw [dotProduct_comm]; exact hp x) ?_
    intro b hb
    obtain ⟨y,ha,hb'⟩ := ht 0 b (dotProduct_zero _) hb
    rw [← hb',← hx,ha,dotProduct_zero]
  refine orth_zero hn (by rw [dotProduct_comm]; exact hv x) ?_
  intro a ha
  obtain ⟨y,ha',hb⟩ := ht a 0 ha (dotProduct_zero _)
  rw [← ha',hx,hb,dotProduct_zero]

def liftMatrix (j : A →+* F) (P : Matrix (Fin d) (Fin n) A) : Coord n F →ₗ[F] Coord d F :=
  (P.map j).mulVecLin

def alternating (P U : Matrix (Fin d) (Fin n) A) := Uᵀ * P - Pᵀ * U

theorem alternating_eval (j : A →+* F) (P U : Matrix (Fin d) (Fin n) A) (x y : Coord n F) :
    x ⬝ᵥ liftMatrix j (alternating P U) y =
      liftMatrix j U x ⬝ᵥ liftMatrix j P y - liftMatrix j P x ⬝ᵥ liftMatrix j U y := by
  have he : (alternating P U).map j = (U.map j)ᵀ * (P.map j) - (P.map j)ᵀ * (U.map j) := by
    ext i k
    simp [alternating,Matrix.mul_apply,map_sum]
  simp only [liftMatrix,mulVecLin_apply,he,sub_mulVec,dotProduct_sub]
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,
    dotProduct_mulVec x,vecMul_transpose]

theorem invertible_of_regular (j : A →+* F) (M : Matrix (Fin n) (Fin n) A)
    (h : ∀ x, (∀ y, x ⬝ᵥ liftMatrix j M y = 0) → x = 0) : j M.det ≠ 0 := by
  rw [RingHom.map_det]
  have hi : Function.Injective (M.map j).vecMul := by
    intro x y he
    rw [← sub_eq_zero]
    apply h
    intro z
    change (x-y) ⬝ᵥ (M.map j) *ᵥ z = 0
    dsimp only at he
    rw [dotProduct_mulVec,sub_vecMul,he,sub_self,zero_dotProduct]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.vecMul_injective_iff_isUnit.mp hi)).ne_zero

end Weyl.Jet.Infinite
