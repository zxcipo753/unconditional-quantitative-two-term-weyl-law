module
public import TwoTermWeylLawLean.R9TaylorHom

/-! Polynomial tests for the rank of the marked incoming ray. The rectangular
Jacobian is evaluated only after forming its Gram determinant. -/
@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge

variable {n q : ℕ} {B K : Type} [CommRing B] [_root_.Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

abbrev Idx (n : ℕ) := Axis n ⊕ Axis n
abbrev Power (K : Type) (n : ℕ) := MvPowerSeries (Vars n) K
abbrev Vector (K : Type) (n : ℕ) := Axis n → Power K n

def gram (M : Matrix (Idx n) (Vars n) B) := (Mᵀ * M).det

theorem gram_map {C : Type} [CommRing C] (f : B →+* C) (M : Matrix (Idx n) (Vars n) B) :
    f (gram M) = gram (M.map f) := by
  rw [gram,RingHom.map_det,gram]
  congr 1
  ext i j
  change f ((Mᵀ * M) i j) = _
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.transpose_apply,map_sum,map_mul]

theorem gram_iff (M : Matrix (Idx n) (Vars n) K) :
    gram M ≠ 0 ↔ ∀ x, M.mulVec x = 0 → x = 0 := by
  rw [gram,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Mᵀ * M).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot']
  rfl

def jac (p u : Vector K n) : Matrix (Idx n) (Vars n) (Power K n) :=
  Matrix.of fun i j => pderiv j (Sum.elim p u i)

theorem marked_iff (p u : Vector K n) :
    constantCoeff (gram (jac p u)) ≠ 0 ↔
      ∀ w : Vars n → K,
      (∀ b, ∑ a, w a * constantCoeff (pderiv a (p b)) = 0) →
      (∀ b, ∑ a, w a * constantCoeff (pderiv a (u b)) = 0) → w = 0 := by
  rw [gram_map,gram_iff]
  have h (w : Vars n → K) (i : Idx n) :
      ((jac p u).map constantCoeff).mulVec w i =
        ∑ a, w a * constantCoeff (pderiv a (Sum.elim p u i)) := by
    rw [Matrix.mulVec,dotProduct_comm]
    rfl
  constructor
  · intro hM w hp hu
    apply hM
    funext i
    rw [h]
    cases i with
    | inl b => exact hp b
    | inr b => exact hu b
  intro hw w hx
  exact hw w (fun b => (h w (.inl b)).symm.trans (congrFun hx _))
    (fun b => (h w (.inr b)).symm.trans (congrFun hx _))

structure Cycle (K : Type) [_root_.Field K] [LinearOrder K] (n q : ℕ) where
  p : ℕ → Vector K n
  u : ℕ → Vector K n
  t : ℕ → Power K n
  rank : constantCoeff (gram (jac (p 1) (u 0))) ≠ 0
  unit : ∀ i ≤ q, u i ⬝ᵥ u i = 1
  line : ∀ i < q, p (i+1) = p i + t i • u i
  tangent : ∀ i < q, ∀ a, (u i - u (i+1)) ⬝ᵥ (fun b => pderiv a (p (i+1) b)) = 0
  turn : ∀ i < q, constantCoeff (u i ⬝ᵥ (u i - u (i+1))) ≠ 0
  positive : ∀ i < q, 0 < constantCoeff (t i)
  closeP : p q = p 0
  closeU : u q = u 0

end Weyl.Jet.Bridge
