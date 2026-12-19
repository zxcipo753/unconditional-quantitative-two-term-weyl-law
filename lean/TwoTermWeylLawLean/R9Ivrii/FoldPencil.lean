module
public import TwoTermWeylLawLean.R9Ivrii.LogarithmicSlope
public import TwoTermWeylLawLean.R9Ivrii.DarbouxPolynomial
public import TwoTermWeylLawLean.R9Ivrii.RegularInterpolation
import Mathlib.Tactic.Ring

/-! ## Transverse rates at the endpoints and at scalar test arguments -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.SeriesChart

variable {K M : Type} [Field K] [Field M] {D : Derivation ℤ K K}
    {J : SeriesChart D M} {T : RayPlane M} {l r H : M} {u c : K} {p : M[X]}

structure Fold (J : SeriesChart D M) (T : RayPlane M) (l r : M) (u c : K) : Prop where
  left : J.Res l u
  right : J.Res r u
  generic : ∀ n : ℕ, u ≠ (n : K)
  speed : c ≠ 0
  left_fixed : T.D l l = 0
  right_fixed : T.D r r = 0
  rise : J.LogSlope (J.t • T.D l) c
  fall : J.LogSlope (J.t • T.D r) (-c)
  exchange : J.swap r = l
  A : ∀ z, T.A (J.swap z) = J.swap (T.A z)
  B : ∀ z, T.B (J.swap z) = J.swap (T.B z)

def Eigen (J : SeriesChart D M) (T : RayPlane M) (p : M[X]) (H : M) :=
  ∀ z, T.D z z = 0 → (J.t • T.D z : Derivation ℤ M M) (p.eval z) = H * p.eval z

theorem eigen_of_eq {a : M} (J : SeriesChart D M)
    (he : pencilPolynomial T.A T.B p = C a * p) : J.Eigen T p (J.t*a) := by
  intro z hz
  change J.t * (T.A _ - z * T.B _) = _
  rw [pencilPolynomial_eval (show T.A z - z * T.B z = 0 from hz),he,eval_mul,eval_C,mul_assoc]

theorem Eigen.scalar (h : J.Eigen T p H) (l r : M) (n : ℕ) :
    ((r-l) • J.t • T.D (n : M) : Derivation ℤ M M) (p.eval (n : M)) =
      ((r-l)*H) * p.eval (n : M) := by
  change (r-l) * (J.t • T.D (n : M) : Derivation ℤ M M) _ = _
  rw [h _ (Derivation.map_natCast _ _),mul_assoc]

namespace Fold

variable (w : J.Fold T l r u c)
include w

theorem width : J.Res (r-l) 0 := by
  simpa only [sub_self] using w.right.sub w.left

theorem scalar [CharZero K] (n : ℕ) :
    ∃ a : K, J.LogSlope ((r-l) • J.t • T.D (n : M)) a ∧ a ≠ 0 := by
  refine ⟨_,w.rise.combine w.fall (w.right.sub (J.res_nat n))
    ((J.res_nat n).sub w.left) ?_,?_⟩
  · intro z
    change (r-l)*(J.t * (T.A z - (n : M) * T.B z)) =
      (r-n)*(J.t * (T.A z - l*T.B z)) + (n-l)*(J.t * (T.A z - r*T.B z))
    ring
  · rw [show (u-n)*c + (n-u)*(-c) = 2*(u-n)*c by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (w.generic n))) w.speed

theorem reflect {a : M} (hp : pencilPolynomial T.A T.B p = C a * p) :
    J.Eigen T (p.map J.swap) (J.t * J.swap a) := by
  apply eigen_of_eq
  rw [← pencilPolynomial_map J.swap w.A w.B,hp,Polynomial.map_mul,map_C]

end Fold
end Ivrii.Formal.SeriesChart
