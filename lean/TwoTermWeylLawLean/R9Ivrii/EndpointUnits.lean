module
public import TwoTermWeylLawLean.R9Ivrii.FoldPencil

/-! ## Opposite rates force unit evaluations at both endpoints -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.SeriesChart

variable {K M : Type} [Field K] [CharZero K] [Field M] {D : Derivation ℤ K K}
    {J : SeriesChart D M} {T : RayPlane M} {l r H x y : M} {u c : K} {p : M[X]}

theorem opposite_rates {d e : Derivation ℤ M M}
    (hd : J.LogSlope d c) (he : J.LogSlope e (-c)) (hc : c ≠ 0)
    (hx : J.Reg x) (hy : J.Reg y) (hx' : x ≠ 0) (hy' : y ≠ 0)
    (ha : d x = H * x) (hb : e y = H * y) : J.Res H 0 := by
  obtain ⟨n,a,hu,hn⟩ := hx.order hx'
  obtain ⟨m,b,hv,hm⟩ := hy.order hy'
  have h1 : J.Res H ((n : K)*c) := by
    rw [hn] at ha
    have hh := hd.eigenvalue (H := H) (n := n) hu (by rw [zpow_natCast]; exact ha)
    simpa only [Int.cast_natCast] using hh
  have h2 : J.Res H ((m : K)* (-c)) := by
    rw [hm] at hb
    have hh := he.eigenvalue (H := H) (n := m) hv (by rw [zpow_natCast]; exact hb)
    simpa only [Int.cast_natCast] using hh
  have hh : ((n+m : ℕ) : K)*c = 0 := by
    rw [Nat.cast_add,add_mul,h1.unique h2,mul_neg,neg_add_cancel]
  have h0 : n+m = 0 := by exact_mod_cast (mul_eq_zero.mp hh).resolve_right hc
  rw [show n = 0 by omega,Nat.cast_zero,zero_mul] at h1
  exact h1

namespace Fold

variable (w : J.Fold T l r u c)
include w

theorem scalar_units (hp : J.Eigen T p H) (hl : p.eval l ≠ 0)
    (hs : ∀ n : ℕ, p.eval (n : M) ≠ 0) (n : ℕ) : J.Good (p.eval (n : M)) := by
  obtain ⟨k,v,hv,he⟩ := J.order hl
  have hh := hp l w.left_fixed
  rw [he] at hh
  have hH := w.rise.eigenvalue hv hh
  obtain ⟨a,ha,ha'⟩ := w.scalar n
  exact ha.unit ha' (hs n) (hp.scalar l r n) (by
    simpa only [zero_mul] using w.width.mul hH)

theorem units [CharZero M] (hp : J.Eigen T p H) (hl : p.eval l ≠ 0) (hr : p.eval r ≠ 0)
    (hs : ∀ n : ℕ, p.eval (n : M) ≠ 0) :
    J.Res H 0 ∧ J.Good (p.eval l) ∧ J.Good (p.eval r) ∧
      ∀ n : ℕ, J.Good (p.eval (n : M)) := by
  have hh := w.scalar_units hp hl hs
  have hu (n : ℕ) : J.Reg (p.eval (n : M)) := (hh n).reg
  have h1 := hp l w.left_fixed
  have h2 := hp r w.right_fixed
  have hH := opposite_rates w.rise w.fall w.speed (eval_reg w.left.reg hu)
    (eval_reg w.right.reg hu) hl hr h1 h2
  exact ⟨hH,w.rise.unit w.speed hl h1 hH,w.fall.unit (neg_ne_zero.mpr w.speed) hr h2 hH,hh⟩

end Fold
end Ivrii.Formal.SeriesChart
