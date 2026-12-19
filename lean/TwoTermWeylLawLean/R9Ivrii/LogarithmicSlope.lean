module
public import TwoTermWeylLawLean.R9Ivrii.DiagonalOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## Residues of a logarithmic derivative in the transverse parameter -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.SeriesChart

variable {K M : Type} [Field K] [Field M] {D : Derivation ℤ K K}
    {J : SeriesChart D M} {x y H G : M} {a b c : K} {d : Derivation ℤ M M}

structure LogSlope (J : SeriesChart D M) (d : Derivation ℤ M M) (c : K) : Prop where
  vanish : ∀ z, J.Reg z → J.Res (d z) 0
  rate : J.Res (d J.t / J.t) c

namespace LogSlope

theorem combine {e F : Derivation ℤ M M} {p q : K}
    (h : J.LogSlope d a) (k : J.LogSlope e b) (hp : J.Res x p) (hq : J.Res y q)
    (he : ∀ z, F z = x * d z + y * e z) : J.LogSlope F (p*a + q*b) := by
  constructor
  · intro z hz
    rw [he]
    simpa only [mul_zero,add_zero] using (hp.mul (h.vanish z hz)).add (hq.mul (k.vanish z hz))
  · rw [he,add_div,mul_div_assoc,mul_div_assoc]
    exact (hp.mul h.rate).add (hq.mul k.rate)

theorem factor (h : J.LogSlope d c) (n : ℤ) (hx : J.Res x a) :
    J.Res (d (J.t^n*x) / J.t^n) ((n : K)*c*a) := by
  have he : d (J.t^n*x) / J.t^n = (n : M) * (d J.t / J.t) * x + d x := by
    rw [Derivation.leibniz,Derivation.leibniz_zpow,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      zsmul_eq_mul,zpow_sub₀ J.t_ne,zpow_one]
    have ht := J.t_ne
    have hn := zpow_ne_zero n ht
    field_simp
    ring
  rw [he]
  simpa only [add_zero] using (((J.res_int n).mul h.rate).mul hx).add (h.vanish _ hx.reg)

theorem eigenvalue (h : J.LogSlope d c) {n : ℤ} (hx : J.Good x)
    (he : d (J.t^n*x) = H * (J.t^n*x)) : J.Res H ((n : K)*c) := by
  obtain ⟨a,hx,ha⟩ := hx
  have hh := h.factor n hx
  rw [he,mul_left_comm,mul_div_cancel_left₀ _ (zpow_ne_zero n J.t_ne)] at hh
  simpa only [mul_div_cancel_right₀ _ (hx.ne ha),mul_div_cancel_right₀ _ ha]
    using hh.div hx ha

theorem unit [CharZero K] (h : J.LogSlope d c) (hc : c ≠ 0)
    (hx : x ≠ 0) (he : d x = H * x) (hh : J.Res H 0) : J.Good x := by
  obtain ⟨n,u,hu,rfl⟩ := J.order hx
  have hn : (n : K) = 0 := (mul_eq_zero.mp ((h.eigenvalue hu he).unique hh)).resolve_right hc
  have hn' : n = 0 := by exact_mod_cast hn
  rwa [hn',zpow_zero,one_mul]

theorem variation (h : J.LogSlope d c) {n : ℕ} (hn : J.Res ((x-y)/J.t^n) a)
    (hy : J.Res y b) (hb : b ≠ 0) (hx : d x = H * x) (hy' : d y = G * y)
    (hh : J.Res H 0) :
    J.Res ((H-G)/J.t^n) ((n : K)*c*a/b) := by
  have hk := h.factor (n : ℤ) hn
  rw [zpow_natCast,mul_div_cancel₀ _ (pow_ne_zero n J.t_ne),Int.cast_natCast,
    map_sub,hx,hy'] at hk
  have ht := (hk.sub (hh.mul hn)).div hy hb
  rw [zero_mul,sub_zero] at ht
  have he : ((H*x-G*y)/J.t^n - H*((x-y)/J.t^n))/y = (H-G)/J.t^n := by
    rw [← mul_div_assoc,← sub_div,show H*x-G*y-H*(x-y)=(H-G)*y by ring,
      div_right_comm,mul_div_cancel_right₀ _ (hy.ne hb)]
  rwa [he] at ht

end LogSlope
end Ivrii.Formal.SeriesChart
