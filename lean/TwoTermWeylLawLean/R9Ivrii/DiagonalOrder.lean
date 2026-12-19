module
public import TwoTermWeylLawLean.R9Ivrii.DiagonalResidue

/-! ## Factoring out the order at the diagonal and separating all its powers -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.SeriesChart

variable {K M : Type} [Field K] [Field M] {D : Derivation ℤ K K}
    {J : SeriesChart D M} {x : M}

theorem Reg.order (h : J.Reg x) (hn : x ≠ 0) :
    ∃ (n : ℕ) (a : M), J.Good a ∧ x = J.t ^ n * a := by
  obtain ⟨_,p,rfl,_⟩ := h
  have hp : p ≠ 0 := fun he => hn (by rw [he,map_zero])
  refine ⟨p.order.toNat,_,(J.center p.divXPowOrder).good
    (mt constantCoeff_divXPowOrder_eq_zero_iff.mp hp),?_⟩
  rw [t,← map_pow,← map_mul,X_pow_order_mul_divXPowOrder]

theorem order (J : SeriesChart D M) (hn : x ≠ 0) :
    ∃ (n : ℤ) (a : M), J.Good a ∧ x = J.t ^ n * a := by
  obtain ⟨p,q,hq,rfl⟩ := J.frac x
  have hp : J.ι p ≠ 0 := fun h => hn (by rw [h,zero_div])
  obtain ⟨n,a,ha,hp'⟩ := (J.center p).reg.order hp
  obtain ⟨m,b,hb,hq'⟩ := (J.center q).reg.order hq
  obtain ⟨a',ha',ha0⟩ := ha
  obtain ⟨b',hb',hb0⟩ := hb
  refine ⟨(n : ℤ)-m,a/b,(ha'.div hb' hb0).good (div_ne_zero ha0 hb0),?_⟩
  rw [hp',hq',zpow_sub₀ J.t_ne,zpow_natCast,zpow_natCast,div_mul_div_comm]

theorem divided (J : SeriesChart D M) (n : ℕ) :
    J.Reg (x / J.t^n) ↔ ∃ a, J.Reg a ∧ x = J.t^n * a := by
  constructor
  · intro h
    exact ⟨_,h,(mul_div_cancel₀ x (pow_ne_zero n J.t_ne)).symm⟩
  · rintro ⟨a,ha,rfl⟩
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero n J.t_ne)]

theorem next_order {n : ℕ} (h : J.Res (x / J.t^n) 0) : J.Reg (x / J.t^(n+1)) := by
  obtain ⟨a,ha,he⟩ := h.factor
  refine (J.divided _).mpr ⟨a,ha,?_⟩
  rw [pow_succ,mul_assoc,← he,mul_div_cancel₀ _ (pow_ne_zero n J.t_ne)]

theorem all_orders (J : SeriesChart D M) (h : ∀ n : ℕ, J.Reg (x / J.t^n)) : x = 0 := by
  obtain ⟨_,p,hp,_⟩ := (show J.Reg x by simpa only [pow_zero,div_one] using h 0)
  have hv : ∀ n : ℕ, X^n ∣ p := by
    intro n
    obtain ⟨a,⟨_,q,hq,_⟩,he⟩ := (J.divided _).mp (h n)
    refine ⟨q,J.inj ?_⟩
    rw [map_mul,map_pow,hq,hp,he,t]
  have hz : p = 0 := PowerSeries.ext fun m => by
    rw [X_pow_dvd_iff.mp (hv (m+1)) m (Nat.lt_succ_self m),map_zero]
  rw [← hp,hz,map_zero]

end Ivrii.Formal.SeriesChart
