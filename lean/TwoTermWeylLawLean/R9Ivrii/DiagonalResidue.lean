module
public import TwoTermWeylLawLean.R9Ivrii.SeriesChart
public import Mathlib.RingTheory.PowerSeries.Order

/-! ## Specialization of regular functions to the diagonal of the chord -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.SeriesChart

variable {K M : Type} [Field K] [Field M] {D : Derivation ℤ K K}
    (J : SeriesChart D M)

def Res (x : M) (c : K) := ∃ p, J.ι p = x ∧ constantCoeff p = c

def Reg (x : M) := ∃ c, J.Res x c

def Good (x : M) := ∃ c, J.Res x c ∧ c ≠ 0

theorem center (p : PowerSeries K) : J.Res (J.ι p) (constantCoeff p) := ⟨p,rfl,rfl⟩

theorem t_res : J.Res J.t 0 := ⟨X,rfl,constantCoeff_X⟩

theorem res_zero : J.Res 0 0 := ⟨0,map_zero _,map_zero _⟩

theorem res_one : J.Res 1 1 := ⟨1,map_one _,map_one _⟩

theorem res_nat (n : ℕ) : J.Res n n := ⟨n,map_natCast _ _,map_natCast _ _⟩

theorem res_int (n : ℤ) : J.Res n n := ⟨n,map_intCast _ _,map_intCast _ _⟩

theorem res_two : J.Res 2 2 := ⟨2,map_ofNat _ _,map_ofNat _ _⟩

variable {J} {x y : M} {c d : K}

namespace Res

theorem reg (h : J.Res x c) : J.Reg x := ⟨_,h⟩

theorem unique (h : J.Res x c) (h' : J.Res x d) : c = d := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := h'
  rw [J.inj hq]

theorem ne (h : J.Res x c) (hc : c ≠ 0) : x ≠ 0 :=
  fun he => hc (h.unique (he.symm ▸ J.res_zero))

theorem good (h : J.Res x c) (hc : c ≠ 0) : J.Good x := ⟨_,h,hc⟩

theorem add (h : J.Res x c) (h' : J.Res y d) : J.Res (x+y) (c+d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := h'
  exact ⟨p+q,map_add _ _ _,map_add _ _ _⟩

theorem neg (h : J.Res x c) : J.Res (-x) (-c) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨-p,map_neg _ _,map_neg _ _⟩

theorem sub (h : J.Res x c) (h' : J.Res y d) : J.Res (x-y) (c-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add h'.neg

theorem mul (h : J.Res x c) (h' : J.Res y d) : J.Res (x*y) (c*d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := h'
  exact ⟨p*q,map_mul _ _ _,map_mul _ _ _⟩

theorem inv (h : J.Res x c) (hc : c ≠ 0) : J.Res x⁻¹ c⁻¹ := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨u,hu⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [← hu]
  refine ⟨↑u⁻¹,?_,?_⟩
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,Units.inv_mul,map_one]
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,Units.inv_mul,map_one]

theorem div (h : J.Res x c) (h' : J.Res y d) (hd : d ≠ 0) : J.Res (x/y) (c/d) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (h'.inv hd)

theorem swap (h : J.Res x c) : J.Res (J.swap x) c := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨Transport.rev p,(J.flip _).symm,Transport.rev_zero _⟩

theorem factor (h : J.Res x 0) : ∃ a, J.Reg a ∧ x = J.t * a := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr hp
  exact ⟨_,(J.center q).reg,by rw [hq,map_mul]; rfl⟩

end Res

namespace Reg

theorem add (h : J.Reg x) (k : J.Reg y) : J.Reg (x+y) :=
  (h.choose_spec.add k.choose_spec).reg

theorem sub (h : J.Reg x) (k : J.Reg y) : J.Reg (x-y) :=
  (h.choose_spec.sub k.choose_spec).reg

theorem mul (h : J.Reg x) (k : J.Reg y) : J.Reg (x*y) :=
  (h.choose_spec.mul k.choose_spec).reg

theorem swap (h : J.Reg x) : J.Reg (J.swap x) := h.choose_spec.swap.reg

theorem vanish (h : J.Reg x) : J.Res (J.t*x) 0 := by
  simpa only [zero_mul] using J.t_res.mul h.choose_spec

theorem powers (h : J.Reg x) (n : ℕ) : J.Reg (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact J.res_one.reg
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem div (h : J.Reg x) (k : J.Good y) : J.Reg (x/y) :=
  (h.choose_spec.div k.choose_spec.1 k.choose_spec.2).reg

end Reg

theorem Good.reg (h : J.Good x) : J.Reg x := h.choose_spec.1.reg

theorem Good.ne (h : J.Good x) : x ≠ 0 := h.choose_spec.1.ne h.choose_spec.2

theorem Good.swap (h : J.Good x) : J.Good (J.swap x) :=
  h.choose_spec.1.swap.good h.choose_spec.2

end Ivrii.Formal.SeriesChart
