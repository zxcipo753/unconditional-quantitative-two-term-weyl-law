module
public import TwoTermWeylLawLean.R9Ivrii.EndpointOperators
import Mathlib.Tactic.Ring

/-! ## Differentiating the positions at the two ends of a chord -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal
open Transport

namespace SeriesChart
variable {K L M : Type} [Field K] [CharZero K] [Field L] [Field M]
    {D : Derivation ℤ K K} (J : SeriesChart D M)
    {G : Derivation ℤ L L} {f : L →+* K}

def plus (f : L →+* K) (G : Derivation ℤ L L) := J.ι.comp (flow f G)
def minus (f : L →+* K) (G : Derivation ℤ L L) := J.ι.comp (rev.comp (flow f G))

theorem plus_apply (x : L) : J.plus f G x = J.ι (flow f G x) := rfl
theorem minus_apply (x : L) : J.minus f G x = J.ι (rev (flow f G x)) := rfl

theorem switch (x : L) : J.swap (J.plus f G x) = J.minus f G x := J.flip _

theorem switch' (x : L) : J.swap (J.minus f G x) = J.plus f G x := by
  rw [← J.switch,J.invol]

theorem width {y : L} (hy : G y = 1) :
    J.plus f G y - J.minus f G y = 2 * J.t := by
  rw [plus_apply,minus_apply,flow_linear f _ hy,map_add (rev),rev_C,rev_X,
    map_add,map_add,map_neg,t]
  ring

theorem plus_motion (hf : ∀ x, D (f x) = f (G x)) (z : L) :
    J.rise (J.plus f G z) = 2 * J.plus f G (G z) ∧ J.fall (J.plus f G z) = 0 := by
  rw [rise_apply,fall_apply,plus_apply,plus_apply,J.hd,J.vd,flow_horizontal _ _ _ hf,
    flow_vertical,sub_self,two_mul]
  exact ⟨rfl,rfl⟩

theorem minus_motion (hf : ∀ x, D (f x) = f (G x)) (z : L) :
    J.rise (J.minus f G z) = 0 ∧ J.fall (J.minus f G z) = 2 * J.minus f G (G z) := by
  rw [rise_apply,fall_apply,minus_apply,minus_apply,J.hd,J.vd,rev_horizontal,
    flow_horizontal _ _ _ hf,rev_derivative,flow_vertical,map_neg,sub_neg_eq_add,
    add_neg_cancel,two_mul]
  exact ⟨rfl,rfl⟩

theorem even_derivative {a : PowerSeries K} (ha : rev a = a) :
    constantCoeff (d⁄dX a) = 0 := by
  have he := congrArg (fun x => constantCoeff (d⁄dX x)) ha
  rw [rev_derivative,map_neg,rev_zero] at he
  exact neg_eq_self.mp he

theorem slope_units {a : PowerSeries K} (ha : rev a = a)
    (hc : D (constantCoeff a) ≠ 0) :
    J.rise (J.ι a) ≠ 0 ∧ J.fall (J.ι a) ≠ 0 := by
  have h0 := even_derivative ha
  rw [rise_apply,fall_apply,J.hd,J.vd,← map_add,← map_sub]
  constructor
  · intro he
    have hh := congrArg constantCoeff (J.inj (he.trans (map_zero _).symm))
    rw [map_add,center_horizontal,h0,add_zero,map_zero] at hh
    exact hc hh
  · intro he
    have hh := congrArg constantCoeff (J.inj (he.trans (map_zero _).symm))
    rw [map_sub,center_horizontal,h0,sub_zero,map_zero] at hh
    exact hc hh

end SeriesChart
end Ivrii.Formal
