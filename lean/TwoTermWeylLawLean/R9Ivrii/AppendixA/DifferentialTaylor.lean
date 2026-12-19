module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.CommutingJet

/-! # The multivariate Taylor homomorphism at an arbitrary real specialization -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
variable {σ ι A : Type} [CommRing A] {D : σ → Derivation ℤ A A}

variable [Fintype σ] (φ : A →+* ℝ)

def series (D : σ → Derivation ℤ A A) (x : A) : MvPowerSeries σ ℝ :=
  fun d => φ (jet D x d) / multiFact d

theorem series_coeff (x : A) (d : σ →₀ ℕ) :
    coeff d (series φ D x) = φ (jet D x d) / multiFact d := rfl

theorem series_at (x : A) : constantCoeff (series φ D x) = φ x := by
  rw [← coeff_zero_eq_constantCoeff_apply,series_coeff,jet_zero]
  simp [multiFact]

theorem Commutes.coordDeriv (h : Commutes D) (x : A) (j : σ) :
    pderiv j (series φ D x) = series φ D (D j x) := by
  ext d
  rw [coeff_pderiv,series_coeff,series_coeff,h.succ,multiFact_succ,div_mul_eq_div_div,
    div_mul_cancel₀ _ (show (d j : ℝ)+1 ≠ 0 by positivity)]

theorem Commutes.add (h : Commutes D) (x y : A) :
    series φ D (x+y) = series φ D x + series φ D y := by
  apply eq_of_agreeThrough
  intro k
  induction k generalizing x y with
  | zero => apply AgreeThrough.center; rw [map_add,series_at,series_at,series_at,map_add]
  | succ k ih =>
    apply AgreeThrough.succ
    · rw [map_add,series_at,series_at,series_at,map_add]
    intro j
    rw [h.coordDeriv,map_add,map_add,h.coordDeriv,h.coordDeriv]
    exact ih _ _

theorem Commutes.mul (h : Commutes D) (x y : A) :
    series φ D (x*y) = series φ D x * series φ D y := by
  apply eq_of_agreeThrough
  intro k
  induction k generalizing x y with
  | zero => apply AgreeThrough.center; rw [map_mul,series_at,series_at,series_at,map_mul]
  | succ k ih =>
    apply AgreeThrough.succ
    · rw [map_mul,series_at,series_at,series_at,map_mul]
    intro j
    rw [h.coordDeriv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.add,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.coordDeriv,h.coordDeriv]
    exact (ih _ _).add (ih _ _)

theorem Commutes.zero (h : Commutes D) : series φ D 0 = 0 := by
  have hh := h.add φ 0 0
  rw [add_zero] at hh
  exact (add_left_cancel (hh.symm.trans (add_zero _).symm))

def taylor (h : Commutes D) : A →+* MvPowerSeries σ ℝ where
  toFun := series φ D
  map_zero' := h.zero φ
  map_one' := by
    apply pderiv.ext
    · intro j
      rw [h.coordDeriv,Derivation.map_one_eq_zero,h.zero,Derivation.map_one_eq_zero]
    rw [series_at,map_one,map_one]
  map_add' := h.add φ
  map_mul' := h.mul φ

theorem taylor_at (h : Commutes D) (x : A) : constantCoeff (taylor φ h x) = φ x :=
  series_at _ _

theorem taylor_partial (h : Commutes D) (x : A) (j : σ) :
    pderiv j (taylor φ h x) = taylor φ h (D j x) := h.coordDeriv _ _ _

end Ivrii.AppendixA.Diff
