module
public import TwoTermWeylLawLean.R9Ivrii.FieldTaylor

/-! ## Field operations and differential identities for multivariate Taylor series -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal.Expansion

variable {σ K : Type} [Field K] {a b c d : MvPowerSeries σ K} {k : ℕ}

def Match (k : ℕ) (a b : MvPowerSeries σ K) : Prop :=
  ∀ i : σ →₀ ℕ, i.degree ≤ k → coeff i a = coeff i b

theorem Match.refl (a : MvPowerSeries σ K) (k : ℕ) : Match k a a :=
  fun _ _ => rfl

theorem Match.center (h : constantCoeff a = constantCoeff b) :
    Match 0 a b := by
  intro i hi
  rw [(Finsupp.degree_eq_zero_iff i).mp (Nat.eq_zero_of_le_zero hi), coeff_zero_eq_constantCoeff, h]

theorem Match.succ [CharZero K] (h : constantCoeff a = constantCoeff b)
    (hp : ∀ i, Match k (pderiv i a) (pderiv i b)) : Match (k+1) a b := by
  intro d hd
  by_cases he : d = 0
  · rw [he,coeff_zero_eq_constantCoeff,h]
  obtain ⟨i,hi : d i ≠ 0⟩ := Finsupp.ne_iff.mp he
  have hle : Finsupp.single i 1 ≤ d := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using Nat.one_le_iff_ne_zero.mpr hi
    · simp [Finsupp.single_eq_of_ne hj]
  let e := d - Finsupp.single i 1
  have he' : e + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
  have hk : e.degree ≤ k := by
    rw [← he',map_add,Finsupp.degree_single] at hd
    exact Nat.le_of_succ_le_succ hd
  have hh := hp i e hk
  rw [coeff_pderiv,coeff_pderiv,he'] at hh
  exact mul_right_cancel₀ (show (e i : K) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero (e i)) hh

theorem Match.add (h : Match k a b) (h' : Match k c d) :
    Match k (a+c) (b+d) := by
  intro i hi
  rw [map_add,map_add,h i hi,h' i hi]

theorem eq_of_match (h : ∀ k : ℕ, Match k a b) : a = b := by
  ext d
  exact h d.degree d le_rfl

variable [CharZero K] {L : Type} [Field L] [Fintype σ] {D : σ → Derivation ℤ L L}
    (f : L →+* K) (hc : CommuteFamily D D)

include hc in
theorem add (x y : L) :
    series D f (x+y) = series D f x + series D f y := by
  apply eq_of_match
  intro k
  induction k generalizing x y with
  | zero => apply Match.center; simp only [center,map_add]
  | succ k ih =>
    apply Match.succ
    · simp only [center,map_add]
    intro i
    rw [derivative _ _ hc,map_add,map_add,derivative _ _ hc,derivative _ _ hc]
    exact ih _ _

include hc in
theorem mul (x y : L) :
    series D f (x*y) = series D f x * series D f y := by
  apply eq_of_match
  intro k
  induction k generalizing x y with
  | zero => apply Match.center; simp only [center,map_mul]
  | succ k ih =>
    apply Match.succ
    · simp only [center,map_mul]
    intro i
    rw [derivative _ _ hc,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,
      smul_eq_mul,add f hc,derivative _ _ hc,derivative _ _ hc]
    exact (ih _ _).add (ih _ _)

include hc in
theorem stationary {x : L} (h : ∀ i, D i x = 0) : series D f x = C (f x) := by
  have hz : series D f 0 = 0 := by
    have he := add f hc 0 0
    rw [add_zero] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  apply pderiv.ext
  · intro i
    rw [derivative _ _ hc,h,hz,pderiv_C]
  · rw [center,constantCoeff_C]

def embed (hc : CommuteFamily D D) : L →+* MvPowerSeries σ K where
  toFun := series D f
  map_zero' := by rw [stationary f hc (fun _ => map_zero _),map_zero,map_zero]
  map_one' := by rw [stationary f hc (fun _ => Derivation.map_one_eq_zero _),map_one,map_one]
  map_add' := add f hc
  map_mul' := mul f hc

theorem value (x : L) : constantCoeff (embed f hc x) = f x := center D f x

theorem equation (x : L) (i : σ) : pderiv i (embed f hc x) = embed f hc (D i x) :=
  derivative _ _ hc x i

end Ivrii.Formal.Expansion
