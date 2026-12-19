module
public import TwoTermWeylLawLean.R9Taylor

@[expose] public section
noncomputable section
open MvPowerSeries Ivrii.Formal.Expansion
namespace Weyl.Jet.ChartTaylor
variable {σ K : Type} [_root_.Field K]
variable [CharZero K] {L : Type} [CommRing L] [Algebra ℚ L] [Fintype σ] {D : σ → Derivation ℚ L L}
    (f : L →+* K) (hc : commuting D)

include hc in
theorem add (x y : L) :
    expansion D f (x+y) = expansion D f x + expansion D f y := by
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
    expansion D f (x*y) = expansion D f x * expansion D f y := by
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
theorem stationary {x : L} (h : ∀ i, D i x = 0) : expansion D f x = C (f x) := by
  have hz : expansion D f 0 = 0 := by
    have he := add f hc 0 0
    rw [add_zero] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  apply pderiv.ext
  · intro i
    rw [derivative _ _ hc,h,hz,pderiv_C]
  · rw [center,constantCoeff_C]

def embed (hc : commuting D) : L →+* MvPowerSeries σ K where
  toFun := expansion D f
  map_zero' := by rw [stationary f hc (fun _ => map_zero _),map_zero,map_zero]
  map_one' := by rw [stationary f hc (fun _ => Derivation.map_one_eq_zero _),map_one,map_one]
  map_add' := add f hc
  map_mul' := mul f hc

theorem value (x : L) : constantCoeff (embed f hc x) = f x := center D f x

theorem equation (x : L) (i : σ) : pderiv i (embed f hc x) = embed f hc (D i x) :=
  derivative _ _ hc x i

end Weyl.Jet.ChartTaylor
