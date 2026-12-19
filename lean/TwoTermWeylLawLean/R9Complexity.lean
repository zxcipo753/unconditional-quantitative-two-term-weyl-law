module
public import TwoTermWeylLawLean.R9Tubes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
namespace Weyl.Tubes
variable {d : ℕ} {Ω : Set (V d)} {M : ℕ → ℕ}

def exponentCost (d q : ℕ) := 5 * Jet.index d q * (Jet.power d q + 3)

def eightPower (d : ℕ) := max 2 ((Finset.Icc 1 8).sup (exponentCost d))

theorem power_ge (d : ℕ) : 2 ≤ eightPower d := le_max_left _ _

theorem term_small (hΩ : Domain Ω) (hM : Majorants Ω M) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ Icc 1 8,
      term M (Jet.index d q) (Jet.power d q) 1 ((L:ℝ)^eightPower d) L ≤ 1/(L:ℝ)^12 := by
  rw [(Set.finite_Icc 1 8).eventually_all]
  intro q hq
  let n := Jet.index d q
  let p := Jet.power d q
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (M (n+2))] with L hL hML
  have hL1 : 1 ≤ L := by omega
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL1
  have hl' : 0 < (L:ℝ) := by linarith
  apply term_bound hM.2.1 hL1 (Jet.index_positive (eight_tests hΩ.1 hq.1 hq.2).1) (by positivity)
  have hb : (base M n L : ℝ) ≤ (L:ℝ)^5 := by
    unfold base
    rw [Nat.cast_mul,Nat.cast_pow,show (L:ℝ)^5 = (L:ℝ)^4*L from pow_succ _ 4]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hML) (by positivity)
  have hp : 0 < (base M n L:ℝ) := by exact_mod_cast base_pos hM.2.1 n hL1
  have he : exponentCost d q ≤ eightPower d :=
    (Finset.le_sup (f:=exponentCost d) (Finset.mem_Icc.mpr hq)).trans (le_max_right _ _)
  rw [one_mul,Real.log_pow]
  unfold complexityTerm
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log hp hb) (by positivity)).trans ?_
  rw [Real.log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Real.log_nonneg hl))
  unfold exponentCost
  push_cast
  exact le_of_eq (by ring)

end Weyl.Tubes
