module
public import TwoTermWeylLawLean.R9Ivrii.FieldExpansion
public import TwoTermWeylLawLean.JetInfinitePath

/-! Taylor map from a differential ring with a possibly non-injective center.
The field-valued version is in the Ivrii formalization. -/
@[expose] public section
noncomputable section
open MvPowerSeries Ivrii.Formal.Expansion
namespace Weyl.Jet.ChartTaylor

variable {σ L : Type} [CommRing L] [Algebra ℚ L]
def commuting (D : σ → Derivation ℚ L L) : Prop :=
  ∀ i j z, D i (D j z) = D j (D i z)

variable (D : σ → Derivation ℚ L L)

def iter : List σ → L → L
  | [], x => x
  | i :: l, x => iter l (D i x)

theorem iter_perm (hc : commuting D) {l k : List σ} (h : l.Perm k) (x : L) :
    iter D l x = iter D k x := by
  induction h generalizing x with
  | nil => rfl
  | cons i _ ih => exact ih (D i x)
  | swap i j l => simp only [iter,hc i j]
  | trans _ _ ih ik => exact (ih x).trans (ik x)

variable [Fintype σ]

variable {K : Type} [_root_.Field K]

variable (f : L →+* K)

def expansion (x : L) : MvPowerSeries σ K :=
  fun d => f (iter D d.toMultiset.toList x) / weight K d

theorem series_coeff (x : L) (d : σ →₀ ℕ) :
    coeff d (expansion D f x) = f (iter D d.toMultiset.toList x) / weight K d := rfl

theorem center (x : L) : constantCoeff (expansion D f x) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply,series_coeff]
  simp [iter,weight]

theorem derivative [CharZero K] (hc : commuting D) (x : L) (j : σ) :
    pderiv j (expansion D f x) = expansion D f (D j x) := by
  ext d
  have he : (d + Finsupp.single j 1).toMultiset.toList.Perm (j :: d.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,Finsupp.toMultiset_add,
      Finsupp.toMultiset_single,one_nsmul,← Multiset.cons_coe,Multiset.coe_toList,
      add_comm,Multiset.singleton_add]
  rw [coeff_pderiv,series_coeff,series_coeff,iter_perm D hc he,iter,weight_succ]
  have hpos : (d j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d j)
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ hpos]

end Weyl.Jet.ChartTaylor
