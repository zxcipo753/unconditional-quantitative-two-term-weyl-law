module
public import TwoTermWeylLawLean.R9Ivrii.TaylorAgree
public import TwoTermWeylLawLean.R9Ivrii.EulerDegree

/-! ## Taylor expansion of a differential field at a field embedding

The construction works over any field of characteristic zero. All
coordinate-wise derivatives commute and the constant term is prescribed. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal.Expansion

variable {σ L : Type} [Field L] (D : σ → Derivation ℤ L L)

def iter : List σ → L → L
  | [], x => x
  | i :: l, x => iter l (D i x)

theorem iter_perm (hc : CommuteFamily D D) {l k : List σ} (h : l.Perm k) (x : L) :
    iter D l x = iter D k x := by
  induction h generalizing x with
  | nil => rfl
  | cons i _ ih => exact ih (D i x)
  | swap i j l => simp only [iter,hc i j]
  | trans _ _ ih ik => exact (ih x).trans (ik x)

variable [Fintype σ]

def weight (K : Type) [Field K] (d : σ →₀ ℕ) : K := ∏ i, ((d i).factorial : K)

variable {K : Type} [Field K]

theorem weight_ne [CharZero K] (d : σ →₀ ℕ) : weight K d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem weight_succ (d : σ →₀ ℕ) (j : σ) :
    weight K (d + Finsupp.single j 1) = weight K d * (d j + 1 : K) := by
  classical
  unfold weight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ (fun i => ((d i).factorial : K)) (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j, (((d + Finsupp.single j 1 : σ →₀ ℕ) i).factorial : K)) =
      ∏ i ∈ Finset.univ.erase j, ((d i).factorial : K) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [_root_.add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1,add_zero]
  rw [he,_root_.add_apply,Finsupp.single_eq_same,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,mul_comm ((d j : K) + 1),mul_assoc]

variable (f : L →+* K)

def series (x : L) : MvPowerSeries σ K :=
  fun d => f (iter D d.toMultiset.toList x) / weight K d

theorem series_coeff (x : L) (d : σ →₀ ℕ) :
    coeff d (series D f x) = f (iter D d.toMultiset.toList x) / weight K d := rfl

theorem center (x : L) : constantCoeff (series D f x) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply,series_coeff]
  simp [iter,weight]

theorem derivative [CharZero K] (hc : CommuteFamily D D) (x : L) (j : σ) :
    pderiv j (series D f x) = series D f (D j x) := by
  ext d
  have he : (d + Finsupp.single j 1).toMultiset.toList.Perm (j :: d.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,Finsupp.toMultiset_add,
      Finsupp.toMultiset_single,one_nsmul,← Multiset.cons_coe,Multiset.coe_toList,
      add_comm,Multiset.singleton_add]
  rw [coeff_pderiv,series_coeff,series_coeff,iter_perm D hc he,iter,weight_succ]
  have hpos : (d j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d j)
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ hpos]

end Ivrii.Formal.Expansion
