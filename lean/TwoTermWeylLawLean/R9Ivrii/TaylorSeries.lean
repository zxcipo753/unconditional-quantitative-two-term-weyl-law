module
public import TwoTermWeylLawLean.R9Ivrii.SeriesChain
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Positivity

/-! ## Taylor series in arbitrary fixed directions

These are algebraic multivariate series of smooth germs. The directions
need not form a basis. Mixed partials are independent of their ordering
by the symmetry of the second derivative applied to the appropriate germ. -/

@[expose] public section
noncomputable section
open Filter MvPowerSeries
open scoped Topology ContDiff
namespace Ivrii

variable {σ Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {f g : Z → ℝ} {v : σ → Z}

def dirDiff (v : Z) (f : Z → ℝ) (x : Z) : ℝ := fderiv ℝ f x v

theorem dirDiff_smooth (hf : ContDiffAt ℝ ∞ f x) (a : Z) :
    ContDiffAt ℝ ∞ (dirDiff a f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dirDiff_congr (he : f =ᶠ[𝓝 x] g) (a : Z) :
    dirDiff a f =ᶠ[𝓝 x] dirDiff a g := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  exact congrArg (fun L : Z →L[ℝ] ℝ => L a) (Filter.EventuallyEq.fderiv_eq hy)

theorem dirDiff_second (hf : ContDiffAt ℝ 2 f x) (a b : Z) :
    dirDiff b (dirDiff a f) x = fderiv ℝ (fderiv ℝ f) x b a := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold dirDiff
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).fderiv]
  simp

theorem dirDiff_comm (hf : ContDiffAt ℝ ∞ f x) (a b : Z) :
    dirDiff b (dirDiff a f) =ᶠ[𝓝 x] dirDiff a (dirDiff b f) := by
  filter_upwards [(hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
  rw [dirDiff_second hy,dirDiff_second hy,hy.isSymmSndFDerivAt (by simp) b a]

def mixed (v : σ → Z) : List σ → (Z → ℝ) → Z → ℝ
  | [], f => f
  | i :: l, f => mixed v l (dirDiff (v i) f)

theorem mixed_congr (he : f =ᶠ[𝓝 x] g) (v : σ → Z) (l : List σ) :
    mixed v l f =ᶠ[𝓝 x] mixed v l g := by
  induction l generalizing f g with
  | nil => exact he
  | cons i l ih => exact ih (dirDiff_congr he (v i))

theorem mixed_perm {l k : List σ} (hl : l.Perm k) (hf : ContDiffAt ℝ ∞ f x) :
    mixed v l f x = mixed v k f x := by
  induction hl generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (dirDiff_smooth hf (v i))
  | swap i j l => exact (mixed_congr (dirDiff_comm hf (v j) (v i)) v l).self_of_nhds
  | trans _ _ ih ik => exact (ih hf).trans (ik hf)

variable [Fintype σ]

def multiFact (d : σ →₀ ℕ) : ℝ := ∏ i, ((d i).factorial : ℝ)

theorem multiFact_pos (d : σ →₀ ℕ) : 0 < multiFact d :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem multiFact_succ (d : σ →₀ ℕ) (j : σ) :
    multiFact (d + Finsupp.single j 1) = multiFact d * (d j + 1 : ℝ) := by
  classical
  unfold multiFact
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ (fun i => ((d i).factorial : ℝ)) (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j, (((d + Finsupp.single j 1 : σ →₀ ℕ) i).factorial : ℝ)) =
      ∏ i ∈ Finset.univ.erase j, ((d i).factorial : ℝ) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [_root_.add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1,add_zero]
  rw [he,_root_.add_apply,Finsupp.single_eq_same,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,mul_comm ((d j : ℝ) + 1),mul_assoc]

def taylorAt (v : σ → Z) (x : Z) (f : Z → ℝ) : MvPowerSeries σ ℝ :=
  fun d => mixed v d.toMultiset.toList f x / multiFact d

theorem taylorAt_coeff (v : σ → Z) (x : Z) (f : Z → ℝ) (d : σ →₀ ℕ) :
    coeff d (taylorAt v x f) = mixed v d.toMultiset.toList f x / multiFact d := rfl

theorem taylorAt_center (v : σ → Z) (x : Z) (f : Z → ℝ) :
    constantCoeff (taylorAt v x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply,taylorAt_coeff]
  simp [mixed,multiFact]

theorem taylorAt_congr (v : σ → Z) (he : f =ᶠ[𝓝 x] g) :
    taylorAt v x f = taylorAt v x g := by
  ext d
  rw [taylorAt_coeff,taylorAt_coeff,(mixed_congr he v d.toMultiset.toList).self_of_nhds]

theorem taylorAt_partial (v : σ → Z) (hf : ContDiffAt ℝ ∞ f x) (j : σ) :
    pderiv j (taylorAt v x f) = taylorAt v x (dirDiff (v j) f) := by
  ext d
  have he : (d + Finsupp.single j 1).toMultiset.toList.Perm (j :: d.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,Finsupp.toMultiset_add,
      Finsupp.toMultiset_single,one_nsmul,← Multiset.cons_coe,Multiset.coe_toList,
      add_comm,Multiset.singleton_add]
  rw [coeff_pderiv,taylorAt_coeff,taylorAt_coeff,mixed_perm he hf,mixed,multiFact_succ]
  have hpos : (d j : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ hpos]

end Ivrii
