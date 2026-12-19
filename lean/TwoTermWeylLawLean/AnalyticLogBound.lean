module

public import TwoTermWeylLawLean.SublevelSlicing
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Analytic

open Slicing

/-! ## Section 15.3: Logarithmic integral bound on real balls (`thm:log`) -/

/-- Extended nonnegative logarithm `log (1 / |y|)` taking value `∞` at `y = 0`. -/
def negLog (y : ℝ) : ℝ≥0∞ :=
  if y = 0 then ⊤ else ENNReal.ofReal (Real.log |y|⁻¹)

theorem measurable_negLog : Measurable negLog := by
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_log.comp (measurable_inv.comp continuous_abs.measurable))

theorem ofReal_le_negLog_iff {y v : ℝ} (hy : |y| ≤ 1) :
    ENNReal.ofReal v ≤ negLog y ↔ |y| ≤ Real.exp (-v) := by
  by_cases hy0 : y = 0
  · subst hy0; simp [negLog,Real.exp_nonneg]
  · simp only [negLog,hy0,↓reduceIte]
    have habs_pos : 0 < |y| := abs_pos.mpr hy0
    have hinv_ge1 : 1 ≤ |y|⁻¹ := one_le_inv₀ habs_pos |>.mpr hy
    have hlog_nn : 0 ≤ Real.log |y|⁻¹ := Real.log_nonneg hinv_ge1
    rw [ENNReal.ofReal_le_ofReal_iff hlog_nn,Real.log_inv,le_neg,
      ← Real.exp_le_exp,Real.exp_log habs_pos]

theorem negLog_le_ofReal_iff {y H : ℝ} (hH : 0 ≤ H) (hy : |y| ≤ 1) :
    negLog y ≤ ENNReal.ofReal H ↔ Real.exp (-H) ≤ |y| := by
  by_cases hy0 : y = 0
  · subst hy0
    simp only [negLog,↓reduceIte,abs_zero,top_le_iff,ENNReal.ofReal_ne_top,false_iff,not_le]
    exact Real.exp_pos _
  · simp only [negLog,hy0,↓reduceIte]
    have habs_pos : 0 < |y| := abs_pos.mpr hy0
    rw [ENNReal.ofReal_le_ofReal_iff hH,Real.log_inv,neg_le,
      ← Real.exp_le_exp,Real.exp_log habs_pos]

/-- Sorted `δ`-separated nodes have pairwise separation at least `|j - i| * δ`. -/
private lemma strictMono_sep_mul {k : ℕ} {t : Fin k → ℝ} {δ : ℝ}
    (ht : StrictMono t) (hsep : ∀ i j : Fin k, i ≠ j → δ ≤ |t i - t j|) :
    ∀ {i j : Fin k}, i ≤ j → ((j.val - i.val : ℕ) : ℝ) * δ ≤ t j - t i := by
  intro i j hij
  have haux : ∀ n : ℕ, ∀ (a b : Fin k), b.val = a.val + n → (n : ℝ) * δ ≤ t b - t a := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      have hba : b = a := Fin.ext (by omega)
      subst hba; simp
    | succ n ih =>
      intro a b hab
      let b' : Fin k := ⟨a.val + n,by omega⟩
      have hb'lt : b' < b := by show a.val + n < b.val; omega
      have h1 := ih a b' rfl
      have h2 : δ ≤ t b - t b' := by
        have hlt : t b' < t b := ht hb'lt
        have hs := hsep b b' hb'lt.ne'
        rwa [abs_of_pos (sub_pos.mpr hlt)] at hs
      push_cast; linarith
  exact haux (j.val - i.val) i j (by omega)

private lemma prod_Icc_eq_factorial (n : ℕ) : ∏ k ∈ Finset.Icc 1 n, k = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdisj : n + 1 ∉ Finset.Icc 1 n := by simp
    have heq : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    rw [heq,Finset.prod_insert hdisj,ih,Nat.factorial_succ]

/-- Product of distances from a sorted node `t i` to the other nodes. -/
private lemma prod_sep_lower {k : ℕ} {t : Fin k → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ht : StrictMono t) (hsep : ∀ i j : Fin k, i ≠ j → δ ≤ |t i - t j|) (i : Fin k) :
    (i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ) * δ ^ (k - 1) ≤
      ∏ m ∈ Finset.univ.erase i, |t i - t m| := by
  let L : Finset (Fin k) := Finset.univ.filter fun m => m < i
  let R : Finset (Fin k) := Finset.univ.filter fun m => i < m
  have hdisj : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 => (h1.trans h2).false
  have hunion : Finset.univ.erase i = L ∪ R := by
    ext m
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,L,R,Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  rw [hunion,Finset.prod_union hdisj]
  have hL : (i.val.factorial : ℝ) * δ ^ i.val ≤ ∏ m ∈ L, |t i - t m| := by
    have hstep : ∀ m ∈ L, ((i.val - m.val : ℕ) : ℝ) * δ ≤ |t i - t m| := fun m hm => by
      have hlt : m < i := (Finset.mem_filter.mp hm).2
      rw [abs_of_pos (sub_pos.mpr (ht hlt))]
      exact strictMono_sep_mul ht hsep hlt.le
    have hprod_ge : ∏ m ∈ L, (((i.val - m.val : ℕ) : ℝ) * δ) ≤ ∏ m ∈ L, |t i - t m| :=
      Finset.prod_le_prod₀ (fun m _ => by positivity) (fun m hm => hstep m hm)
    refine le_trans ?_ hprod_ge
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    have hcardL : L.card = i.val := by
      have hbij : L.card = (Finset.range i.val).card := by
        refine Finset.card_bij (fun m _ => m.val) (fun m hm => ?_) (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => ⟨⟨a,by have := Finset.mem_range.mp ha; omega⟩,?_,rfl⟩)
        · exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_range.mp ha⟩
      rwa [Finset.card_range] at hbij
    rw [hcardL]
    have hfacL : ∏ m ∈ L, ((i.val - m.val : ℕ) : ℝ) = (i.val.factorial : ℝ) := by
      have hnat : ∏ m ∈ L, (i.val - m.val) = i.val.factorial := by
        rw [← prod_Icc_eq_factorial]
        refine Finset.prod_bij (fun m _ => i.val - m.val) (fun m hm => ?_) (fun a ha b hb h => ?_)
          (fun a ha => ?_) (fun _ _ => rfl)
        · have hlt : m.val < i.val := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        · have ha' : a.val < i.val := (Finset.mem_filter.mp ha).2
          have hb' : b.val < i.val := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
        · have ha' := Finset.mem_Icc.mp ha
          refine ⟨⟨i.val - a,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by show i.val - a < i.val; omega⟩,by dsimp only; omega⟩
      exact_mod_cast hnat
    rw [hfacL]
  have hR : ((k - 1 - i.val).factorial : ℝ) * δ ^ (k - 1 - i.val) ≤ ∏ m ∈ R, |t i - t m| := by
    have hstep : ∀ m ∈ R, ((m.val - i.val : ℕ) : ℝ) * δ ≤ |t i - t m| := fun m hm => by
      have hlt : i < m := (Finset.mem_filter.mp hm).2
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (ht hlt))]
      exact strictMono_sep_mul ht hsep hlt.le
    have hprod_ge : ∏ m ∈ R, (((m.val - i.val : ℕ) : ℝ) * δ) ≤ ∏ m ∈ R, |t i - t m| :=
      Finset.prod_le_prod₀ (fun m _ => by positivity) (fun m hm => hstep m hm)
    refine le_trans ?_ hprod_ge
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    have hcardR : R.card = k - 1 - i.val := by
      have hbij : R.card = (Finset.Icc 1 (k - 1 - i.val)).card := by
        refine Finset.card_bij (fun m _ => m.val - i.val) (fun m hm => ?_) (fun a ha b hb h => ?_)
          (fun a ha => ?_)
        · have hlt : i.val < m.val := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        · have ha' : i.val < a.val := (Finset.mem_filter.mp ha).2
          have hb' : i.val < b.val := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
        · have ha' := Finset.mem_Icc.mp ha
          refine ⟨⟨i.val + a,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by show i.val < i.val + a; omega⟩,by dsimp only; omega⟩
      rw [hbij,Nat.card_Icc]; omega
    rw [hcardR]
    have hfacR : ∏ m ∈ R, ((m.val - i.val : ℕ) : ℝ) = ((k - 1 - i.val).factorial : ℝ) := by
      have hnat : ∏ m ∈ R, (m.val - i.val) = (k - 1 - i.val).factorial := by
        rw [← prod_Icc_eq_factorial]
        refine Finset.prod_bij (fun m _ => m.val - i.val) (fun m hm => ?_) (fun a ha b hb h => ?_)
          (fun a ha => ?_) (fun _ _ => rfl)
        · have hlt : i.val < m.val := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        · have ha' : i.val < a.val := (Finset.mem_filter.mp ha).2
          have hb' : i.val < b.val := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
        · have ha' := Finset.mem_Icc.mp ha
          refine ⟨⟨i.val + a,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by show i.val < i.val + a; omega⟩,by dsimp only; omega⟩
      exact_mod_cast hnat
    rw [hfacR]
  have hmul := mul_le_mul hL hR (by positivity) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hexp : i.val + (k - 1 - i.val) = k - 1 := by omega
  have hlhs : (i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ) * δ ^ (k - 1) =
      ((i.val.factorial : ℝ) * δ ^ i.val) * (((k - 1 - i.val).factorial : ℝ) * δ ^ (k - 1 - i.val)) := by
    have hpow : δ ^ (k - 1) = δ ^ i.val * δ ^ (k - 1 - i.val) := by
      rw [← pow_add,hexp]
    rw [hpow]; ring
  exact hlhs.symm ▸ hmul

/-- Explicit Lagrange-sum bound `(64 / l) ^ (k - 1)` for `k ≥ 2` nodes separated by `l / (4 k)`. -/
private lemma lagrange_sum_le {k : ℕ} (hk : 2 ≤ k) {t : Fin k → ℝ} {l : ℝ} (hl : 0 < l)
    (ht : StrictMono t) (hsep : ∀ i j : Fin k, i ≠ j → l / (4 * (k : ℝ)) ≤ |t i - t j|) :
    ∑ i : Fin k, (∏ m ∈ Finset.univ.erase i, |t i - t m|)⁻¹ ≤ (64 / l) ^ (k - 1) := by
  let δ : ℝ := l / (4 * (k : ℝ))
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hterm : ∀ i : Fin k,
      (∏ m ∈ Finset.univ.erase i, |t i - t m|)⁻¹ ≤
        ((i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ))⁻¹ * (δ ^ (k - 1))⁻¹ := fun i => by
    have h1 := prod_sep_lower hδ ht hsep i
    have hpos : 0 < (i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ) * δ ^ (k - 1) := by
      have hf1 : (0 : ℝ) < i.val.factorial := by exact_mod_cast Nat.factorial_pos _
      have hf2 : (0 : ℝ) < (k - 1 - i.val).factorial := by exact_mod_cast Nat.factorial_pos _
      positivity
    exact (inv_anti₀ hpos h1).trans_eq (mul_inv _ _)
  have hsum_choose : ∑ i : Fin k, ((i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ))⁻¹ =
      (2 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [eq_div_iff hfac_pos.ne',Finset.sum_mul]
    have h1 : ∀ i : Fin k, ((i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ))⁻¹ * ((k - 1).factorial : ℝ) =
        (((k - 1).choose i.val : ℕ) : ℝ) := fun i => by
      have hc : (k - 1).choose i.val * i.val.factorial * (k - 1 - i.val).factorial = (k - 1).factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      have hcR : (((k - 1).choose i.val : ℕ) : ℝ) * ((i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ)) =
          ((k - 1).factorial : ℝ) := by
        have : (((k - 1).choose i.val * i.val.factorial * (k - 1 - i.val).factorial : ℕ) : ℝ) =
            ((k - 1).factorial : ℝ) := by exact_mod_cast hc
        push_cast at this; linarith
      have hne : (i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ) ≠ 0 := by
        have hf1 : (0 : ℝ) < i.val.factorial := by exact_mod_cast Nat.factorial_pos _
        have hf2 : (0 : ℝ) < (k - 1 - i.val).factorial := by exact_mod_cast Nat.factorial_pos _
        positivity
      rw [← hcR,mul_comm (((k - 1).choose i.val : ℕ) : ℝ),inv_mul_cancel_left₀ hne]
    simp_rw [h1]
    have hrange : ∑ i : Fin k, (((k - 1).choose i.val : ℕ) : ℝ) =
        ∑ r ∈ Finset.range ((k - 1) + 1), (((k - 1).choose r : ℕ) : ℝ) := by
      have hk' : (k - 1) + 1 = k := by omega
      rw [hk',← Fin.sum_univ_eq_sum_range]
    rw [hrange]
    have hnat := Nat.sum_range_choose (k - 1)
    exact_mod_cast hnat
  have hpow_exp : (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) k
    have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (f := fun j => (k : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) hmem).trans hsum
  have hexp_pow : Real.exp (k : ℝ) ≤ (Real.exp 2) ^ (k - 1) := by
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have : k ≤ 2 * (k - 1) := by omega
    have h1 : (k : ℝ) ≤ ((2 * (k - 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h1; linarith
  have h8e2 : 8 * Real.exp 2 ≤ 64 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  calc ∑ i : Fin k, (∏ m ∈ Finset.univ.erase i, |t i - t m|)⁻¹
      ≤ ∑ i : Fin k, ((i.val.factorial : ℝ) * ((k - 1 - i.val).factorial : ℝ))⁻¹ * (δ ^ (k - 1))⁻¹ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ((2 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (δ ^ (k - 1))⁻¹ := by
        rw [← Finset.sum_mul,hsum_choose]
    _ = (8 / l) ^ (k - 1) * ((k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
        dsimp only [δ]
        rw [div_pow,inv_div,mul_pow,div_pow]
        have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hl_ne : l ^ (k - 1) ≠ 0 := by positivity
        have h8 : (8 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (k - 1) := by
          rw [← mul_pow]; norm_num
        rw [h8]; field_simp [hfac_ne,hl_ne]
    _ ≤ (8 / l) ^ (k - 1) * (Real.exp 2) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (hpow_exp.trans hexp_pow) (by positivity)
    _ = (8 * Real.exp 2 / l) ^ (k - 1) := by rw [← mul_pow]; congr 1; ring
    _ ≤ (64 / l) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h8e2 hl.le) _

private lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    ∀ n : ℕ, AnalyticAt ℂ (iteratedDeriv n f) z := by
  intro n
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- Real iterated derivative along `ℝ ↪ ℂ` matches real part of complex iterated derivative. -/
private lemma iteratedDeriv_re_ofReal {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) :
    ∀ n : ℕ, ∀ t ∈ Ioo (-R) R,
      iteratedDeriv n (fun s : ℝ => (f s).re) t = (iteratedDeriv n f (t : ℂ)).re := by
  have han : AnalyticOnNhd ℂ f (ball 0 R) := hf.analyticOnNhd isOpen_ball
  intro n
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hmem : (t : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
      exact abs_lt.mpr ht
    have hnhds : Ioo (-R) R ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hcongr : iteratedDeriv n (fun s : ℝ => (f s).re) =ᶠ[𝓝 t]
        fun s : ℝ => (iteratedDeriv n f (s : ℂ)).re :=
      Filter.eventually_of_mem hnhds fun s hs => ih s hs
    have hdn_diff : DifferentiableAt ℂ (iteratedDeriv n f) (t : ℂ) :=
      (analyticAt_iteratedDeriv (han (t : ℂ) hmem) n).differentiableAt
    have hcomp : HasDerivAt (fun s : ℝ => iteratedDeriv n f (s : ℂ))
        (iteratedDeriv (n + 1) f (t : ℂ)) t := by
      rw [iteratedDeriv_succ]
      exact hdn_diff.hasDerivAt.comp_ofReal
    have hre : HasDerivAt (fun s : ℝ => (iteratedDeriv n f (s : ℂ)).re)
        (iteratedDeriv (n + 1) f (t : ℂ)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    rw [iteratedDeriv_succ,hcongr.deriv_eq,hre.deriv]

/-- 1D real sublevel measure bound for a function extending holomorphically to `ball 0 6`. -/
theorem analytic_1d_sublevel {f : ℂ → ℂ} {H : ℝ} (hH : 1 ≤ H)
    (hf : DifferentiableOn ℂ f (ball 0 6))
    (hf_real : ∀ t ∈ Icc (0 : ℝ) 1, (f t).im = 0)
    (hf_bd : ∀ z ∈ ball (0 : ℂ) 6, ‖f z‖ ≤ 1)
    (hf0 : Real.exp (-H) ≤ ‖f 0‖)
    {v : ℝ} (hv : 2 * H ≤ v) :
    volume {t : ℝ | t ∈ Icc 0 1 ∧ ‖f t‖ ≤ Real.exp (-v)} ≤
      ENNReal.ofReal (128 * Real.exp (-v / (12 * H))) := by
  let g : ℝ → ℝ := fun t => (f t).re
  let S : Set ℝ := {t : ℝ | t ∈ Ioc 0 1 ∧ |g t| ≤ Real.exp (-v)}
  have hS_ae : volume {t : ℝ | t ∈ Icc 0 1 ∧ ‖f t‖ ≤ Real.exp (-v)} ≤ volume S := by
    have hsub : {t : ℝ | t ∈ Icc 0 1 ∧ ‖f t‖ ≤ Real.exp (-v)} ⊆ {0} ∪ S := by
      intro t ⟨ht,hft⟩
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · right
        refine ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩,?_⟩
        have hre_eq : |g t| = ‖f t‖ := by
          have him := hf_real t ht
          have hfeq : f t = (g t : ℂ) := Complex.ext rfl (by simp [him])
          rw [hfeq,Complex.norm_real,Real.norm_eq_abs]
        rwa [hre_eq]
    calc volume {t : ℝ | t ∈ Icc 0 1 ∧ ‖f t‖ ≤ Real.exp (-v)}
        ≤ volume ({0} ∪ S) := measure_mono hsub
      _ ≤ volume ({0} : Set ℝ) + volume S := measure_union_le _ _
      _ = volume S := by simp
  refine hS_ae.trans ?_
  have hS_sub : S ⊆ Icc 0 1 := fun _ ht => ⟨ht.1.1.le,ht.1.2⟩
  have hS_lt_top : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hS_sub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  let l : ℝ := (volume S).toReal
  have hl_nn : 0 ≤ l := ENNReal.toReal_nonneg
  have hvol_eq : volume S = ENNReal.ofReal l := (ENNReal.ofReal_toReal hS_lt_top.ne).symm
  rw [hvol_eq]
  apply ENNReal.ofReal_le_ofReal
  by_cases hl0 : l ≤ 0
  · exact hl0.trans (by positivity)
  have hl : 0 < l := lt_of_not_ge hl0
  let k : ℕ := Nat.ceil (3 * (H + 1))
  have hk_ge6 : 6 ≤ k := by
    have h1 : (6 : ℝ) ≤ 3 * (H + 1) := by linarith
    have h2 : (6 : ℝ) ≤ (k : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hk_ge2 : 2 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hS_lt : ENNReal.ofReal (l / 2) < volume S := by
    rw [hvol_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hl).mpr (by linarith)
  obtain ⟨t0,ht0_strict,ht0_mem,ht0_sep⟩ := exists_separated_points (k - 1) (by linarith : 0 < l / 2) hS_lt
  have hkm1_add : (k - 1) + 1 = k := by omega
  let t : Fin k → ℝ := fun i => t0 ⟨i.val,by omega⟩
  have ht_strict : StrictMono t := fun i j hij => ht0_strict (show (⟨i.val,by omega⟩ : Fin ((k - 1) + 1)) < ⟨j.val,by omega⟩ from hij)
  have ht_mem : ∀ i : Fin k, t i ∈ S := fun i => ht0_mem ⟨i.val,by omega⟩
  have ht_sep : ∀ i j : Fin k, i ≠ j → l / (4 * (k : ℝ)) ≤ |t i - t j| := fun i j hij => by
    have hne : (⟨i.val,by omega⟩ : Fin ((k - 1) + 1)) ≠ ⟨j.val,by omega⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
    have h1 := ht0_sep _ _ hne
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hkm1_add
    rw [hcast] at h1
    have heq : (l / 2) / (2 * (k : ℝ)) = l / (4 * (k : ℝ)) := by ring
    linarith
  -- Apply `divided_diff_mvt` to `s = Fin.cons 0 t` (`k + 1` points)
  let s : Fin (k + 1) → ℝ := Fin.cons 0 t
  have hs_strict : StrictMono s := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact (lt_irrefl _ hab).elim
      | succ j => exact (ht_mem j).1.1
    | succ i =>
      cases b using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hab).elim
      | succ j => exact ht_strict (Fin.succ_lt_succ_iff.mp hab)
  have hs_last : s (Fin.last k) ≤ 1 := by
    have hfeq : Fin.last k = (⟨k - 1,by omega⟩ : Fin k).succ := Fin.ext (by simp [Fin.last]; omega)
    rw [hfeq]
    exact (ht_mem ⟨k - 1,by omega⟩).1.2
  have hg_smooth : ContDiffOn ℝ ∞ g (Icc (s 0) (s (Fin.last k))) := by
    have hsub6 : Icc (s 0) (s (Fin.last k)) ⊆ Ioo (-6 : ℝ) 6 := by
      intro x hx
      have h0 : s 0 = 0 := rfl
      rw [h0] at hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have han : AnalyticOnNhd ℂ f (ball 0 6) := hf.analyticOnNhd isOpen_ball
    intro x hx
    have hx6 := hsub6 hx
    have hmem : (x : ℂ) ∈ ball (0 : ℂ) 6 := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]; exact abs_lt.mpr hx6
    have hf_cd : ContDiffAt ℂ ∞ f (x : ℂ) := (han (x : ℂ) hmem).contDiffAt
    have hf_cdR : ContDiffAt ℝ ∞ f (x : ℂ) := hf_cd.restrict_scalars ℝ
    exact ((Complex.reCLM.contDiff.contDiffAt.comp (x : ℂ) hf_cdR).comp x
      Complex.ofRealCLM.contDiff.contDiffAt).contDiffWithinAt
  obtain ⟨θ,hθ_mem,hmvt⟩ := divided_diff_mvt (n := k) (by omega)
    (hg_smooth.of_le (by simp)) hs_strict
    (fun i => ⟨hs_strict.monotone (Fin.zero_le i),hs_strict.monotone (Fin.le_last i)⟩)
  have hθ_01 : θ ∈ Icc (0 : ℝ) 1 := by
    have h0 : s 0 = 0 := rfl
    rw [h0] at hθ_mem
    exact ⟨hθ_mem.1.le,hθ_mem.2.le.trans hs_last⟩
  -- Cauchy bound: `|iteratedDeriv k g θ| / k! ≤ 3 ^ (-k)`
  have hcauchy : |iteratedDeriv k g θ| / (k.factorial : ℝ) ≤ (3 : ℝ)⁻¹ ^ k := by
    have hre : iteratedDeriv k g θ = (iteratedDeriv k f (θ : ℂ)).re :=
      iteratedDeriv_re_ofReal hf k θ ⟨by linarith [hθ_01.1],by linarith [hθ_01.2]⟩
    have hball_sub : closedBall (θ : ℂ) 3 ⊆ ball (0 : ℂ) 6 := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have hθn : ‖(θ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hθ_01.1]; exact hθ_01.2
      have htri : ‖z‖ ≤ ‖z - (θ : ℂ)‖ + ‖(θ : ℂ)‖ := by
        simpa [add_comm] using norm_add_le (z - (θ : ℂ)) (θ : ℂ)
      linarith
    have hdiff_c : DiffContOnCl ℂ f (ball (θ : ℂ) 3) := by
      have h1 : DifferentiableOn ℂ f (closedBall (θ : ℂ) 3) := hf.mono hball_sub
      exact ⟨h1.mono ball_subset_closedBall,
        (closure_ball (θ : ℂ) (by norm_num : (3 : ℝ) ≠ 0)).symm ▸ h1.continuousOn⟩
    have hbd_sph : ∀ z ∈ sphere (θ : ℂ) 3, ‖f z‖ ≤ 1 := fun z hz =>
      hf_bd z (hball_sub (sphere_subset_closedBall hz))
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num : (0 : ℝ) < 3)
      hdiff_c hbd_sph
    have habs_le : |iteratedDeriv k g θ| ≤ (k.factorial : ℝ) / (3 : ℝ) ^ k := by
      rw [hre]
      exact (Complex.abs_re_le_norm _).trans (by simpa using hc)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hfac_pos]
    calc |iteratedDeriv k g θ| ≤ (k.factorial : ℝ) / (3 : ℝ) ^ k := habs_le
      _ = (3 : ℝ)⁻¹ ^ k * (k.factorial : ℝ) := by rw [inv_pow,div_eq_inv_mul]
  -- Extract `|g 0|` from `hmvt` by multiplying by `P = ∏ i : Fin k, (-t i)`
  let P : ℝ := ∏ i : Fin k, (-t i)
  have hP_abs : |P| ≤ 1 := by
    dsimp only [P]; rw [Finset.abs_prod]
    calc ∏ x : Fin k, |-t x| ≤ ∏ _x : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
            rw [abs_neg,abs_of_pos (ht_mem i).1.1]; exact (ht_mem i).1.2
      _ = 1 := Finset.prod_const_one
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (ht_mem i).1.1.ne'
  have hprod0 : ∏ m ∈ Finset.univ.erase (0 : Fin (k + 1)), (s 0 - s m) = P := by
    dsimp only [P]
    refine Finset.prod_bij (fun i _ => i.pred (by intro h; exact (Finset.mem_erase.mp ‹_›).1 h))
      (fun _ _ => Finset.mem_univ _) (fun a ha b hb h => ?_) (fun j _ => ?_) (fun i hi => ?_)
    · exact Fin.pred_inj.mp h
    · exact ⟨j.succ,Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,Finset.mem_univ _⟩,Fin.pred_succ j⟩
    · have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hsu : s i = t (i.pred hi0) := by
        conv_lhs => rw [← Fin.succ_pred i hi0]
        rfl
      rw [hsu]; change 0 - _ = _; ring
  have hprod_succ : ∀ i : Fin k,
      ∏ m ∈ Finset.univ.erase i.succ, (s i.succ - s m) =
        t i * ∏ m ∈ Finset.univ.erase i, (t i - t m) := by
    intro i
    have h0mem : (0 : Fin (k + 1)) ∈ Finset.univ.erase i.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm,Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ h0mem]
    have h0eq : s i.succ - s 0 = t i := by change t i - 0 = t i; ring
    rw [h0eq]; congr 1
    refine Finset.prod_bij (fun m hm => m.pred (by
        have h1 := (Finset.mem_erase.mp hm).1; exact h1))
      (fun m hm => ?_) (fun a _ b _ h => Fin.pred_inj.mp h) (fun j hj => ?_) (fun m hm => ?_)
    · have h1 := (Finset.mem_erase.mp hm).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      refine Finset.mem_erase.mpr ⟨fun heq => h2 ?_,Finset.mem_univ _⟩
      rw [← Fin.succ_pred m h1,heq]
    · have hjne := (Finset.mem_erase.mp hj).1
      refine ⟨j.succ,Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
        Finset.mem_erase.mpr ⟨fun h => hjne (Fin.succ_injective _ h),Finset.mem_univ _⟩⟩,Fin.pred_succ j⟩
    · have h1 := (Finset.mem_erase.mp hm).1
      have hsm : s m = t (m.pred h1) := by
        conv_lhs => rw [← Fin.succ_pred m h1]
        rfl
      rw [hsm]; rfl
  have hsum_split : iteratedDeriv k g θ / (k.factorial : ℝ) =
      g 0 / P + ∑ i : Fin k, g (t i) / (t i * ∏ m ∈ Finset.univ.erase i, (t i - t m)) := by
    rw [hmvt,Fin.sum_univ_succ,hprod0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hprod_succ i]; rfl
  have hg0_eq : g 0 = P * (iteratedDeriv k g θ / (k.factorial : ℝ)) -
      ∑ i : Fin k, g (t i) * (P / t i) / ∏ m ∈ Finset.univ.erase i, (t i - t m) := by
    have hmul := congrArg (fun x => P * x) hsum_split
    rw [mul_add,mul_div_cancel₀ _ hP_ne,Finset.mul_sum] at hmul
    have hterm : ∀ i : Fin k, P * (g (t i) / (t i * ∏ m ∈ Finset.univ.erase i, (t i - t m))) =
        g (t i) * (P / t i) / ∏ m ∈ Finset.univ.erase i, (t i - t m) := fun i => by ring
    simp_rw [hterm] at hmul
    linarith
  have hPdiv_le : ∀ i : Fin k, |P / t i| ≤ 1 := fun i => by
    have h1 : P = (-t i) * ∏ m ∈ Finset.univ.erase i, (-t m) :=
      (Finset.mul_prod_erase Finset.univ (fun m => -t m) (Finset.mem_univ i)).symm
    have hti_ne : t i ≠ 0 := (ht_mem i).1.1.ne'
    have hdiv : P / t i = -(∏ m ∈ Finset.univ.erase i, (-t m)) := by
      rw [h1]; field_simp [hti_ne]
    rw [hdiv,abs_neg,Finset.abs_prod]
    calc ∏ x ∈ Finset.univ.erase i, |-t x| ≤ ∏ _x ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun m _ => by
            rw [abs_neg,abs_of_pos (ht_mem m).1.1]; exact (ht_mem m).1.2
      _ = 1 := Finset.prod_const_one
  have hg0_ge : Real.exp (-H) ≤ |g 0| := by
    have him0 : (f 0).im = 0 := hf_real 0 (left_mem_Icc.mpr zero_le_one)
    have hf0_eq : f 0 = (g 0 : ℂ) := Complex.ext rfl (by simp [him0])
    have hn0 : ‖f 0‖ = |g 0| := by rw [hf0_eq,Complex.norm_real,Real.norm_eq_abs]
    rwa [← hn0]
  have hg0_le : |g 0| ≤ (3 : ℝ)⁻¹ ^ k + Real.exp (-v) * (64 / l) ^ (k - 1) := by
    rw [hg0_eq]
    have h1 : |P * (iteratedDeriv k g θ / (k.factorial : ℝ)) -
        ∑ i : Fin k, g (t i) * (P / t i) / ∏ m ∈ Finset.univ.erase i, (t i - t m)| ≤
        |P * (iteratedDeriv k g θ / (k.factorial : ℝ))| +
        |∑ i : Fin k, g (t i) * (P / t i) / ∏ m ∈ Finset.univ.erase i, (t i - t m)| := abs_sub _ _
    have h2 : |P * (iteratedDeriv k g θ / (k.factorial : ℝ))| ≤ (3 : ℝ)⁻¹ ^ k := by
      rw [abs_mul,abs_div,abs_of_pos (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < k.factorial)]
      calc |P| * (|iteratedDeriv k g θ| / (k.factorial : ℝ))
          ≤ 1 * (3 : ℝ)⁻¹ ^ k := mul_le_mul hP_abs hcauchy (by positivity) zero_le_one
        _ = (3 : ℝ)⁻¹ ^ k := one_mul _
    have h3 : |∑ i : Fin k, g (t i) * (P / t i) / ∏ m ∈ Finset.univ.erase i, (t i - t m)| ≤
        Real.exp (-v) * (64 / l) ^ (k - 1) := by
      calc |∑ i : Fin k, g (t i) * (P / t i) / ∏ m ∈ Finset.univ.erase i, (t i - t m)|
          ≤ ∑ i : Fin k, |g (t i) * (P / t i) / ∏ m ∈ Finset.univ.erase i, (t i - t m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, Real.exp (-v) * (∏ m ∈ Finset.univ.erase i, |t i - t m|)⁻¹ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_div,abs_mul,Finset.abs_prod,div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc |g (t i)| * |P / t i| ≤ Real.exp (-v) * 1 :=
                  mul_le_mul (ht_mem i).2 (hPdiv_le i) (abs_nonneg _) (Real.exp_nonneg _)
              _ = Real.exp (-v) := mul_one _
        _ = Real.exp (-v) * ∑ i : Fin k, (∏ m ∈ Finset.univ.erase i, |t i - t m|)⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-v) * (64 / l) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left (lagrange_sum_le hk_ge2 hl ht_strict ht_sep) (Real.exp_nonneg _)
    linarith
  have h3k_le : (3 : ℝ)⁻¹ ^ k ≤ Real.exp (-H) / 2 := by
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h2e : (2 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
      have h2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have h3k_ge : 2 * Real.exp H ≤ (3 : ℝ) ^ k := by
      have hkH : H + 2 ≤ (k : ℝ) := by
        have h1 : 3 * (H + 1) ≤ (k : ℝ) := Nat.le_ceil _
        linarith
      calc 2 * Real.exp H ≤ Real.exp 2 * Real.exp H :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)
        _ = Real.exp (2 + H) := (Real.exp_add 2 H).symm
        _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1) ^ k := by rw [← Real.exp_natCast_mul,mul_one]
        _ ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) he3 k
    rw [inv_pow,le_div_iff₀ (by norm_num : (0 : ℝ) < 2),Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_right h3k_ge
      (mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k))
        (inv_nonneg.mpr (Real.exp_nonneg H)))
    have hne1 : (3 : ℝ) ^ k ≠ 0 := by positivity
    have hne2 : Real.exp H ≠ 0 := (Real.exp_pos H).ne'
    have hlhs : 2 * Real.exp H * (((3 : ℝ) ^ k)⁻¹ * (Real.exp H)⁻¹) = ((3 : ℝ) ^ k)⁻¹ * 2 := by
      field_simp [hne1,hne2]
    have hrhs : (3 : ℝ) ^ k * (((3 : ℝ) ^ k)⁻¹ * (Real.exp H)⁻¹) = (Real.exp H)⁻¹ := by
      field_simp [hne1,hne2]
    linarith
  have hmain : Real.exp (-H) / 2 ≤ Real.exp (-v) * (64 / l) ^ (k - 1) := by linarith
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ 6 * H := by
    have h1 : (k : ℝ) < 3 * (H + 1) + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ k by omega)
    linarith
  have hpow_l : l ^ (k - 1) ≤ (128 * Real.exp (-v / (12 * H))) ^ (k - 1) := by
    have h1 : l ^ (k - 1) ≤ 2 * Real.exp (H - v) * (64 : ℝ) ^ (k - 1) := by
      rw [div_pow] at hmain
      have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 * Real.exp H * l ^ (k - 1))
      have hneL : l ^ (k - 1) ≠ 0 := by positivity
      have hneE : Real.exp H ≠ 0 := (Real.exp_pos H).ne'
      have hlhs : 2 * Real.exp H * l ^ (k - 1) * (Real.exp (-H) / 2) = l ^ (k - 1) := by
        rw [Real.exp_neg]; field_simp [hneE]
      have hrhs : 2 * Real.exp H * l ^ (k - 1) * (Real.exp (-v) * ((64 : ℝ) ^ (k - 1) / l ^ (k - 1))) =
          2 * Real.exp (H - v) * (64 : ℝ) ^ (k - 1) := by
        rw [Real.exp_sub,Real.exp_neg]; field_simp [hneL,Real.exp_ne_zero v]
      linarith
    have h2 : 2 ≤ (2 : ℝ) ^ (k - 1) := le_self_pow₀ (by norm_num) (by omega)
    have h3 : Real.exp (H - v) ≤ (Real.exp (-v / (12 * H))) ^ (k - 1) := by
      rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have hv_nn : 0 ≤ v := by linarith
      have hdiv : ((k - 1 : ℕ) : ℝ) * (v / (12 * H)) ≤ v / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hkm1_le (by positivity : 0 ≤ v / (12 * H))
        have hsimp : 6 * H * (v / (12 * H)) = v / 2 := by field_simp [show H ≠ 0 by linarith]; ring
        linarith
      have hneg : ((k - 1 : ℕ) : ℝ) * (-v / (12 * H)) = -(((k - 1 : ℕ) : ℝ) * (v / (12 * H))) := by ring
      linarith
    calc l ^ (k - 1) ≤ 2 * Real.exp (H - v) * (64 : ℝ) ^ (k - 1) := h1
      _ ≤ (2 : ℝ) ^ (k - 1) * (Real.exp (-v / (12 * H))) ^ (k - 1) * (64 : ℝ) ^ (k - 1) := by gcongr
      _ = (128 * Real.exp (-v / (12 * H))) ^ (k - 1) := by
          rw [mul_pow,show (128 : ℝ) = 2 * 64 by norm_num,mul_pow]; ring
  exact le_of_pow_le_pow_left₀ (show k - 1 ≠ 0 by omega) (by positivity) hpow_l

/-- 1D logarithmic integral bound on `[0, 1]`. -/
theorem analytic_1d_log_lintegral {f : ℂ → ℂ} {H : ℝ} (hH : 1 ≤ H)
    (hf : DifferentiableOn ℂ f (ball 0 6))
    (hf_real : ∀ t ∈ Icc (0 : ℝ) 1, (f t).im = 0)
    (hf_bd : ∀ z ∈ ball (0 : ℂ) 6, ‖f z‖ ≤ 1)
    (hf0 : Real.exp (-H) ≤ ‖f 0‖) :
    ∫⁻ t in Icc (0 : ℝ) 1, negLog (f t).re ∂volume ≤ ENNReal.ofReal (1540 * H) := by
  have hg_cont : ContinuousOn (fun t : ℝ => (f t).re) (Icc 0 1) := by
    have hsub : (Complex.ofReal '' Icc (0 : ℝ) 1) ⊆ ball (0 : ℂ) 6 := by
      rintro _ ⟨t,ht,rfl⟩
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]; linarith [ht.2]
    exact Complex.continuous_re.comp_continuousOn
      (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => hsub ⟨t,ht,rfl⟩)
  have hm_neg : AEMeasurable (fun t : ℝ => negLog (f t).re) (volume.restrict (Icc 0 1)) :=
    measurable_negLog.comp_aemeasurable (hg_cont.aemeasurable measurableSet_Icc)
  rw [lintegral_eq_lintegral_measure_ofReal_le _ hm_neg]
  have hmeas_le : ∀ v : ℝ, 0 < v →
      (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re} ≤
        if v < 2 * H then 1 else ENNReal.ofReal (128 * Real.exp (-v / (12 * H))) := by
    intro v _
    rw [Measure.restrict_apply' measurableSet_Icc]
    split_ifs with hlt
    · calc volume ({t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re} ∩ Icc 0 1)
          ≤ volume (Icc (0 : ℝ) 1) := measure_mono inter_subset_right
        _ = 1 := by rw [Real.volume_Icc]; norm_num
    · have hv2 : 2 * H ≤ v := not_lt.mp hlt
      have hsub : {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re} ∩ Icc 0 1 ⊆
          {t : ℝ | t ∈ Icc 0 1 ∧ ‖f t‖ ≤ Real.exp (-v)} := by
        intro t ⟨hneg,ht⟩
        have him := hf_real t ht
        have hfeq : f t = ((f t).re : ℂ) := Complex.ext rfl (by simp [him])
        have hn_eq : ‖f t‖ = |(f t).re| := by conv_lhs => rw [hfeq]; rw [Complex.norm_real,Real.norm_eq_abs]
        have hmem6 : (t : ℂ) ∈ ball (0 : ℂ) 6 := by
          rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]; linarith [ht.2]
        have hle1 : |(f t).re| ≤ 1 := by rw [← hn_eq]; exact hf_bd _ hmem6
        exact ⟨ht,hn_eq.symm ▸ (ofReal_le_negLog_iff hle1).mp hneg⟩
      exact (measure_mono hsub).trans (analytic_1d_sublevel hH hf hf_real hf_bd hf0 hv2)
  have hsplit : Ioi (0 : ℝ) = Ioo 0 (2 * H) ∪ Ici (2 * H) := by
    ext v; simp only [mem_Ioi,mem_union,mem_Ioo,mem_Ici]; constructor
    · intro hv; by_cases h : v < 2 * H; exact Or.inl ⟨hv,h⟩; exact Or.inr (not_lt.mp h)
    · rintro (⟨hv,_⟩ | hv); exact hv; linarith
  have hlint1 : ∫⁻ v in Ioo (0 : ℝ) (2 * H),
      (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re} ≤
      ENNReal.ofReal (2 * H) := by
    calc ∫⁻ v in Ioo (0 : ℝ) (2 * H),
          (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re}
        ≤ ∫⁻ _v in Ioo (0 : ℝ) (2 * H), (1 : ℝ≥0∞) := by
          refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
          simpa [hv.2] using hmeas_le v hv.1
      _ = ENNReal.ofReal (2 * H) := by
          rw [setLIntegral_const,one_mul,Real.volume_Ioo,sub_zero]
  have hlint2 : ∫⁻ v in Ici (2 * H),
      (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re} ≤
      ENNReal.ofReal (1536 * H) := by
    calc ∫⁻ v in Ici (2 * H),
          (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re}
        ≤ ∫⁻ v in Ici (2 * H), ENNReal.ofReal (128 * Real.exp (-v / (12 * H))) := by
          refine setLIntegral_mono' measurableSet_Ici fun v hv => ?_
          have hvpos : 0 < v := by linarith [mem_Ici.mp hv]
          simpa [not_lt.mpr hv] using hmeas_le v hvpos
      _ ≤ ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (128 * Real.exp (-v / (12 * H))) :=
          lintegral_mono_set fun v hv => by change 0 < v; linarith [mem_Ici.mp hv]
      _ = ENNReal.ofReal (128 * (12 * H)) := by
          have ha : 0 < (12 * H)⁻¹ := by positivity
          have hint : IntegrableOn (fun v : ℝ => Real.exp (-(12 * H)⁻¹ * v)) (Ioi 0) volume :=
            integrableOn_exp_mul_Ioi (by linarith) 0
          have heq : (fun v : ℝ => ENNReal.ofReal (128 * Real.exp (-v / (12 * H)))) =
              fun v : ℝ => ENNReal.ofReal 128 * ENNReal.ofReal (Real.exp (-(12 * H)⁻¹ * v)) := by
            funext v
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 2; ring
          rw [heq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Real.exp_nonneg _),
            integral_exp_mul_Ioi (by linarith) 0,← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          simp only [mul_zero,Real.exp_zero]
          field_simp
      _ = ENNReal.ofReal (1536 * H) := by congr 1; ring
  calc ∫⁻ v in Ioi (0 : ℝ),
        (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re}
      ≤ (∫⁻ v in Ioo (0 : ℝ) (2 * H),
          (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re}) +
        (∫⁻ v in Ici (2 * H),
          (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | ENNReal.ofReal v ≤ negLog (f t).re}) := by
        rw [hsplit]; exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 * H) + ENNReal.ofReal (1536 * H) := add_le_add hlint1 hlint2
    _ ≤ ENNReal.ofReal (1540 * H) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Multidimensional ball logarithmic integral bound (`thm:log`) via polar integration (`HaarToSphere`). -/
theorem analytic_ball_log_lintegral {m : ℕ} (hm : 1 ≤ m) {x₀ : V m} {ϱ H : ℝ}
    (hϱ : 0 < ϱ) (hH : 1 ≤ H) {g : V m → ℝ}
    (hg_meas : Measurable g)
    (hg0 : Real.exp (-H) ≤ |g x₀|)
    (hg_ext : ∀ u : V m, ‖u‖ = 1 →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 6) ∧
        (∀ z ∈ ball (0 : ℂ) 6, ‖f z‖ ≤ 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f t = (g (x₀ + (ϱ * t) • u) : ℂ))) :
    ∫⁻ x in ball x₀ ϱ, negLog (g x) ∂volume ≤
      ENNReal.ofReal (1540 * (m : ℝ) * H) * volume (ball x₀ ϱ) := by
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0,hm0⟩⟩
  have hdim : Module.finrank ℝ (V m) = m := finrank_euclideanSpace_fin
  have htrans : ∫⁻ x in ball x₀ ϱ, negLog (g x) ∂volume =
      ∫⁻ x in ball (0 : V m) ϱ, negLog (g (x₀ + x)) ∂volume := by
    have hball : ball x₀ ϱ = (fun x => x₀ + x) '' ball (0 : V m) ϱ := by
      ext x; simp [mem_ball,dist_eq_norm]
    have hmp : MeasurePreserving (fun x : V m => x₀ + x) volume volume := measurePreserving_add_left volume x₀
    rw [hball,← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft x₀)]
    simp
  rw [htrans]
  have hzero : volume ({0} : Set (V m)) = 0 := by
    have : Nontrivial (V m) := by
      refine ⟨0,axis ⟨0,hm0⟩,fun h => ?_⟩
      have h1 : ‖(0 : V m)‖ = ‖axis ⟨0,hm0⟩‖ := congrArg norm h
      simp [axis] at h1
    exact measure_singleton 0
  have hdiff0 : ∫⁻ x in ball (0 : V m) ϱ, negLog (g (x₀ + x)) ∂volume =
      ∫⁻ x in ball (0 : V m) ϱ \ {0}, negLog (g (x₀ + x)) ∂volume := by
    refine (Measure.restrict_congr_set ?_).symm ▸ rfl
    rw [ae_eq_set]
    have hsub1 : (ball (0 : V m) ϱ \ {0}) \ ball (0 : V m) ϱ = ∅ := by ext x; simp
    have hsub2 : ball (0 : V m) ϱ \ (ball (0 : V m) ϱ \ {0}) ⊆ {0} := by
      intro x hx; simp only [Set.mem_sdiff,mem_singleton_iff,hx.1,true_and,not_not] at hx; exact hx
    exact ⟨measure_mono_null hsub2 hzero,by rw [hsub1,measure_empty]⟩
  rw [hdiff0]
  let φ : V m → ℝ≥0∞ := fun x => negLog (g (x₀ + x))
  have hφ_m : Measurable φ := measurable_negLog.comp (hg_meas.comp (measurable_const.add measurable_id))
  have hmp_pol := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (V m))
  let S₀ : Set ↥(({0} : Set (V m))ᶜ) := Subtype.val ⁻¹' (ball (0 : V m) ϱ)
  have hsub_eq : ∫⁻ x in ball (0 : V m) ϱ \ {0}, φ x ∂volume =
      ∫⁻ y in S₀, φ y.1 ∂(volume.comap Subtype.val) := by
    have hs : MeasurableSet (({0} : Set (V m))ᶜ) := (measurableSet_singleton 0).compl
    have himg : Subtype.val '' S₀ = ball (0 : V m) ϱ \ {0} := by
      ext x; simp [S₀,Set.sdiff_eq,and_comm]
    have hS₀_m : MeasurableSet S₀ := measurableSet_ball.preimage measurable_subtypeVal
    rw [← lintegral_indicator hS₀_m]
    have hind : ∀ y : ↥(({0} : Set (V m))ᶜ),
        S₀.indicator (fun y : ↥(({0} : Set (V m))ᶜ) => φ y.1) y =
          (ball (0 : V m) ϱ \ {0}).indicator φ y.1 := fun y => by
      by_cases hy : y ∈ S₀
      · rw [indicator_of_mem hy,indicator_of_mem (himg ▸ mem_image_of_mem Subtype.val hy)]
      · have hnot : y.1 ∉ ball (0 : V m) ϱ \ {0} := fun h => hy h.1
        rw [indicator_of_notMem hy,indicator_of_notMem hnot]
    simp_rw [hind]
    rw [lintegral_subtype_comap hs,lintegral_indicator (measurableSet_ball.diff (measurableSet_singleton 0)),
      Measure.restrict_restrict_of_subset (fun _ (hx : _ ∈ ball (0 : V m) ϱ \ {0}) => hx.2)]
  rw [hsub_eq]
  have himg_pol : homeomorphUnitSphereProd (V m) '' S₀ = (univ : Set (sphere (0 : V m) 1)) ×ˢ Iio ⟨ϱ,hϱ⟩ := by
    ext ⟨u,r⟩
    simp only [mem_image,S₀,mem_preimage,mem_ball_zero_iff,mem_prod,mem_univ,true_and,mem_Iio]
    constructor
    · rintro ⟨x,hx,hux⟩
      have hr : r.val = ‖x.val‖ := by
        have h2 := congrArg (fun p => p.2.val) hux.symm
        simpa [homeomorphUnitSphereProd] using h2
      change r.val < ϱ
      rwa [hr]
    · intro hr
      refine ⟨(homeomorphUnitSphereProd (V m)).symm (u,r),?_,(homeomorphUnitSphereProd (V m)).apply_symm_apply _⟩
      change ‖r.val • u.val‖ < ϱ
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property,mem_sphere_zero_iff_norm.mp u.property,mul_one]
      exact hr
  have hpol_eq : ∫⁻ y in S₀, φ y.1 ∂(volume.comap Subtype.val) =
      ∫⁻ p in (univ : Set (sphere (0 : V m) 1)) ×ˢ Iio ⟨ϱ,hϱ⟩,
        φ (p.2.1 • p.1.1) ∂((volume : Measure (V m)).toSphere.prod (Measure.volumeIoiPow (m - 1))) := by
    have hme := (homeomorphUnitSphereProd (V m)).measurableEmbedding
    have h := hmp_pol.setLIntegral_comp_preimage_emb hme (fun p => φ (p.2.1 • p.1.1))
      ((univ : Set (sphere (0 : V m) 1)) ×ˢ Iio ⟨ϱ,hϱ⟩)
    have hpre : homeomorphUnitSphereProd (V m) ⁻¹' ((univ : Set (sphere (0 : V m) 1)) ×ˢ Iio ⟨ϱ,hϱ⟩) = S₀ := by
      rw [← himg_pol,Set.preimage_image_eq _ (homeomorphUnitSphereProd (V m)).injective]
    rw [hpre,hdim] at h
    rw [← h]
    refine setLIntegral_congr_fun (measurableSet_ball.preimage measurable_subtypeVal) fun y _ => ?_
    have hy : ((homeomorphUnitSphereProd (V m)) y).2.val • ((homeomorphUnitSphereProd (V m)) y).1.val = y.val :=
      congrArg Subtype.val ((homeomorphUnitSphereProd (V m)).symm_apply_apply y)
    rw [hy]
  rw [hpol_eq,← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod]
  swap
  · exact (hφ_m.comp (measurable_snd.subtypeVal.smul measurable_fst.subtypeVal)).aemeasurable
  have hinner : ∀ u : sphere (0 : V m) 1,
      ∫⁻ r in Iio ⟨ϱ,hϱ⟩, φ (r.1 • u.1) ∂(Measure.volumeIoiPow (m - 1)) ≤
        ENNReal.ofReal (1540 * H * ϱ ^ m) := by
    intro u
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    obtain ⟨f,hf_diff,hf_bd,hf_eq⟩ := hg_ext u.1 hu1
    have hf_real : ∀ t ∈ Icc (0 : ℝ) 1, (f t).im = 0 := fun t ht => by
      rw [hf_eq t ht]; exact Complex.ofReal_im _
    have hf0 : Real.exp (-H) ≤ ‖f 0‖ := by
      have h0 := hf_eq 0 (left_mem_Icc.mpr zero_le_one)
      simp only [Complex.ofReal_zero,mul_zero,zero_smul,add_zero] at h0
      rw [h0,Complex.norm_real,Real.norm_eq_abs]
      exact hg0
    have h1d := analytic_1d_log_lintegral hH hf_diff hf_real hf_bd hf0
    rw [Measure.volumeIoiPow,setLIntegral_withDensity_eq_setLIntegral_mul _
      (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (m - 1)))
      (g := fun r : Ioi (0 : ℝ) => φ (r.1 • u.1))
      (ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const _))
      (hφ_m.comp (measurable_subtypeVal.smul measurable_const)) measurableSet_Iio]
    simp only [Pi.mul_apply]
    have hcomap_eq : ∫⁻ (r : Ioi (0 : ℝ)) in Iio (⟨ϱ,hϱ⟩ : Ioi (0 : ℝ)),
        ENNReal.ofReal (r.1 ^ (m - 1)) * φ (r.1 • u.1) ∂(volume.comap Subtype.val) =
        ∫⁻ r in Ioo (0 : ℝ) ϱ, ENNReal.ofReal (r ^ (m - 1)) * φ (r • u.1) ∂volume := by
      have hmIio : MeasurableSet (Iio (⟨ϱ,hϱ⟩ : Ioi (0 : ℝ))) := measurableSet_Iio
      have h1 : ∫⁻ (r : Ioi (0 : ℝ)) in Iio (⟨ϱ,hϱ⟩ : Ioi (0 : ℝ)),
            ENNReal.ofReal (r.1 ^ (m - 1)) * φ (r.1 • u.1) ∂(volume.comap Subtype.val) =
          ∫⁻ r : Ioi (0 : ℝ), (Iio (⟨ϱ,hϱ⟩ : Ioi (0 : ℝ))).indicator
            (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (m - 1)) * φ (r.1 • u.1)) r
            ∂(volume.comap Subtype.val) :=
        (lintegral_indicator hmIio _).symm
      have hind : ∀ r : Ioi (0 : ℝ),
          (Iio (⟨ϱ,hϱ⟩ : Ioi (0 : ℝ))).indicator
            (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (m - 1)) * φ (r.1 • u.1)) r =
          (Ioo (0 : ℝ) ϱ).indicator
            (fun x : ℝ => ENNReal.ofReal (x ^ (m - 1)) * φ (x • u.1)) r.1 := fun r => by
        by_cases hr : r < ⟨ϱ,hϱ⟩
        · rw [indicator_of_mem hr,indicator_of_mem (show r.1 ∈ Ioo 0 ϱ from ⟨r.2,hr⟩)]
        · have hnot : r.1 ∉ Ioo (0 : ℝ) ϱ := fun h => hr h.2
          rw [indicator_of_notMem hr,indicator_of_notMem hnot]
      calc ∫⁻ (r : Ioi (0 : ℝ)) in Iio (⟨ϱ,hϱ⟩ : Ioi (0 : ℝ)),
            ENNReal.ofReal (r.1 ^ (m - 1)) * φ (r.1 • u.1) ∂(volume.comap Subtype.val)
          = ∫⁻ r : Ioi (0 : ℝ), (Iio (⟨ϱ,hϱ⟩ : Ioi (0 : ℝ))).indicator
              (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (m - 1)) * φ (r.1 • u.1)) r
              ∂(volume.comap Subtype.val) := h1
        _ = ∫⁻ r : Ioi (0 : ℝ), (Ioo (0 : ℝ) ϱ).indicator
              (fun x : ℝ => ENNReal.ofReal (x ^ (m - 1)) * φ (x • u.1)) r.1
              ∂(volume.comap Subtype.val) := lintegral_congr hind
        _ = ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) ϱ).indicator
              (fun x : ℝ => ENNReal.ofReal (x ^ (m - 1)) * φ (x • u.1)) r ∂volume :=
            lintegral_subtype_comap measurableSet_Ioi _
        _ = ∫⁻ r in Ioo (0 : ℝ) ϱ, ENNReal.ofReal (r ^ (m - 1)) * φ (r • u.1) ∂volume := by
            rw [lintegral_indicator measurableSet_Ioo,
              Measure.restrict_restrict_of_subset (fun _ (hx : _ ∈ Ioo (0 : ℝ) ϱ) => hx.1)]
    refine hcomap_eq.trans_le ?_
    have hpow_le : ∫⁻ r in Ioo (0 : ℝ) ϱ, ENNReal.ofReal (r ^ (m - 1)) * φ (r • u.1) ∂volume ≤
        ENNReal.ofReal (ϱ ^ (m - 1)) * ∫⁻ r in Ioo (0 : ℝ) ϱ, φ (r • u.1) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hr.2.le _)) _
    have hscale : ∫⁻ r in Ioo (0 : ℝ) ϱ, φ (r • u.1) ∂volume =
        ENNReal.ofReal ϱ * ∫⁻ t in Ioo (0 : ℝ) 1, φ ((ϱ * t) • u.1) ∂volume := by
      have hball_s : Ioo (0 : ℝ) ϱ = (fun t : ℝ => ϱ * t) '' Ioo (0 : ℝ) 1 := by
        ext r; constructor
        · intro ⟨hr0,hrϱ⟩; exact ⟨r / ϱ,⟨div_pos hr0 hϱ,(div_lt_one hϱ).mpr hrϱ⟩,mul_div_cancel₀ r hϱ.ne'⟩
        · rintro ⟨t,⟨ht0,ht1⟩,rfl⟩; exact ⟨mul_pos hϱ ht0,by nlinarith⟩
      rw [hball_s,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun t _ => ((hasDerivAt_id' t).const_mul ϱ).hasDerivWithinAt)
        (fun _ _ _ _ h => mul_left_cancel₀ hϱ.ne' h)]
      simp only [mul_one,abs_of_pos hϱ]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine hpow_le.trans ?_
    rw [hscale,← mul_assoc,← ENNReal.ofReal_mul (by positivity),← pow_succ,Nat.sub_add_cancel hm]
    have hsub_1d : ∫⁻ t in Ioo (0 : ℝ) 1, φ ((ϱ * t) • u.1) ∂volume ≤ ENNReal.ofReal (1540 * H) := by
      refine (lintegral_mono_set Ioo_subset_Icc_self).trans ?_
      have hcongr : ∫⁻ t in Icc (0 : ℝ) 1, φ ((ϱ * t) • u.1) ∂volume =
          ∫⁻ t in Icc (0 : ℝ) 1, negLog (f t).re ∂volume :=
        setLIntegral_congr_fun measurableSet_Icc fun t ht => by
          dsimp only [φ]; rw [hf_eq t ht,Complex.ofReal_re]
      rw [hcongr]; exact h1d
    calc ENNReal.ofReal (ϱ ^ m) * ∫⁻ t in Ioo (0 : ℝ) 1, φ ((ϱ * t) • u.1) ∂volume
        ≤ ENNReal.ofReal (ϱ ^ m) * ENNReal.ofReal (1540 * H) := mul_le_mul_right hsub_1d _
      _ = ENNReal.ofReal (1540 * H * ϱ ^ m) := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ u : sphere (0 : V m) 1,
        (∫⁻ r in Iio ⟨ϱ,hϱ⟩, φ (r.1 • u.1) ∂(Measure.volumeIoiPow (m - 1))) ∂(volume : Measure (V m)).toSphere
      ≤ ∫⁻ _u : sphere (0 : V m) 1, ENNReal.ofReal (1540 * H * ϱ ^ m) ∂(volume : Measure (V m)).toSphere :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (1540 * H * ϱ ^ m) * (volume : Measure (V m)).toSphere univ := by
        rw [lintegral_const]
    _ = ENNReal.ofReal (1540 * (m : ℝ) * H) * volume (ball x₀ ϱ) := by
        rw [Measure.toSphere_apply_univ,hdim,Measure.addHaar_ball volume x₀ hϱ.le,hdim]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1540 * H),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 1540 * (m : ℝ)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1540),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1540),
          ENNReal.ofReal_natCast,ENNReal.ofReal_pow hϱ.le]
        ac_rfl

end Analytic
end Weyl
