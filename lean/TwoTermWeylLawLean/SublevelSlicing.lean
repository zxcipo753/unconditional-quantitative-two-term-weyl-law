module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Slicing

/-! ## Iterated Rolle's theorem and divided-difference mean value theorem -/

private theorem contDiffAt_deriv_of_succ {m : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (deriv g) x := by
  have heq : deriv g = fun t => fderiv ℝ g t 1 := by
    funext t
    by_cases h : DifferentiableAt ℝ g t
    · exact h.hasFDerivAt.hasDerivAt.deriv
    · simp [deriv_zero_of_not_differentiableAt h,fderiv_zero_of_not_differentiableAt h]
  rw [heq]
  have h1 : ContDiffAt ℝ (m : WithTop ℕ∞) (fderiv ℝ g) x :=
    hg.fderiv_right (by norm_cast)
  exact h1.clm_apply contDiffAt_const

private theorem rolle_iterated_succ :
    ∀ (m : ℕ) {a b : ℝ} {g : ℝ → ℝ},
      ContDiffOn ℝ (m + 1 : ℕ) g (Icc a b) →
      ∀ s : Fin (m + 2) → ℝ, StrictMono s → (∀ i, s i ∈ Icc a b) →
      (∀ i, g (s i) = 0) →
      ∃ θ ∈ Ioo (s 0) (s (Fin.last (m + 1))), iteratedDeriv (m + 1) g θ = 0 := by
  intro m
  induction m with
  | zero =>
    intro a b g hg s hs hmem hz
    have hlt : s 0 < s 1 := hs (by decide : (0 : Fin 2) < 1)
    have hsub : Icc (s 0) (s 1) ⊆ Icc a b := Icc_subset_Icc (hmem 0).1 (hmem 1).2
    have hcont : ContinuousOn g (Icc (s 0) (s 1)) := hg.continuousOn.mono hsub
    obtain ⟨θ,hθ,hder⟩ := exists_deriv_eq_zero hlt hcont (by rw [hz 0,hz 1])
    refine ⟨θ,hθ,?_⟩
    simpa [iteratedDeriv_one] using hder
  | succ m ih =>
    intro a b g hg s hs hmem hz
    have hg1 : ContDiffOn ℝ 1 g (Icc a b) := hg.of_le (by exact_mod_cast (show 1 ≤ m + 2 by omega))
    have hstep : ∀ i : Fin (m + 2),
        ∃ c ∈ Ioo (s i.castSucc) (s i.succ), deriv g c = 0 := by
      intro i
      have hlt : s i.castSucc < s i.succ := hs Fin.castSucc_lt_succ
      have hsub : Icc (s i.castSucc) (s i.succ) ⊆ Icc a b :=
        Icc_subset_Icc (hmem i.castSucc).1 (hmem i.succ).2
      exact exists_deriv_eq_zero hlt (hg1.continuousOn.mono hsub) (by rw [hz,hz])
    choose c hc hcz using hstep
    have hcm : StrictMono c := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; exact hij
      exact lt_trans (hc i).2 (lt_of_le_of_lt (hs.monotone hle) (hc j).1)
    have hsub : Icc (c 0) (c (Fin.last (m + 1))) ⊆ Ioo a b := by
      intro x hx
      have hlo : a < c 0 := lt_of_le_of_lt (hmem 0).1 (hc 0).1
      have hhi : c (Fin.last (m + 1)) < b :=
        lt_of_lt_of_le (hc (Fin.last (m + 1))).2 (hmem (Fin.last (m + 2))).2
      exact ⟨lt_of_lt_of_le hlo hx.1,lt_of_le_of_lt hx.2 hhi⟩
    have hg' : ContDiffOn ℝ (m + 1 : ℕ) (deriv g) (Icc (c 0) (c (Fin.last (m + 1)))) := by
      intro x hx
      have hnhds : Icc a b ∈ 𝓝 x :=
        mem_of_superset (Ioo_mem_nhds (hsub hx).1 (hsub hx).2) Ioo_subset_Icc_self
      have hcd : ContDiffAt ℝ ((m + 1 + 1 : ℕ) : WithTop ℕ∞) g x := hg.contDiffAt hnhds
      exact (contDiffAt_deriv_of_succ hcd).contDiffWithinAt
    have hcmem : ∀ i : Fin (m + 2), c i ∈ Icc (c 0) (c (Fin.last (m + 1))) := fun i =>
      ⟨hcm.monotone (Fin.zero_le i),hcm.monotone (Fin.le_last i)⟩
    obtain ⟨θ,hθ,hder⟩ := ih hg' c hcm hcmem hcz
    refine ⟨θ,⟨lt_trans (hc 0).1 hθ.1,lt_trans hθ.2 (hc (Fin.last (m + 1))).2⟩,?_⟩
    have heq : iteratedDeriv (m + 2) g = iteratedDeriv (m + 1) (deriv g) := iteratedDeriv_succ'
    rw [heq]; exact hder

private def lagrangePoly {n : ℕ} (s : Fin (n + 1) → ℝ) (y : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (n + 1), Polynomial.C (y i / ∏ k ∈ Finset.univ.erase i, (s i - s k)) *
    ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k))

private theorem lagrangePoly_eval {n : ℕ} {s : Fin (n + 1) → ℝ} (hs : Function.Injective s)
    (y : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (lagrangePoly s y).eval (s j) = y j := by
  unfold lagrangePoly
  change Polynomial.evalRingHom (s j) _ = y j
  rw [map_sum,Finset.sum_eq_single j]
  · simp only [Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod]
    have hne : (∏ k ∈ Finset.univ.erase j, (s j - s k)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (hs h.symm)
    have hprod : (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (s k)).eval (s j)) =
        ∏ k ∈ Finset.univ.erase j, (s j - s k) :=
      Finset.prod_congr rfl fun k _ => by simp
    rw [hprod,div_mul_cancel₀ _ hne]
  · intro i _ hij
    simp only [Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_prod]
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
    have hzero : (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k)).eval (s j)) = 0 :=
      Finset.prod_eq_zero hmem (by simp)
    rw [hzero,mul_zero]
  · intro h; exact (h (Finset.mem_univ j)).elim

private theorem lagrangePoly_natDegree_le {n : ℕ} (s y : Fin (n + 1) → ℝ) :
    (lagrangePoly s y).natDegree ≤ n := by
  unfold lagrangePoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  have h1 := Polynomial.natDegree_C_mul_le (y i / ∏ k ∈ Finset.univ.erase i, (s i - s k))
    (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k)))
  have h2 := Polynomial.natDegree_prod_le (Finset.univ.erase i)
    (fun k => Polynomial.X - Polynomial.C (s k))
  have hcard : (Finset.univ.erase i : Finset (Fin (n + 1))).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  have h3 : (∑ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k)).natDegree) ≤ n := by
    have hsum : (∑ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k)).natDegree) ≤
        ∑ _k ∈ Finset.univ.erase i, (1 : ℕ) :=
      Finset.sum_le_sum fun k _ => by rw [Polynomial.natDegree_X_sub_C]
    exact hsum.trans (by simp [Finset.sum_const,hcard])
  exact h1.trans (h2.trans h3)

private theorem lagrangePoly_coeff {n : ℕ} (s y : Fin (n + 1) → ℝ) :
    (lagrangePoly s y).coeff n =
      ∑ i : Fin (n + 1), y i / ∏ k ∈ Finset.univ.erase i, (s i - s k) := by
  unfold lagrangePoly
  change Polynomial.lcoeff ℝ n _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.lcoeff_apply,Polynomial.coeff_C_mul]
  have hmonic : (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (s k)
  have hdeg : (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (s k)]
    have hcard : (Finset.univ.erase i : Finset (Fin (n + 1))).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega
    simp [hcard]
  have hcoeff : (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (s k))).coeff n = 1 := by
    simpa [Polynomial.leadingCoeff,hdeg] using hmonic.leadingCoeff
  rw [hcoeff,mul_one]

private theorem poly_eval_contDiff (P : Polynomial ℝ) : ContDiff ℝ ∞ (fun t => P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have heq : (fun t => (p + q).eval t) = fun t => p.eval t + q.eval t :=
      funext fun t => Polynomial.eval_add
    rw [heq]; exact ihp.add ihq
  | monomial n a =>
    have heq : (fun t => (Polynomial.monomial n a).eval t) = fun t => a * t ^ n :=
      funext fun t => Polynomial.eval_monomial
    rw [heq]; exact contDiff_const.mul (contDiff_id.pow n)

private theorem iteratedDeriv_poly_eval :
    ∀ (n : ℕ) (P : Polynomial ℝ) (x : ℝ),
      iteratedDeriv n (fun t => P.eval t) x = ((Polynomial.derivative^[n]) P).eval x := by
  intro n
  induction n with
  | zero => intro P x; simp
  | succ n ih =>
    intro P x
    rw [iteratedDeriv_succ']
    have hder : deriv (fun t => P.eval t) = fun t => (Polynomial.derivative P).eval t := by
      funext t; exact (Polynomial.hasDerivAt P t).deriv
    rw [hder,ih,Function.iterate_succ_apply]

private theorem eval_iterate_derivative_of_natDegree_le {n : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ n) (x : ℝ) :
    ((Polynomial.derivative^[n]) P).eval x = (n.factorial : ℝ) * P.coeff n := by
  have hdeg0 : ((Polynomial.derivative^[n]) P).natDegree = 0 := by
    have hle : ((Polynomial.derivative^[n]) P).natDegree ≤ P.natDegree - n := by
      clear hdeg
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right ih 1)
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0,Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

private theorem iteratedDeriv_sub_of_contDiffAt :
    ∀ (n : ℕ) {f g : ℝ → ℝ} {x : ℝ},
      ContDiffAt ℝ n f x → ContDiffAt ℝ n g x →
      iteratedDeriv n (fun t => f t - g t) x = iteratedDeriv n f x - iteratedDeriv n g x := by
  intro n
  induction n with
  | zero => intro f g x _ _; simp
  | succ n ih =>
    intro f g x hf hg
    rw [iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_succ']
    have hev : deriv (fun t => f t - g t) =ᶠ[𝓝 x] fun t => deriv f t - deriv g t := by
      have hf1 : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
        ((hf.of_le (by exact_mod_cast Nat.succ_pos n)).eventually (by simp)).mono fun _ h =>
          h.differentiableAt one_ne_zero
      have hg1 : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t :=
        ((hg.of_le (by exact_mod_cast Nat.succ_pos n)).eventually (by simp)).mono fun _ h =>
          h.differentiableAt one_ne_zero
      filter_upwards [hf1,hg1] with t hft hgt
      exact deriv_sub hft hgt
    rw [(hev.iteratedDeriv n).eq_of_nhds]
    exact ih (contDiffAt_deriv_of_succ hf) (contDiffAt_deriv_of_succ hg)

/-- Divided-difference mean value theorem for `C^n` functions (`n ≥ 1`) on an interval. -/
theorem divided_diff_mvt {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Icc a b))
    {s : Fin (n + 1) → ℝ} (hs : StrictMono s) (hmem : ∀ i, s i ∈ Icc a b) :
    ∃ θ ∈ Ioo (s 0) (s (Fin.last n)),
      iteratedDeriv n h θ / (n.factorial : ℝ) =
        ∑ i : Fin (n + 1), h (s i) / ∏ k ∈ Finset.univ.erase i, (s i - s k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let P := lagrangePoly s (fun i => h (s i))
  let g : ℝ → ℝ := fun t => h t - P.eval t
  have hP_s : ContDiff ℝ ∞ (fun t => P.eval t) := poly_eval_contDiff P
  have hg : ContDiffOn ℝ (m + 1 : ℕ) g (Icc a b) := hh.sub (hP_s.of_le (by simp)).contDiffOn
  have hgz : ∀ i, g (s i) = 0 := fun i => by simp [g,P,lagrangePoly_eval hs.injective]
  obtain ⟨θ,hθ,hder⟩ := rolle_iterated_succ m hg s hs hmem hgz
  refine ⟨θ,hθ,?_⟩
  have hnhds : Icc a b ∈ 𝓝 θ :=
    mem_of_superset (Ioo_mem_nhds (lt_of_le_of_lt (hmem 0).1 hθ.1)
      (lt_of_lt_of_le hθ.2 (hmem (Fin.last (m + 1))).2)) Ioo_subset_Icc_self
  have hsub := iteratedDeriv_sub_of_contDiffAt (m + 1) (hh.contDiffAt hnhds)
    (hP_s.of_le (by simp)).contDiffAt
  have hPder : iteratedDeriv (m + 1) (fun t => P.eval t) θ =
      ((m + 1).factorial : ℝ) * ∑ i : Fin (m + 2), h (s i) / ∏ k ∈ Finset.univ.erase i, (s i - s k) := by
    rw [iteratedDeriv_poly_eval,eval_iterate_derivative_of_natDegree_le (lagrangePoly_natDegree_le _ _),
      lagrangePoly_coeff]
  have heq : iteratedDeriv (m + 1) h θ = iteratedDeriv (m + 1) (fun t => P.eval t) θ := by
    linarith [hsub,hder]
  rw [heq,hPder]
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
  exact mul_div_cancel_left₀ _ hfac

/-! ## Well-separated points and 1D sublevel measure bound -/

/-- If `volume E > ℓ' > 0`, `E` contains `n + 1` strictly increasing points separated by `> ℓ' / (2(n+1))`. -/
theorem exists_separated_points (n : ℕ) {E : Set ℝ} {ℓ' : ℝ}
    (hℓ : 0 < ℓ') (hvol : ENNReal.ofReal ℓ' < volume E) :
    ∃ s : Fin (n + 1) → ℝ, StrictMono s ∧ (∀ i, s i ∈ E) ∧
      ∀ i j : Fin (n + 1), i ≠ j → ℓ' / (2 * (n + 1 : ℝ)) < |s i - s j| := by
  let r : ℝ := ℓ' / (2 * (n + 1 : ℝ))
  have hr : 0 < r := by positivity
  have hbuild : ∀ k ≤ n + 1, ∃ t : Fin k → ℝ,
      (∀ i, t i ∈ E) ∧ ∀ i j : Fin k, i ≠ j → r < |t i - t j| := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨t,htE,htsep⟩ := ih (Nat.le_of_succ_le hk)
      let U : Set ℝ := ⋃ i : Fin k, Icc (t i - r) (t i + r)
      have hUvol : volume U ≤ ENNReal.ofReal ((k : ℝ) * (2 * r)) := by
        have h1 : volume U ≤ ∑ i : Fin k, volume (Icc (t i - r) (t i + r)) :=
          measure_iUnion_fintype_le _ _
        refine h1.trans ?_
        have h2 : ∀ i : Fin k, volume (Icc (t i - r) (t i + r)) = ENNReal.ofReal (2 * r) := fun i => by
          rw [Real.volume_Icc]; congr 1; ring
        simp_rw [h2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        exact le_rfl
      have hlt : (k : ℝ) * (2 * r) < ℓ' := by
        have hk' : (k : ℝ) < (n + 1 : ℝ) := by exact_mod_cast hk
        have h2r : 2 * r = ℓ' / (n + 1 : ℝ) := by dsimp only [r]; field_simp
        rw [h2r,mul_div_assoc',div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        nlinarith
      have hU_lt : volume U < volume E :=
        lt_of_le_of_lt hUvol (lt_trans ((ENNReal.ofReal_lt_ofReal_iff hℓ).mpr hlt) hvol)
      have hne : (E \ U).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty,Set.sdiff_eq_empty] at h
        exact (measure_mono h).not_gt hU_lt
      obtain ⟨x,hxE,hxU⟩ := hne
      have hxsep : ∀ i : Fin k, r < |x - t i| := by
        intro i
        by_contra hle
        have hle' : |x - t i| ≤ r := not_lt.mp hle
        have hmem : x ∈ Icc (t i - r) (t i + r) := by
          have := abs_le.mp hle'
          exact ⟨by linarith,by linarith⟩
        exact hxU (mem_iUnion.mpr ⟨i,hmem⟩)
      refine ⟨Fin.snoc t x,fun i => ?_,fun i j hij => ?_⟩
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa using hxE
        · simpa using htE i'
      · revert hij
        refine Fin.lastCases (fun hij => ?_) (fun i' hij => ?_) i
        · revert hij
          refine Fin.lastCases (fun hij => (hij rfl).elim) (fun j' _ => ?_) j
          simpa using hxsep j'
        · revert hij
          refine Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j
          · simpa [abs_sub_comm] using hxsep i'
          · simpa using htsep i' j' fun h => hij (congrArg Fin.castSucc h)
  obtain ⟨t,htE,htsep⟩ := hbuild (n + 1) le_rfl
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra hne
    have := htsep i j hne
    rw [hij,sub_self,abs_zero] at this
    linarith
  let S : Finset ℝ := Finset.univ.image t
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  let e : Fin (n + 1) ≃o S := S.orderIsoOfFin hcard
  let s : Fin (n + 1) → ℝ := fun i => (e i).val
  have hs_mono : StrictMono s := fun i j hij => e.strictMono hij
  have hs_E : ∀ i, s i ∈ E := fun i => by
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (e i).property
    change (e i).val ∈ E
    rw [← hk]; exact htE k
  have hs_sep : ∀ i j : Fin (n + 1), i ≠ j → r < |s i - s j| := by
    intro i j hij
    obtain ⟨ki,_,hki⟩ := Finset.mem_image.mp (e i).property
    obtain ⟨kj,_,hkj⟩ := Finset.mem_image.mp (e j).property
    have hkne : ki ≠ kj := by
      intro h; subst h
      have : s i = s j := by dsimp only [s]; rw [← hki,← hkj]
      exact hij (hs_mono.injective this)
    simpa [s,hki,hkj] using htsep ki kj hkne
  exact ⟨s,hs_mono,hs_E,hs_sep⟩

/-- 1D sublevel measure bound via divided differences (`j ≥ 1`). -/
theorem sublevel_1d_measure {j : ℕ} (hj : 1 ≤ j) {I E : Set ℝ} (hI : Convex ℝ I)
    (hEI : E ⊆ I) {h : ℝ → ℝ} (hh : ContDiffOn ℝ j h I)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ)
    (hder : ∀ t ∈ I, M ≤ |iteratedDeriv j h t|) (hsub : ∀ t ∈ E, |h t| ≤ δ) :
    volume E ≤ ENNReal.ofReal
      (2 * (j + 1 : ℝ) * (2 * (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M) ^ ((j : ℝ)⁻¹)) := by
  let B : ℝ := 2 * (j + 1 : ℝ) * (2 * (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M) ^ ((j : ℝ)⁻¹)
  by_contra hgt
  have hgt' : ENNReal.ofReal B < volume E := lt_of_not_ge hgt
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hex : ∃ ℓ' : ℝ, B < ℓ' ∧ ENNReal.ofReal ℓ' < volume E := by
    by_cases htop : volume E = ⊤
    · exact ⟨B + 1,by linarith,by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hlt : B < (volume E).toReal := by
        have := ENNReal.toReal_strict_mono htop hgt'
        rwa [ENNReal.toReal_ofReal hB0] at this
      refine ⟨(B + (volume E).toReal) / 2,by linarith,?_⟩
      have hpos_v : 0 < (volume E).toReal := lt_of_le_of_lt hB0 hlt
      calc ENNReal.ofReal ((B + (volume E).toReal) / 2)
          < ENNReal.ofReal (volume E).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hpos_v).mpr (by linarith)
        _ = volume E := ENNReal.ofReal_toReal htop
  obtain ⟨ℓ',hBℓ,hvol⟩ := hex
  have hℓ : 0 < ℓ' := lt_of_le_of_lt hB0 hBℓ
  obtain ⟨s,hs_mono,hs_E,hs_sep⟩ := exists_separated_points j hℓ hvol
  have hsubI : Icc (s 0) (s (Fin.last j)) ⊆ I :=
    hI.ordConnected.out (hEI (hs_E 0)) (hEI (hs_E (Fin.last j)))
  have hmem : ∀ i : Fin (j + 1), s i ∈ Icc (s 0) (s (Fin.last j)) := fun i =>
    ⟨hs_mono.monotone (Fin.zero_le i),hs_mono.monotone (Fin.le_last i)⟩
  obtain ⟨θ,hθ,hmvt⟩ := divided_diff_mvt hj (hh.mono hsubI) hs_mono hmem
  have hθI : θ ∈ I := hsubI ⟨hθ.1.le,hθ.2.le⟩
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hlo : M / (j.factorial : ℝ) ≤ |iteratedDeriv j h θ / (j.factorial : ℝ)| := by
    rw [abs_div,abs_of_pos hfac_pos]
    exact div_le_div_of_nonneg_right (hder θ hθI) hfac_pos.le
  rw [hmvt] at hlo
  let r : ℝ := ℓ' / (2 * (j + 1 : ℝ))
  have hr : 0 < r := by positivity
  have hterm : ∀ i : Fin (j + 1),
      |h (s i) / ∏ k ∈ Finset.univ.erase i, (s i - s k)| ≤ δ / r ^ j := by
    intro i
    rw [abs_div,Finset.abs_prod]
    have hcard : (Finset.univ.erase i : Finset (Fin (j + 1))).card = j := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega
    have hprod_lo : r ^ j ≤ ∏ k ∈ Finset.univ.erase i, |s i - s k| := by
      have hgen : ∀ (t : Finset (Fin (j + 1))), (∀ k ∈ t, r ≤ |s i - s k|) →
          r ^ t.card ≤ ∏ k ∈ t, |s i - s k| := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert a t ha ih =>
          intro hall
          rw [Finset.card_insert_of_notMem ha,Finset.prod_insert ha,pow_succ']
          exact mul_le_mul (hall a (Finset.mem_insert_self a t))
            (ih fun k hk => hall k (Finset.mem_insert_of_mem hk))
            (pow_nonneg hr.le _) (le_trans hr.le (hall a (Finset.mem_insert_self a t)))
      have h1 := hgen (Finset.univ.erase i) fun k hk => (hs_sep i k (Finset.mem_erase.mp hk).1.symm).le
      rwa [hcard] at h1
    have hhi : |h (s i)| ≤ δ := hsub (s i) (hs_E i)
    calc |h (s i)| / ∏ k ∈ Finset.univ.erase i, |s i - s k|
        ≤ δ / ∏ k ∈ Finset.univ.erase i, |s i - s k| :=
          div_le_div_of_nonneg_right hhi (le_trans (pow_nonneg hr.le j) hprod_lo)
      _ ≤ δ / r ^ j := div_le_div_of_nonneg_left hδ (pow_pos hr j) hprod_lo
  have hup : |∑ i : Fin (j + 1), h (s i) / ∏ k ∈ Finset.univ.erase i, (s i - s k)| ≤
      (j + 1 : ℝ) * (δ / r ^ j) := by
    calc |∑ i : Fin (j + 1), h (s i) / ∏ k ∈ Finset.univ.erase i, (s i - s k)|
        ≤ ∑ i : Fin (j + 1), |h (s i) / ∏ k ∈ Finset.univ.erase i, (s i - s k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (j + 1), (δ / r ^ j) := Finset.sum_le_sum fun i _ => hterm i
      _ = (j + 1 : ℝ) * (δ / r ^ j) := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; rfl
  have hineq : M / (j.factorial : ℝ) ≤ (j + 1 : ℝ) * (δ / r ^ j) := hlo.trans hup
  have hpow_le : r ^ j ≤ (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M := by
    have hrj : 0 < r ^ j := pow_pos hr j
    rw [le_div_iff₀ hM]
    have h1 : M ≤ (j + 1 : ℝ) * (δ / r ^ j) * (j.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp hineq
    have h2 : M * r ^ j ≤ (j + 1 : ℝ) * (δ / r ^ j) * (j.factorial : ℝ) * r ^ j :=
      mul_le_mul_of_nonneg_right h1 hrj.le
    have h3 : (j + 1 : ℝ) * (δ / r ^ j) * (j.factorial : ℝ) * r ^ j =
        (j.factorial : ℝ) * (j + 1 : ℝ) * δ := by
      field_simp [hrj.ne']
    linarith
  have hpow_le2 : r ^ j ≤ 2 * (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M := by
    have hnn : 0 ≤ (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M := by positivity
    have h2eq : 2 * (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M =
        2 * ((j.factorial : ℝ) * (j + 1 : ℝ) * δ / M) := by ring
    linarith
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hr_le : r ≤ (2 * (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M) ^ ((j : ℝ)⁻¹) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hr.le j) hpow_le2 (inv_nonneg.mpr hjpos.le)
    rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,mul_inv_cancel₀ hjpos.ne',Real.rpow_one] at h1
    exact h1
  have hℓ_le : ℓ' ≤ B := by
    have h2j : (0 : ℝ) < 2 * (j + 1 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hr_le h2j.le
    dsimp only [r] at this
    rwa [mul_div_cancel₀ _ h2j.ne'] at this
  linarith

/-! ## Multidimensional cube slicing via Haar translation averaging -/

/-- Directional `j`-th derivative along a straight line equals the `j`-th Fréchet derivative. -/
theorem iteratedDeriv_line_eq {m : ℕ} {x e : V m} :
    ∀ (j : ℕ) (g : V m → ℝ) (t : ℝ), ContDiffAt ℝ j g (x + t • e) →
      iteratedDeriv j (fun s => g (x + s • e)) t =
        iteratedFDeriv ℝ j g (x + t • e) (fun _ => e) := by
  intro j
  induction j with
  | zero => intro g t _; simp [iteratedDeriv_zero,iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro g t hg
    let γ : ℝ → V m := fun s => x + s • e
    have hγ_c : Continuous γ := by fun_prop
    have hγ_d : ∀ s, HasDerivAt γ e s := fun s => by
      have h1 : HasDerivAt (fun r : ℝ => r • e) ((1 : ℝ) • e) s := (hasDerivAt_id s).smul_const e
      rw [one_smul] at h1
      exact h1.const_add x
    have hnh : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (j + 1 : ℕ) g (γ s) :=
      hγ_c.continuousAt.eventually (hg.eventually (by simp))
    have hder_eq : deriv (fun s => g (γ s)) =ᶠ[𝓝 t] fun s => fderiv ℝ g (γ s) e := by
      filter_upwards [hnh] with s hs
      have hgd : DifferentiableAt ℝ g (γ s) :=
        (hs.of_le (by exact_mod_cast Nat.succ_pos j)).differentiableAt one_ne_zero
      exact (hgd.hasFDerivAt.comp_hasDerivAt s (hγ_d s)).deriv
    rw [iteratedDeriv_succ',(hder_eq.iteratedDeriv j).eq_of_nhds]
    have hfg : ContDiffAt ℝ j (fun y => fderiv ℝ g y e) (x + t • e) :=
      (hg.fderiv_right (by norm_cast)).clm_apply contDiffAt_const
    rw [ih (fun y => fderiv ℝ g y e) t hfg]
    rw [iteratedFDeriv_succ_apply_right]
    let L : (V m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
    have hcomp := congrArg (fun M : V m [×j]→L[ℝ] ℝ => M (fun _ => e))
      (L.iteratedFDeriv_comp_left (hg.fderiv_right (by norm_cast)) le_rfl)
    exact hcomp

private theorem volume_box_le {m : ℕ} {a b : Fin m → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hside : ∀ t : Fin m, b t - a t ≤ L) :
    volume {w : V m | ∀ t, w t ∈ Icc (a t) (b t)} ≤ ENNReal.ofReal (L ^ m) := by
  have hpre : {w : V m | ∀ t, w t ∈ Icc (a t) (b t)} =
      WithLp.ofLp ⁻¹' (Set.pi Set.univ fun t : Fin m => Icc (a t) (b t)) := by
    ext w; simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_univ_pi]
  rw [hpre,(PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin m => (volume : Measure ℝ))
      (Set.pi Set.univ fun t : Fin m => Icc (a t) (b t)) ≤ ENNReal.ofReal (L ^ m)
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Icc]
  have hterm : ∀ t : Fin m, ENNReal.ofReal (b t - a t) ≤ ENNReal.ofReal L :=
    fun t => ENNReal.ofReal_le_ofReal (hside t)
  calc ∏ t : Fin m, ENNReal.ofReal (b t - a t)
      ≤ ∏ _t : Fin m, ENNReal.ofReal L := Finset.prod_le_prod fun t _ => hterm t
    _ = ENNReal.ofReal L ^ m := by simp
    _ = ENNReal.ofReal (L ^ m) := (ENNReal.ofReal_pow hL m).symm

/-- Multidimensional cube sublevel measure bound (`j ≥ 1`, `m ≥ 2`) via translation averaging. -/
theorem cube_sublevel_measure {m : ℕ} (hm : 2 ≤ m) {a b : Fin m → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hside : ∀ t : Fin m, b t - a t ≤ ρ)
    (hsmall : 9 * ρ ≤ 1)
    {e : V m} (he : ‖e‖ = 1) {j : ℕ} (hj : 1 ≤ j)
    {g : V m → ℝ} {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ)
    (hg : ∀ w ∈ {w : V m | ∀ t, w t ∈ Icc (a t) (b t)}, ContDiffAt ℝ ∞ g w)
    (hder : ∀ w ∈ {w : V m | ∀ t, w t ∈ Icc (a t) (b t)},
      M ≤ |iteratedFDeriv ℝ j g w (fun _ => e)|) :
    volume {w : V m | (∀ t, w t ∈ Icc (a t) (b t)) ∧ |g w| ≤ δ} ≤
      ENNReal.ofReal
        (2 * (j + 1 : ℝ) * (2 * (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M) ^ ((j : ℝ)⁻¹)) := by
  let Q : Set (V m) := {w : V m | ∀ t, w t ∈ Icc (a t) (b t)}
  let S : Set (V m) := {w : V m | (∀ t, w t ∈ Icc (a t) (b t)) ∧ |g w| ≤ δ}
  let B : ℝ := 2 * (j + 1 : ℝ) * (2 * (j.factorial : ℝ) * (j + 1 : ℝ) * δ / M) ^ ((j : ℝ)⁻¹)
  have hQ_closed : IsClosed Q := by
    have : Q = ⋂ t : Fin m, {w : V m | w t ∈ Icc (a t) (b t)} := by ext w; simp [Q]
    rw [this]
    exact isClosed_iInter fun t =>
      isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) t).continuous
  have hS_closed : IsClosed S := by
    have hg_cont : ContinuousOn (fun w => |g w|) Q :=
      fun w hw => ((hg w hw).continuousAt.abs).continuousWithinAt
    exact hQ_closed.isClosed_le hg_cont continuousOn_const
  let J : Set ℝ := Icc 0 ρ
  let A : Set (V m × ℝ) := {p | p.1 + p.2 • e ∈ S}
  have hA_meas : MeasurableSet A :=
    hS_closed.measurableSet.preimage (show Continuous (fun p : V m × ℝ => p.1 + p.2 • e) by fun_prop).measurable
  have hft : ∀ t : ℝ, volume ((fun x : V m => (x, t)) ⁻¹' A) = volume S := fun t =>
    measure_preimage_add_right volume (t • e) S
  have heq : (volume.prod (volume.restrict J)) A = volume S * ENNReal.ofReal ρ := by
    rw [Measure.prod_apply_symm hA_meas,lintegral_congr hft,lintegral_const,
      Measure.restrict_apply_univ]
    simp [J,Real.volume_Icc]
  let Q' : Set (V m) := {x : V m | ∀ t, x t ∈ Icc (a t - ρ) (b t + ρ)}
  have hQ'_meas : MeasurableSet Q' := by
    have : Q' = ⋂ t : Fin m, {x : V m | x t ∈ Icc (a t - ρ) (b t + ρ)} := by ext x; simp [Q']
    rw [this]
    exact MeasurableSet.iInter fun t =>
      measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) t).continuous.measurable
  have hslice : ∀ x : V m,
      (volume.restrict J) (Prod.mk x ⁻¹' A) ≤ Q'.indicator (fun _ => ENNReal.ofReal B) x := by
    intro x
    rw [Measure.restrict_apply' measurableSet_Icc]
    by_cases hx : x ∈ Q'
    · rw [indicator_of_mem hx]
      let Ix : Set ℝ := {t : ℝ | x + t • e ∈ Q}
      let Ex : Set ℝ := Prod.mk x ⁻¹' A ∩ J
      have hIx_conv : Convex ℝ Ix := by
        intro t₁ ht₁ t₂ ht₂ a₁ a₂ ha₁ ha₂ hab
        change x + (a₁ * t₁ + a₂ * t₂) • e ∈ Q
        have hcomb : x + (a₁ * t₁ + a₂ * t₂) • e = a₁ • (x + t₁ • e) + a₂ • (x + t₂ • e) := by
          calc x + (a₁ * t₁ + a₂ * t₂) • e
              = (a₁ + a₂) • x + (a₁ * t₁ + a₂ * t₂) • e := by rw [hab,one_smul]
            _ = a₁ • (x + t₁ • e) + a₂ • (x + t₂ • e) := by module
        rw [hcomb]
        intro k
        have h1 := ht₁ k; have h2 := ht₂ k
        simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h1 h2 ⊢
        refine ⟨?_,?_⟩
        · have ha := mul_le_mul_of_nonneg_left h1.1 ha₁
          have hb := mul_le_mul_of_nonneg_left h2.1 ha₂
          have hsum : a₁ * a k + a₂ * a k = a k := by rw [← add_mul,hab,one_mul]
          linarith
        · have ha := mul_le_mul_of_nonneg_left h1.2 ha₁
          have hb := mul_le_mul_of_nonneg_left h2.2 ha₂
          have hsum : a₁ * b k + a₂ * b k = b k := by rw [← add_mul,hab,one_mul]
          linarith
      have hEx_sub : Ex ⊆ Ix := fun t ht => ht.1.1
      have hh_s : ContDiffOn ℝ j (fun t => g (x + t • e)) Ix := fun t ht =>
        (((hg (x + t • e) ht).of_le (by simp)).comp t
          (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
      have hh_der : ∀ t ∈ Ix, M ≤ |iteratedDeriv j (fun s => g (x + s • e)) t| := fun t ht => by
        rw [iteratedDeriv_line_eq j g t ((hg (x + t • e) ht).of_le (by simp))]
        exact hder (x + t • e) ht
      exact sublevel_1d_measure hj hIx_conv hEx_sub hh_s hM hδ hh_der fun t ht => ht.1.2
    · rw [indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' A ∩ J = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro t ⟨htS,ht0,htρ⟩
        apply hx
        intro k
        have hkQ := htS.1 k
        have hek : |e k| ≤ 1 := by
          have := PiLp.norm_apply_le e k
          simpa [Real.norm_eq_abs,he] using this
        have htek : |t * e k| ≤ ρ := by
          rw [abs_mul,abs_of_nonneg ht0]
          exact (mul_le_of_le_one_right ht0 hek).trans htρ
        have h1 := abs_le.mp htek
        simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hkQ
        exact ⟨by linarith [hkQ.1,h1.2],by linarith [hkQ.2,h1.1]⟩
      rw [hempty,measure_empty]
  have hmul : volume S * ENNReal.ofReal ρ ≤ ENNReal.ofReal B * volume Q' := by
    rw [← heq,Measure.prod_apply hA_meas]
    calc ∫⁻ x : V m, (volume.restrict J) (Prod.mk x ⁻¹' A) ∂volume
        ≤ ∫⁻ x : V m, Q'.indicator (fun _ => ENNReal.ofReal B) x ∂volume := lintegral_mono hslice
      _ = ENNReal.ofReal B * volume Q' := lintegral_indicator_const hQ'_meas _
  have hQ'_vol : volume Q' ≤ ENNReal.ofReal ((3 * ρ) ^ m) :=
    volume_box_le (by positivity) fun t => by linarith [hside t]
  have h3m : (3 * ρ) ^ m ≤ ρ := by
    have hpow : (3 * ρ) ^ m = (3 * ρ) ^ 2 * (3 * ρ) ^ (m - 2) := by
      rw [← pow_add,Nat.add_sub_of_le hm]
    have h1 : (3 * ρ) ^ 2 ≤ ρ := by nlinarith
    have h2 : (3 * ρ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    rw [hpow]; nlinarith
  have hQ'_le : volume Q' ≤ ENNReal.ofReal ρ :=
    hQ'_vol.trans (ENNReal.ofReal_le_ofReal h3m)
  have hfin : volume S * ENNReal.ofReal ρ ≤ ENNReal.ofReal B * ENNReal.ofReal ρ :=
    hmul.trans (mul_le_mul_right hQ'_le _)
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_ne_zero_iff.mpr hρ) ENNReal.ofReal_ne_top).mp hfin

/-- `j = 0` companion bound for cube sublevel sets. -/
theorem cube_sublevel_zero {m : ℕ} {a b : Fin m → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hside : ∀ t : Fin m, b t - a t ≤ ρ)
    {g : V m → ℝ} {M δ : ℝ}
    (hder : ∀ w ∈ {w : V m | ∀ t, w t ∈ Icc (a t) (b t)}, M ≤ |g w|) :
    (δ < M → volume {w : V m | (∀ t, w t ∈ Icc (a t) (b t)) ∧ |g w| ≤ δ} = 0) ∧
    volume {w : V m | (∀ t, w t ∈ Icc (a t) (b t)) ∧ |g w| ≤ δ} ≤ 1 := by
  constructor
  · intro hlt
    have hempty : {w : V m | (∀ t, w t ∈ Icc (a t) (b t)) ∧ |g w| ≤ δ} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
      intro hw hle; linarith [hder w hw]
    rw [hempty,measure_empty]
  · refine (measure_mono (show {w : V m | (∀ t, w t ∈ Icc (a t) (b t)) ∧ |g w| ≤ δ} ⊆
        {w : V m | ∀ t, w t ∈ Icc (a t) (b t)} from fun w hw => hw.1)).trans ?_
    refine (volume_box_le hρ hside).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hρ hρ1)

end Slicing
end Weyl
