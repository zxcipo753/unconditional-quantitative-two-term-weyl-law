module

public import TwoTermWeylLawLean.BranchNonvanish
public import TwoTermWeylLawLean.BranchExponents
public import TwoTermWeylLawLean.JetTwoIndex
public import TwoTermWeylLawLean.SmoothTubes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

/-!
# Sharp Smooth Jet Index via Closing Before Truncation (`Proposition thm:closing`)

Closes the P1-2 sharp smooth jet index gap (`main.tex:329-385, 2421-2456`):
* Proves `Jet.branchTrial_closing_feasible`: closing the polygon before truncating
  raises the feasibility order from `n` to `n + 1` (because the normal equations
  in `Valid q (n + 1)` only require order `(n + 1) - 1 = n`).
* Deduces `Jet.exponents_nonempty_sharp` for the sharp default index
  `Jet.sharpIndex d q := max 1 (Jet.index d q - 1)`, with `Jet.sharpIndex_two :
  2 ≤ d → Jet.sharpIndex d 2 = 1` (recovering `N_exact(d, 2) = 1` of `main.tex:2431`).
* Proves BOTH the sharp default smooth rate (`sharpPsi`, `sharpSumCost`) AND the
  stated alternative smooth rate (`psi`, `sumCost`) for EVERY remainder `R : ℝ → ℝ`
  satisfying `InfimumBound d R (dynamicCost Ω β)` (all `Theorem C` remainders).
-/

namespace Jet

open Variation

variable {d q n : ℕ} {U : ℝ} {T : Branch d}

/-- Closing-before-truncation trial (`main.tex:2437-2455`): keep all contact points
`P_1, ..., P_q`, replace both the incoming direction `u_0` and final outgoing direction
`u_q` by the exact unit vector `(P_1 - P_q) / ‖P_1 - P_q‖`, use the actual Euclidean
closing distance `‖P_1 - P_q‖` as `l_q`, and recompute the line coordinates `(a, b)`
from the replaced direction and `P_1`. -/
def closedBranchTrial (T : Branch d) (q : ℕ) : Trial d :=
  let R := branchTrial T q
  let dP : Lines d → V d := fun s => R.P 1 s - R.P q s
  let lenq : Lines d → ℝ := fun s => ‖dP s‖
  let uq : Lines d → V d := fun s => (lenq s)⁻¹ • dP s
  let a' : Lines d → V (d - 1) := fun s => (last (uq s))⁻¹ • dropLast (uq s)
  let b' : Lines d → V (d - 1) := fun s => dropLast (R.P 1 s) - last (R.P 1 s) • a' s
  { P := R.P
    u := fun i s => if i = 0 ∨ i = q then uq s else R.u i s
    l := fun i s => if i = q then lenq s else R.l i s
    a := a'
    b := b' }

private lemma match_fderiv_eq {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V k → F} {n : ℕ} (hn : 1 ≤ n) (hm : Match n f g) :
    fderiv ℝ f 0 = fderiv ℝ g 0 := by
  ext v
  have h1 := congrArg (fun D => D (fun _ : Fin 1 => v)) (hm.eqs.2 1 hn)
  simpa [iteratedFDeriv_one_apply] using h1

/-- Proposition `thm:closing` (forward direction, `main.tex:2421-2456`):
if a smooth `Branch` in `box T q n U` has positive closing length and defect vanishing
through order `n` (`n ≥ 1`), then closing the polygon before truncating yields a
feasible solution of the polynomial test `feasible d q (n + 1)` at order `n + 1`. -/
theorem branchTrial_closing_feasible (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n) (hU : 0 < U)
    (hB : box T q n U) (hclose : U⁻¹ ≤ T.closing q T.z)
    (hflat : same n (fun s => T.defect q (branchSlice T s)) (fun _ => (0, 0))) :
    feasible d q (n + 1) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hcl0 : T.closing 1 T.z = 0 := by simp [Branch.closing]
    have hinv : (0 : ℝ) < U⁻¹ := inv_pos.mpr hU
    linarith
  have hq2 : 2 ≤ q := by omega
  have hd1 : 1 ≤ d := by omega
  let R := branchTrial T q
  let dP : Lines d → V d := fun s => R.P 1 s - R.P q s
  let lenq : Lines d → ℝ := fun s => ‖dP s‖
  let uq : Lines d → V d := fun s => (lenq s)⁻¹ • dP s
  let R' := closedBranchTrial T q
  have g := branchTrial_germs hd hq hU hB hclose hflat
  have hP1_s : ContDiffAt ℝ ∞ (R.P 1) 0 := g.P 1 ⟨le_rfl, hq⟩
  have hPq_s : ContDiffAt ℝ ∞ (R.P q) 0 := g.P q ⟨hq, le_rfl⟩
  have hu0_s : ContDiffAt ℝ ∞ (R.u 0) 0 := g.u 0 (Nat.zero_le q)
  have huq_s : ContDiffAt ℝ ∞ (R.u q) 0 := g.u q le_rfl
  have hlq_s : ContDiffAt ℝ ∞ (R.l q) 0 := g.l q ⟨hq, le_rfl⟩
  have hdP_s : ContDiffAt ℝ ∞ dP 0 := hP1_s.sub hPq_s
  have hlq0_pos : 0 < R.l q 0 := g.pos q ⟨hq, le_rfl⟩
  -- Step 1: `Match n` between `dP`, `lenq`, `uq` and `R.l q • R.u q`, `R.l q`, `R.u q`, `R.u 0`
  have hm_edge_q : Match n dP (fun s => R.l q s • R.u q s) := by
    refine ⟨hdP_s, hlq_s.smul huq_s, ?_⟩
    simpa [dP] using g.edge q ⟨hq, le_rfl⟩
  have hm_close : Match n (R.u q) (R.u 0) := ⟨huq_s, hu0_s, g.close⟩
  have hm_unit_q : Match n (fun s => ⟪R.u q s, R.u q s⟫) (fun _ => 1) :=
    ⟨huq_s.inner ℝ huq_s, contDiffAt_const, g.unit q le_rfl⟩
  have hm_dP_sq : Match n (fun s => ‖dP s‖ ^ 2) (fun s => R.l q s * R.l q s) := by
    have hdot := hm_edge_q.dot hm_edge_q
    have hlhs : (fun s => ⟪dP s, dP s⟫) = fun s => ‖dP s‖ ^ 2 :=
      funext fun s => real_inner_self_eq_norm_sq (dP s)
    have hrhs : (fun s => ⟪R.l q s • R.u q s, R.l q s • R.u q s⟫) =
        fun s => (R.l q s * R.l q s) * ⟪R.u q s, R.u q s⟫ :=
      funext fun s => by rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hlhs, hrhs] at hdot
    have hm_prod := (Match.refl (hlq_s.mul hlq_s)).smul hm_unit_q
    simpa [smul_eq_mul, mul_one] using hdot.trans hm_prod
  have hdP0_sq : ‖dP 0‖ ^ 2 = R.l q 0 * R.l q 0 := hm_dP_sq.eqs.1
  have hlenq0 : lenq 0 = R.l q 0 := by
    dsimp only [lenq]
    nlinarith [norm_nonneg (dP 0), hlq0_pos]
  have hlenq0_pos : 0 < lenq 0 := hlenq0.symm ▸ hlq0_pos
  have hdP_sq_s : ContDiffAt ℝ ∞ (fun s => ‖dP s‖ ^ 2) 0 := hdP_s.norm_sq ℝ
  have hlenq_s : ContDiffAt ℝ ∞ lenq 0 := by
    have heq : lenq = fun s => Real.sqrt (‖dP s‖ ^ 2) :=
      funext fun s => (Real.sqrt_sq (norm_nonneg (dP s))).symm
    rw [heq]
    exact hdP_sq_s.sqrt (by rw [hdP0_sq]; positivity)
  have hm_lenq : Match n lenq (R.l q) := by
    have hsqrt_at : ContDiffAt ℝ ∞ Real.sqrt (‖dP 0‖ ^ 2) :=
      contDiffAt_id.sqrt (by rw [hdP0_sq]; exact (mul_pos hlq0_pos hlq0_pos).ne')
    have hms := hm_dP_sq.map hsqrt_at
    have hlhs : (fun s => Real.sqrt (‖dP s‖ ^ 2)) = lenq :=
      funext fun s => Real.sqrt_sq (norm_nonneg (dP s))
    rw [hlhs] at hms
    have hlq_ev_pos : ∀ᶠ s in 𝓝 0, 0 < R.l q s :=
      hlq_s.continuousAt.eventually (lt_mem_nhds hlq0_pos)
    have hev : (fun s => Real.sqrt (R.l q s * R.l q s)) =ᶠ[𝓝 0] R.l q :=
      hlq_ev_pos.mono fun s hs => Real.sqrt_mul_self hs.le
    exact hms.trans (Match.germ hms.right hev)
  have huq_s : ContDiffAt ℝ ∞ uq 0 := (hlenq_s.inv hlenq0_pos.ne').smul hdP_s
  have hm_uq_q : Match n uq (R.u q) := by
    have hinv_at : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹) (lenq 0) :=
      contDiffAt_id.inv hlenq0_pos.ne'
    have hmi := hm_lenq.map hinv_at
    have hms := hmi.smul hm_edge_q
    have hlq_ev_pos : ∀ᶠ s in 𝓝 0, 0 < R.l q s :=
      hlq_s.continuousAt.eventually (lt_mem_nhds hlq0_pos)
    have hev : (fun s => (R.l q s)⁻¹ • (R.l q s • R.u q s)) =ᶠ[𝓝 0] R.u q :=
      hlq_ev_pos.mono fun s hs => by
        dsimp only
        rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    exact hms.trans (Match.germ hms.right hev)
  have hm_uq_0 : Match n uq (R.u 0) := hm_uq_q.trans hm_close
  have huq0_eq : uq 0 = R.u 0 0 := hm_uq_0.eqs.1
  have huq0_eq_q : uq 0 = R.u q 0 := hm_uq_q.eqs.1
  have hlast_uq0 : last (uq 0) ≠ 0 := by rw [huq0_eq]; exact g.nz
  have hlast_uq_s : ContDiffAt ℝ ∞ (fun s => last (uq s)) 0 := by
    simpa [Function.comp_def, rear_apply] using (rear d).contDiff.contDiffAt.comp 0 huq_s
  have hdrop_uq_s : ContDiffAt ℝ ∞ (fun s => dropLast (uq s)) 0 := by
    simpa [Function.comp_def, front_apply] using (front d).contDiff.contDiffAt.comp 0 huq_s
  have hdropP1_s : ContDiffAt ℝ ∞ (fun s => dropLast (R.P 1 s)) 0 := by
    simpa [Function.comp_def, front_apply] using (front d).contDiff.contDiffAt.comp 0 hP1_s
  have hlastP1_s : ContDiffAt ℝ ∞ (fun s => last (R.P 1 s)) 0 := by
    simpa [Function.comp_def, rear_apply] using (rear d).contDiff.contDiffAt.comp 0 hP1_s
  have ha'_s : ContDiffAt ℝ ∞ R'.a 0 := (hlast_uq_s.inv hlast_uq0).smul hdrop_uq_s
  have hb'_s : ContDiffAt ℝ ∞ R'.b 0 := hdropP1_s.sub (hlastP1_s.smul ha'_s)
  -- Step 2: `Match n R'.a R.a` and `Match n R'.b R.b`, hence identical `fderiv` at `0`!
  have hm_a : Match n R'.a R.a := by
    have hinv_at : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹) (last (uq 0)) :=
      contDiffAt_id.inv hlast_uq0
    have hm_inv_last := hm_uq_0.final_coord.map hinv_at
    have hm_1 : Match n R'.a (fun s => (last (R.u 0 s))⁻¹ • dropLast (R.u 0 s)) :=
      hm_inv_last.smul hm_uq_0.drop
    have hdrop0_s : ContDiffAt ℝ ∞ (fun s => dropLast (R.u 0 s)) 0 := by
      simpa [Function.comp_def, front_apply] using (front d).contDiff.contDiffAt.comp 0 hu0_s
    have hlast0_s : ContDiffAt ℝ ∞ (fun s => last (R.u 0 s)) 0 := by
      simpa [Function.comp_def, rear_apply] using (rear d).contDiff.contDiffAt.comp 0 hu0_s
    have hm_ang : Match n (fun s => dropLast (R.u 0 s)) (fun s => last (R.u 0 s) • R.a s) :=
      ⟨hdrop0_s, hlast0_s.smul g.a, g.angle⟩
    have hm_2 := (Match.refl (hlast0_s.inv g.nz)).smul hm_ang
    have hlast0_ev : ∀ᶠ s in 𝓝 0, last (R.u 0 s) ≠ 0 :=
      hlast0_s.continuousAt.eventually_ne g.nz
    have hev : (fun s => (last (R.u 0 s))⁻¹ • (last (R.u 0 s) • R.a s)) =ᶠ[𝓝 0] R.a :=
      hlast0_ev.mono fun s hs => by
        dsimp only
        rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    exact hm_1.trans (hm_2.trans (Match.germ hm_2.right hev))
  have hm_b : Match n R'.b R.b := by
    have hm_1 : Match n R'.b (fun s => dropLast (R.P 1 s) - last (R.P 1 s) • R.a s) :=
      (Match.refl hdropP1_s).sub ((Match.refl hlastP1_s).smul hm_a)
    have hm_base : Match n (fun s => dropLast (R.P 1 s))
        (fun s => R.b s + last (R.P 1 s) • R.a s) :=
      ⟨hdropP1_s, g.b.add (hlastP1_s.smul g.a), g.base⟩
    have hm_2 := hm_base.sub (Match.refl (hlastP1_s.smul g.a))
    simpa [R, add_sub_cancel_right] using hm_1.trans hm_2
  have hinv' : Function.Bijective (fderiv ℝ (fun s => (R'.a s, R'.b s)) 0) := by
    have hfa : fderiv ℝ R'.a 0 = fderiv ℝ R.a 0 := match_fderiv_eq hn hm_a
    have hfb : fderiv ℝ R'.b 0 = fderiv ℝ R.b 0 := match_fderiv_eq hn hm_b
    have hd' : HasFDerivAt (fun s => (R'.a s, R'.b s))
        ((fderiv ℝ R'.a 0).prod (fderiv ℝ R'.b 0)) 0 :=
      (ha'_s.differentiableAt (by simp)).hasFDerivAt.prodMk
        (hb'_s.differentiableAt (by simp)).hasFDerivAt
    have hd0 : HasFDerivAt (fun s => (R.a s, R.b s))
        ((fderiv ℝ R.a 0).prod (fderiv ℝ R.b 0)) 0 :=
      (g.a.differentiableAt (by simp)).hasFDerivAt.prodMk
        (g.b.differentiableAt (by simp)).hasFDerivAt
    rw [hd'.fderiv, hfa, hfb, ← hd0.fderiv]
    exact g.invertible
  -- Step 3: Verify smoothness and `same (n + 1)` exact identities for `R'`
  have hu'_s : ∀ i ≤ q, ContDiffAt ℝ ∞ (R'.u i) 0 := fun i hi => by
    dsimp only [R', closedBranchTrial]
    by_cases h0q : i = 0 ∨ i = q
    · simp only [h0q, ↓reduceIte]; exact huq_s
    · simp only [h0q, ↓reduceIte]; exact g.u i hi
  have hl'_s : ∀ i ∈ Icc 1 q, ContDiffAt ℝ ∞ (R'.l i) 0 := fun i hi => by
    dsimp only [R', closedBranchTrial]
    by_cases hiq : i = q
    · simp only [hiq, ↓reduceIte]; exact hlenq_s
    · simp only [hiq, ↓reduceIte]; exact g.l i hi
  have hlenq_ev_pos : ∀ᶠ s in 𝓝 0, 0 < lenq s :=
    hlenq_s.continuousAt.eventually (lt_mem_nhds hlenq0_pos)
  have hslice_c : ContinuousAt (branchSlice T) 0 := (branchSlice_smooth T).continuous.continuousAt
  have hunit' : ∀ i ≤ q, same (n + 1) (fun s => ⟪R'.u i s, R'.u i s⟫) (fun _ => 1) := fun i hi => by
    dsimp only [R', closedBranchTrial]
    by_cases h0q : i = 0 ∨ i = q
    · simp only [h0q, ↓reduceIte]
      have hev : (fun s => ⟪uq s, uq s⟫) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
        hlenq_ev_pos.mono fun s hs => by
          dsimp only [uq, lenq] at hs ⊢
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            ← mul_assoc, ← sq, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]
      exact (Match.germ (j := n + 1) (huq_s.inner ℝ huq_s) hev).eqs
    · simp only [h0q, ↓reduceIte]
      have hev := hslice_c.eventually (by rw [branchSlice_zero]; exact hB.u_unit hd1 i hi)
      exact (Match.germ (j := n + 1) ((g.u i hi).inner ℝ (g.u i hi)) hev).eqs
  have hclose' : same (n + 1) (R'.u q) (R'.u 0) := by
    have heq : R'.u q = R'.u 0 := by funext s; simp [R', closedBranchTrial]
    rw [heq]
    exact (Match.refl (j := n + 1) (hu'_s 0 (Nat.zero_le q))).eqs
  have hangle' : same (n + 1) (fun s => dropLast (R'.u 0 s))
      (fun s => last (R'.u 0 s) • R'.a s) := by
    have hlast_ev : ∀ᶠ s in 𝓝 0, last (uq s) ≠ 0 :=
      hlast_uq_s.continuousAt.eventually_ne hlast_uq0
    have hev : (fun s => dropLast (R'.u 0 s)) =ᶠ[𝓝 0] fun s => last (R'.u 0 s) • R'.a s :=
      hlast_ev.mono fun s hs => by
        simp only [R', closedBranchTrial, true_or, ↓reduceIte]
        rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
    exact (Match.germ (j := n + 1) ((front d).contDiff.contDiffAt.comp 0 (hu'_s 0 (Nat.zero_le q)))
      hev).eqs
  have hbase' : same (n + 1) (fun s => dropLast (R'.P 1 s))
      (fun s => R'.b s + last (R'.P 1 s) • R'.a s) := by
    have heq : (fun s => dropLast (R'.P 1 s)) = fun s => R'.b s + last (R'.P 1 s) • R'.a s := by
      funext s; simp [R', closedBranchTrial]
    rw [heq]
    have hsmooth : ContDiffAt ℝ ∞ (fun s => R'.b s + last (R'.P 1 s) • R'.a s) 0 :=
      hb'_s.add (hlastP1_s.smul ha'_s)
    exact (Match.refl (j := n + 1) hsmooth).eqs
  have hedge' : ∀ i ∈ Icc 1 q,
      same (n + 1) (fun s => R'.P (if i = q then 1 else i + 1) s - R'.P i s)
        (fun s => R'.l i s • R'.u i s) := fun i hi => by
    by_cases hiq : i = q
    · have hev : dP =ᶠ[𝓝 0] fun s => R'.l q s • R'.u q s :=
        hlenq_ev_pos.mono fun s hs => by
          dsimp only [R', closedBranchTrial]
          simp only [or_true, ↓reduceIte]
          change dP s = lenq s • ((lenq s)⁻¹ • dP s)
          rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      rw [ite_eq_left hiq, hiq]
      exact (Match.germ (j := n + 1) hdP_s hev).eqs
    · have hi0 : i ≠ 0 := by have := hi.1; omega
      have hi1 : i + 1 ∈ Icc 1 q := ⟨by omega, by have := hi.2; omega⟩
      have hstep := (hB.2.2.2 (i + 1) hi1).2.2.2.2.2.2.2.2.2.2
      have hev0 := hslice_c.eventually (by rw [branchSlice_zero]; exact hstep)
      have hev : (fun s => R'.P (i + 1) s - R'.P i s) =ᶠ[𝓝 0] fun s => R'.l i s • R'.u i s :=
        hev0.mono fun s hs => by
          have hne1 : i + 1 ≠ 1 := by have := hi.1; omega
          have hp := hs.2.1
          rw [ite_eq_right hne1, Nat.add_sub_cancel] at hp
          simp only [R', closedBranchTrial, hi0, hiq, or_self, ↓reduceIte]
          change T.P (i + 1) (branchSlice T s) - T.P i (branchSlice T s) =
            (if i = q then T.closing q (branchSlice T s) else T.l i (branchSlice T s)) •
              T.u i (branchSlice T s)
          rw [ite_eq_right hiq, hp, add_sub_cancel_left]
      rw [ite_eq_right hiq]
      have hsub_s : ContDiffAt ℝ ∞ (fun s => R'.P (i + 1) s - R'.P i s) 0 :=
        (g.P (i + 1) hi1).sub (g.P i hi)
      exact (Match.germ (j := n + 1) hsub_s hev).eqs
  -- Step 4: Normal equations to order `(n + 1) - 1 = n` (the extra degree!)
  have hm_u_all : ∀ j ≤ q, Match n (R'.u j) (R.u j) := fun j hj => by
    dsimp only [R', closedBranchTrial]
    by_cases hj0 : j = 0
    · subst hj0; simp only [true_or, ↓reduceIte]; exact hm_uq_0
    · by_cases hjq : j = q
      · subst hjq; simp only [or_true, ↓reduceIte]; exact hm_uq_q
      · simp only [hj0, hjq, or_self, ↓reduceIte]; exact Match.refl (g.u j hj)
  have hnormal' : ∀ i ∈ Icc 1 q, ∀ k : Fin (2 * (d - 1)),
      same ((n + 1) - 1)
        (fun s => ⟪R'.jump i s, fderiv ℝ (R'.P i) s (axis k)⟫) (fun _ => 0) := by
    intro i hi k
    rw [Nat.add_sub_cancel]
    have hm_jump : Match n (R'.jump i) (R.jump i) :=
      (hm_u_all (i - 1) ((Nat.sub_le i 1).trans hi.2)).sub (hm_u_all i hi.2)
    have htan_s : ContDiffAt ℝ ∞ (fun s => fderiv ℝ (R.P i) s (axis k)) 0 :=
      ((g.P i hi).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hm_dot := hm_jump.dot (Match.refl htan_s)
    have hm_zero : Match n (fun s => ⟪R.jump i s, fderiv ℝ (R.P i) s (axis k)⟫) (fun _ => 0) :=
      Match.germ (((g.u (i - 1) ((Nat.sub_le i 1).trans hi.2)).sub (g.u i hi.2)).inner ℝ htan_s)
        (branchTrial_normal_germ hB i hi k)
    exact (hm_dot.trans hm_zero).eqs
  -- Step 5: Contact ranks from `g.contacts_of_normal` (since `R'.P = R.P`)
  have hs1 : ∀ i ∈ Icc 1 q, ∀ k, same 1
      (fun s => ⟪R.jump i s, fderiv ℝ (R.P i) s (axis k)⟫) (fun _ => 0) := fun i hi k => by
    have hJ : ContDiffAt ℝ ∞ (R.jump i) 0 :=
      (g.u (i - 1) ((Nat.sub_le i 1).trans hi.2)).sub (g.u i hi.2)
    have ht := (g.P i hi).fderiv_right (m := ∞) (by simp)
    exact (Match.germ (hJ.inner ℝ (ht.clm_apply contDiffAt_const))
      (branchTrial_normal_germ hB i hi k)).eqs
  have hrank' : ∀ i ∈ Icc 1 q,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (R'.P i) 0).toLinearMap) = d - 1 :=
    (g.contacts_of_normal hq hn hs1).rank
  have hpos' : ∀ i ∈ Icc 1 q, 0 < R'.l i 0 := fun i hi => by
    dsimp only [R', closedBranchTrial]
    by_cases hiq : i = q
    · subst hiq; simp only [↓reduceIte]; exact hlenq0_pos
    · simp only [hiq, ↓reduceIte]; exact g.pos i hi
  have hjump' : ∀ i ∈ Icc 1 q, 0 < ‖R'.jump i 0‖ ^ 2 := fun i hi => by
    have hjeq : R'.jump i 0 = R.jump i 0 :=
      ((hm_u_all (i - 1) ((Nat.sub_le i 1).trans hi.2)).sub (hm_u_all i hi.2)).eqs.1
    rw [hjeq]
    exact g.jump i hi
  have hv : Valid q (n + 1) R' :=
    ⟨ha'_s, hb'_s, hu'_s, g.P, hl'_s, hunit', hclose', hangle', hbase',
      by simp only [R', closedBranchTrial, true_or, ↓reduceIte]; exact hlast_uq0,
      hinv', hedge', hnormal', hpos', hjump', hrank'⟩
  exact hv.feasible hq (by omega)

/-- Sharp box nonvanishing (`Proposition thm:closing` + `box_nonvanish`):
infeasibility at order `n + 1` ALREADY forces nonvanishing of some grid directional
derivative of order `≤ n`! -/
theorem box_nonvanish_succ (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n) (hU : 0 < U)
    (hfail : ¬ feasible d q (n + 1)) (hB : box T q n U) (hclose : U⁻¹ ≤ T.closing q T.z) :
    ∃ j ≤ n, ∃ v, grid d n v ∧ ∃ i : Fin d,
      let D := iteratedFDeriv ℝ j (T.defect q) T.z (fun _ => ‖v‖⁻¹ • v)
      D.1 i ≠ 0 ∨ D.2 i ≠ 0 := by
  by_contra! h
  have hz : ∀ j ≤ n, ∀ v, grid d n v → ∀ i : Fin d,
      let D := iteratedFDeriv ℝ j (T.defect q) T.z (fun _ => ‖v‖⁻¹ • v)
      D.1 i = 0 ∧ D.2 i = 0 := fun j hj v hv i => by
    have hi := h j hj v hv i
    exact ⟨not_not.mp fun h1 => hi (Or.inl h1), not_not.mp fun h2 => hi (Or.inr h2)⟩
  have hflat : same n (fun s => T.defect q (branchSlice T s)) (fun _ => (0, 0)) :=
    branchSlice_defect_flat hd hq hn hB hz
  exact hfail (branchTrial_closing_feasible hd hq hn hU hB hclose hflat)

/-- Sharp box-exponent theorem: infeasibility at order `n + 1` ALREADY makes
`Jet.exponents d q n` nonempty! -/
theorem exponents_nonempty_of_failure_succ {d q n : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hfail : ¬ feasible d q (n + 1)) : (exponents d q n).Nonempty := by
  let U₀ : ℝ := ((100 + d + q + n : ℕ) : ℝ)
  have hU₀ : 2 ≤ U₀ := by dsimp only [U₀]; exact_mod_cast (show 2 ≤ 100 + d + q + n by omega)
  let S : Set (Fin 2 → ℝ) :=
    {p | U₀ ≤ p 0 ∧ ∃ v : BoxIdx d q n → ℝ, BoxPred hq hn (p 0) v ∧ p 1 = defectMax hd hn v}
  have hS : RealQE.IsSemialg S := boxPred_semialg hd hq hn U₀
  have hmono : ∀ U₁ U₂ y, U₀ ≤ U₁ → U₁ ≤ U₂ → ![U₁, y] ∈ S → ![U₂, y] ∈ S := by
    intro U₁ U₂ y h1 h12 ⟨_, v, hv, hy⟩
    exact ⟨h1.trans h12, v, boxPred_mono (by linarith) h12 hv, hy⟩
  have hpos : ∀ U ≥ U₀, ∃ δ > 0, ∀ y, ![U, y] ∈ S → δ ≤ y := by
    intro U hU
    let K : Set (BoxIdx d q n → ℝ) := {v | BoxPred hq hn U v}
    by_cases hne : K.Nonempty
    · have hK : IsCompact K := boxPred_isCompact hd hq hn hU
      obtain ⟨v₀, hv₀K, hmin⟩ := hK.exists_isMinOn hne (defectMax_continuous hd hn).continuousOn
      have hpos0 : 0 < defectMax hd hn v₀ := by
        obtain ⟨T, hTz, hB, hclose, _, _, _, _, _, _, _, hd1, hd2⟩ :=
          branch_of_boxPred hd hq hn (by linarith) hv₀K
        obtain ⟨r, hrn, w, hwg, i, hD⟩ := box_nonvanish_succ hd hq hn (by linarith) hfail hB hclose
        obtain ⟨a, ha⟩ := grid_exists_vec hwg
        have hdef_s : ContDiffAt ℝ ∞ (T.defect q) T.z := hB.defect_smooth (by omega) hq
        have hshift_def : ContDiffAt ℝ ∞ (fun h => T.defect q (T.z + h)) 0 := by
          have h0 : ContDiffAt ℝ ∞ (T.defect q) (T.z + 0) := by simpa using hdef_s
          exact h0.comp 0 (contDiffAt_const.add contDiffAt_id)
        let unitW : Input d := ‖gridToInput a‖⁻¹ • gridToInput a
        obtain ⟨hc1, hc2⟩ := defect_iteratedFDeriv_coord hdef_s r unitW i
        have hd1_s : ContDiffAt ℝ ∞ (fun h => (T.defect q (T.z + h)).1 i) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp 0 hshift_def.fst
        have hd2_s : ContDiffAt ℝ ∞ (fun h => (T.defect q (T.z + h)).2 i) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp 0 hshift_def.snd
        rw [← ha] at hD
        rcases hD with h1 | h2
        · let idx : GridIdx d n := (⟨r, Nat.lt_succ_of_le hrn⟩, a, i, false)
          have hent : defectEntry v₀ idx =
              (iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => unitW)).1 i := by
            dsimp only [defectEntry, idx]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hc1, ← iteratedFDeriv_evalJet_diag (vdef1 v₀ i) hrn unitW, hd1 i]
            exact congrArg (fun D => D (fun _ => unitW)) ((evalJet_taylorJet hd1_s).2.2 r hrn)
          have hle : |defectEntry v₀ idx| ≤ defectMax hd hn v₀ :=
            Finset.le_sup' (f := fun j => |defectEntry v₀ j|) (Finset.mem_univ idx)
          rw [hent] at hle
          exact lt_of_lt_of_le (abs_pos.mpr h1) hle
        · let idx : GridIdx d n := (⟨r, Nat.lt_succ_of_le hrn⟩, a, i, true)
          have hent : defectEntry v₀ idx =
              (iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => unitW)).2 i := by
            dsimp only [defectEntry, idx]
            simp only [↓reduceIte]
            rw [hc2, ← iteratedFDeriv_evalJet_diag (vdef2 v₀ i) hrn unitW, hd2 i]
            exact congrArg (fun D => D (fun _ => unitW)) ((evalJet_taylorJet hd2_s).2.2 r hrn)
          have hle : |defectEntry v₀ idx| ≤ defectMax hd hn v₀ :=
            Finset.le_sup' (f := fun j => |defectEntry v₀ j|) (Finset.mem_univ idx)
          rw [hent] at hle
          exact lt_of_lt_of_le (abs_pos.mpr h2) hle
      exact ⟨defectMax hd hn v₀, hpos0, fun y ⟨_, v, hv, hy⟩ => by
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hy
        exact hy.symm ▸ hmin hv⟩
    · refine ⟨1, zero_lt_one, fun y ⟨_, v, hv, _⟩ => (hne ⟨v, hv⟩).elim⟩
  obtain ⟨Alo, hAlo, hlower⟩ := RealQE.semialg_poly_lower hS hU₀ hmono hpos
  obtain ⟨Aup, hAup, hupper⟩ := box_upper_exponent hd hq n
  let A := max Aup Alo
  refine ⟨A, le_trans hAup (le_max_left _ _), fun U hU T hB => ⟨fun f hf => ?_, fun hclose => ?_⟩⟩
  · have hU1 : 1 ≤ U := le_trans (by linarith : (1 : ℝ) ≤ U₀) hU
    exact bounded_mono (pow_le_pow_right₀ hU1 (le_max_left _ _)) (hupper U hU T hB f hf)
  · have hU1 : 1 ≤ U := le_trans (by linarith : (1 : ℝ) ≤ U₀) hU
    obtain ⟨v, hv, hent⟩ := boxPred_of_branch hd hq hn (by linarith) hB hclose
    have hmem : ![U, defectMax hd hn v] ∈ S := ⟨hU, v, hv, rfl⟩
    have hlb : (U ^ Alo)⁻¹ ≤ defectMax hd hn v := hlower U hU (defectMax hd hn v) hmem
    have hlbA : (U ^ A)⁻¹ ≤ defectMax hd hn v :=
      le_trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hU1 (le_max_right _ _))) hlb
    obtain ⟨idx, _, hmax⟩ := Finset.exists_mem_eq_sup' (gridIdx_nonempty hd hn)
      (fun j => |defectEntry v j|)
    unfold defectMax at hlbA
    rw [hmax] at hlbA
    rcases idx with ⟨⟨r, hr⟩, a, i, b⟩
    have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
    refine ⟨r, hrn, gridToInput a, gridToInput_grid hd a, i, ?_⟩
    have he := hent (⟨r, hr⟩, a, i, b)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at he
      left; rwa [← he]
    · simp only [↓reduceIte] at he
      right; rwa [← he]

/-- The paper's sharp default smooth jet index `max 1 (N(d, q) - 1)` (`main.tex:330, 382, 2430`). -/
def sharpIndex (d q : ℕ) : ℕ := max 1 (index d q - 1)

theorem sharpIndex_pos (d q : ℕ) : 1 ≤ sharpIndex d q := le_max_left 1 _

theorem sharpIndex_le_index {d q : ℕ} (hf : (failures d q).Nonempty) :
    sharpIndex d q ≤ index d q := by
  have h1 : 1 ≤ index d q := (Nat.sInf_mem hf).1
  unfold sharpIndex
  omega

/-- For period `q = 2`, the sharp default index equals `1` (while `Jet.index d 2 = 2`). -/
theorem sharpIndex_two {d : ℕ} (hd : 2 ≤ d) : sharpIndex d 2 = 1 := by
  unfold sharpIndex
  rw [two_index hd]
  decide

theorem sharpIndex_one (d : ℕ) : sharpIndex d 1 = 1 := by
  have hf : (failures d 1).Nonempty := ⟨1, le_rfl, one_infeasible d 1⟩
  have h1 : 1 ≤ index d 1 := (Nat.sInf_mem hf).1
  have hle : index d 1 ≤ 1 := Nat.sInf_le ⟨le_rfl, one_infeasible d 1⟩
  unfold sharpIndex
  omega

theorem exponents_nonempty_sharp {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hf : (failures d q).Nonempty) : (exponents d q (sharpIndex d q)).Nonempty := by
  have hmem : index d q ∈ failures d q := Nat.sInf_mem hf
  rcases (show index d q = 1 ∨ 2 ≤ index d q by have := hmem.1; omega) with h1 | h2
  · have hs : sharpIndex d q = 1 := by unfold sharpIndex; omega
    rw [hs]
    exact exponents_nonempty_of_failure hd hq le_rfl (h1 ▸ hmem.2)
  · have hs : sharpIndex d q = index d q - 1 := by unfold sharpIndex; omega
    have hs1 : 1 ≤ sharpIndex d q := by omega
    have hsucc : sharpIndex d q + 1 = index d q := by omega
    exact exponents_nonempty_of_failure_succ hd hq hs1 (hsucc.symm ▸ hmem.2)

theorem powerOf_index (d q : ℕ) : powerOf d q (index d q) = power d q := rfl

def sharpPower (d q : ℕ) : ℕ := powerOf d q (sharpIndex d q)

/-- Sharp-index termination predicate (`sharpIndex d q = max 1 (index d q - 1)`). -/
def SharpTerminates (d : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (failures d q).Nonempty ∧ (exponents d q (sharpIndex d q)).Nonempty

theorem sharpTerminates_of_failures {d : ℕ} (hd : 2 ≤ d)
    (h : ∀ q : ℕ, 1 ≤ q → (failures d q).Nonempty) : SharpTerminates d :=
  fun q hq => ⟨h q hq, exponents_nonempty_sharp hd hq (h q hq)⟩

theorem sharpTerminates_of_terminates {d : ℕ} (hd : 2 ≤ d) (h : Terminates d) :
    SharpTerminates d :=
  sharpTerminates_of_failures hd fun q hq => (h q hq).1

end Jet

/-! ## Parameterized & Sharp-Index Smooth Rates for Arbitrary Remainders -/

def complexityOf (d : ℕ) (idx : ℕ → ℕ) (M : ℕ → ℕ) (L : ℕ) : ℝ :=
  sSup ((fun q => complexityTerm M (idx q) (Jet.powerOf d q (idx q)) L) '' Icc 1 L)

def psiOf (d : ℕ) (idx : ℕ → ℕ) (M : ℕ → ℕ) (β : ℝ) : ℝ → ℕ :=
  saving (complexityOf d idx M) β

def sumCostOf (d : ℕ) (idx : ℕ → ℕ) (M : ℕ → ℕ) (β t : ℝ) (L : ℕ) : ℝ :=
  1 / (L : ℝ) + ∑ q ∈ Finset.Icc 1 L, term M (idx q) (Jet.powerOf d q (idx q)) β t L

def SmoothTubesOf {d : ℕ} (Ω : Set (V d)) (idx : ℕ → ℕ) (M : ℕ → ℕ) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
    TubeBound Ω L (t ^ (-β)) (C / L)
      (fun q => term M (idx q) (Jet.powerOf d q (idx q)) β t L)

def sharpComplexity (d : ℕ) (M : ℕ → ℕ) (L : ℕ) : ℝ :=
  complexityOf d (Jet.sharpIndex d) M L

def sharpPsi (d : ℕ) (M : ℕ → ℕ) (β : ℝ) : ℝ → ℕ :=
  psiOf d (Jet.sharpIndex d) M β

def sharpThreshold (d : ℕ) (M : ℕ → ℕ) (L : ℕ) : ℕ :=
  sSup ((fun q => base M (Jet.sharpIndex d q) L ^
    (4 * Jet.sharpIndex d q * (Jet.sharpPower d q + 3))) '' Icc 1 L)

def sharpSumCost (d : ℕ) (M : ℕ → ℕ) (β t : ℝ) (L : ℕ) : ℝ :=
  sumCostOf d (Jet.sharpIndex d) M β t L

def SmoothTubesSharp {d : ℕ} (Ω : Set (V d)) (M : ℕ → ℕ) (β : ℝ) : Prop :=
  SmoothTubesOf Ω (Jet.sharpIndex d) M β

theorem complexityOf_index (d : ℕ) (M : ℕ → ℕ) (L : ℕ) :
    complexityOf d (Jet.index d) M L = complexity d M L := rfl

theorem psiOf_index (d : ℕ) (M : ℕ → ℕ) (β : ℝ) :
    psiOf d (Jet.index d) M β = psi d M β := rfl

theorem sumCostOf_index (d : ℕ) (M : ℕ → ℕ) (β t : ℝ) (L : ℕ) :
    sumCostOf d (Jet.index d) M β t L = sumCost d M β t L := rfl

theorem psiOf_tendsto (d : ℕ) (idx : ℕ → ℕ) (M : ℕ → ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (psiOf d idx M β) atTop atTop :=
  saving_tendsto (complexityOf d idx M) hβ

theorem sharpPsi_tendsto (d : ℕ) (M : ℕ → ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (sharpPsi d M β) atTop atTop :=
  psiOf_tendsto d (Jet.sharpIndex d) M hβ

theorem complexityOf_le_iff {d L : ℕ} {idx : ℕ → ℕ} {M : ℕ → ℕ} {x : ℝ} (hL : 1 ≤ L) :
    complexityOf d idx M L ≤ x ↔
      ∀ q ∈ Icc 1 L, complexityTerm M (idx q) (Jet.powerOf d q (idx q)) L ≤ x := by
  let f := fun q => complexityTerm M (idx q) (Jet.powerOf d q (idx q)) L
  have hb : BddAbove (f '' Icc 1 L) := ((Set.finite_Icc 1 L).image f).bddAbove
  have hn : (f '' Icc 1 L).Nonempty := (Set.nonempty_Icc.mpr hL).image f
  exact ⟨fun h q hq => (le_csSup hb (mem_image_of_mem f hq)).trans h,
    fun h => csSup_le hn fun _ ⟨q, hq, he⟩ => he ▸ h q hq⟩

theorem sum_from_tubes_of_index {d : ℕ} {Ω : Set (V d)} {idx : ℕ → ℕ} {M : ℕ → ℕ}
    {β : ℝ} {R : ℝ → ℝ} (hΩ : Domain Ω)
    (h : InfimumBound d R (dynamicCost Ω β))
    (hg : SmoothTubesOf Ω idx M β) :
    InfimumBound d R (sumCostOf d idx M β) := by
  obtain ⟨K, hK, hh⟩ := dynamic_each h
  obtain ⟨C, hC, hg⟩ := hg
  apply infimum_of_each
  refine ⟨K * (1 + C), by positivity, ?_⟩
  filter_upwards [hh, hg, eventually_gt_atTop 0] with t hr ht _
  intro L hL
  rw [mul_assoc]
  apply (hr L hL).trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  have hh' := (ht L hL).integral hΩ
  have hs : 0 ≤ ∑ q ∈ Finset.Icc 1 L,
      term M (idx q) (Jet.powerOf d q (idx q)) β t L := by unfold term; positivity
  unfold dynamicCost sumCostOf
  rw [mul_add, add_mul, one_mul, mul_one_div]
  nlinarith

theorem optimized_of_index {d : ℕ} {idx : ℕ → ℕ} {M : ℕ → ℕ} {β : ℝ} {R : ℝ → ℝ}
    (hM : ∀ k, 2 ≤ M k) (hβ : 0 < β) (hidx_pos : ∀ q, 1 ≤ q → 1 ≤ idx q)
    (h : InfimumBound d R (sumCostOf d idx M β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      |R t| ≤ C * t ^ (d - 1) / (psiOf d idx M β t : ℝ) := by
  obtain ⟨C, hC, hR⟩ := h
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [hR, eventually_gt_atTop 0,
    (psiOf_tendsto d idx M hβ).eventually (eventually_ge_atTop 2)] with t hr ht hL
  have hq := saving_qualifies hL
  have hb : BddBelow (sumCostOf d idx M β t '' admissibleTimes t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨L, _, rfl⟩
    unfold sumCostOf term
    positivity
  have hi := csInf_le hb (mem_image_of_mem _ hq.1)
  have hL1 : 1 ≤ psiOf d idx M β t := le_trans (by decide : 1 ≤ 2) hL
  have hL_pos : (0 : ℝ) < (psiOf d idx M β t : ℝ) := by exact_mod_cast (by omega : 0 < psiOf d idx M β t)
  have hL_ge1 : (1 : ℝ) ≤ (psiOf d idx M β t : ℝ) := by exact_mod_cast hL1
  have hsum : (∑ q ∈ Finset.Icc 1 (psiOf d idx M β t),
      term M (idx q) (Jet.powerOf d q (idx q)) β t (psiOf d idx M β t)) ≤
      1 / (psiOf d idx M β t : ℝ) ^ 11 := by
    calc _ ≤ ∑ _q ∈ Finset.Icc 1 (psiOf d idx M β t), 1 / (psiOf d idx M β t : ℝ) ^ 12 := by
          refine Finset.sum_le_sum fun q hqm => ?_
          have hq' := Finset.mem_Icc.mp hqm
          exact term_bound hM hL1 (hidx_pos q hq'.1) ht
            ((complexityOf_le_iff hL1).mp hq.2 q hq')
      _ = 1 / (psiOf d idx M β t : ℝ) ^ 11 := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
          field_simp
  have hpow : (psiOf d idx M β t : ℝ) ≤ (psiOf d idx M β t : ℝ) ^ 11 :=
    le_self_pow₀ hL_ge1 (by decide)
  have hc : sumCostOf d idx M β t (psiOf d idx M β t) ≤ 2 / (psiOf d idx M β t : ℝ) := by
    have hh := hsum.trans (one_div_le_one_div_of_le (by linarith) hpow)
    unfold sumCostOf
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
    gcongr
  calc |R t|
      ≤ C * (2 / (psiOf d idx M β t : ℝ)) * t ^ (d - 1) :=
        (div_le_iff₀ (pow_pos ht (d - 1))).mp
          (hr.trans (mul_le_mul_of_nonneg_left (hi.trans hc) hC.le))
    _ = C * 2 * t ^ (d - 1) / (psiOf d idx M β t : ℝ) := by
        field_simp

/-- Sharp-index smooth return-tube bounds (`SmoothTubesSharp Ω M β`) proved internally
from `Jet.Terminates d` via `Jet.branchTrial_closing_feasible` (`Proposition thm:closing`). -/
theorem smooth_tubes_sharp {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hj : Jet.Terminates d)
    {M : ℕ → ℕ} (hM : Majorants Ω M) {β : ℝ} (hβ : 0 < β) :
    SmoothTubesSharp Ω M β := by
  have hs := Jet.sharpTerminates_of_terminates hΩ.1 hj
  exact Tubes.smooth_tubes_of_index hΩ (Jet.sharpIndex d)
    (fun q hq => ⟨Jet.sharpIndex_pos d q, (hs q hq).2⟩) hM hβ

/-- Sharp default smooth Theorem D rate (`sharpIndex d q = max 1 (index d q - 1)`) for ANY
remainder `R : ℝ → ℝ` satisfying `InfimumBound d R (dynamicCost Ω β)`. -/
theorem generalRate_sharp_of_infimumBound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hj : Jet.Terminates d) {M : ℕ → ℕ} (hM : Majorants Ω M)
    {β : ℝ} (hβ : 0 < β) {R : ℝ → ℝ} (hr : InfimumBound d R (dynamicCost Ω β)) :
    InfimumBound d R (sharpSumCost d M β) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
        |R t| ≤ C * t ^ (d - 1) / (sharpPsi d M β t : ℝ) := by
  have hsum := sum_from_tubes_of_index hΩ hr (smooth_tubes_sharp hΩ hj hM hβ)
  exact ⟨hsum, optimized_of_index hM.2.1 hβ (fun q _ => Jet.sharpIndex_pos d q) hsum⟩

/-- Alternative smooth Theorem D rate (`Jet.index d q = N(d, q)`, `main.tex:382`) for ANY
remainder `R : ℝ → ℝ` satisfying `InfimumBound d R (dynamicCost Ω β)`. -/
theorem generalRate_alt_of_infimumBound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hj : Jet.Terminates d) {M : ℕ → ℕ} (hM : Majorants Ω M)
    {β : ℝ} (hβ : 0 < β) {R : ℝ → ℝ} (hr : InfimumBound d R (dynamicCost Ω β)) :
    InfimumBound d R (sumCost d M β) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
        |R t| ≤ C * t ^ (d - 1) / (psi d M β t : ℝ) := by
  have hsum := sum_from_tubes hΩ hr (Tubes.smooth_tubes hΩ hj hM hβ)
  exact ⟨hsum, optimized hM.2.1 hβ (fun q hq => (hj q hq).1) hsum⟩

end Weyl
