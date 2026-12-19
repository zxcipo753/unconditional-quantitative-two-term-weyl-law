module

public import TwoTermWeylLawLean.R10DynPacketMid

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate ComplexInnerProductSpace SchwartzMap

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 4: Glued Quasimode, Exact Boundary & PDE Residuals, and Duhamel `L²` Bound -/

/-- Glued multi-hit wavepacket quasimode `vGlued` on `ℝ^{n+1}`. -/
def vGlued {K : ℕ} (fl : ℕ → FlightData n K) (o : Orbit (n + 1)) (N : ℕ)
    (b_star ρ h t : ℝ) (x : V (n + 1)) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), ((chiFlight o N b_star ρ k t : ℝ) : ℂ) * (fl k).θ *
    ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
      freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t x

/-- Exact pointwise time derivative `vtGlued = ∂_t vGlued`. -/
def vtGlued {K : ℕ} (fl : ℕ → FlightData n K) (o : Orbit (n + 1)) (N : ℕ)
    (b_star ρ h t : ℝ) (x : V (n + 1)) : ℂ :=
  ∑ k ∈ Finset.range (N + 1),
    (((deriv (chiFlight o N b_star ρ k) t : ℝ) : ℂ) * (fl k).θ *
      ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t x +
    ((chiFlight o N b_star ρ k t : ℝ) : ℂ) * (fl k).θ *
      ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        (Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x))

theorem vGlued_contDiff {K : ℕ} (fl : ℕ → FlightData n K) (o : Orbit (n + 1)) (N : ℕ)
    (b_star ρ h t : ℝ) :
    ContDiff ℝ ∞ (vGlued fl o N b_star ρ h t) :=
  ContDiff.sum fun k _ => contDiff_const.mul <| ContDiff.sum fun j _ =>
    contDiff_const.mul (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t)

theorem vtGlued_contDiff {K : ℕ} (fl : ℕ → FlightData n K) (o : Orbit (n + 1)) (N : ℕ)
    (b_star ρ h t : ℝ) :
    ContDiff ℝ ∞ (vtGlued fl o N b_star ρ h t) :=
  ContDiff.sum fun k _ =>
    (contDiff_const.mul <| ContDiff.sum fun j _ =>
      contDiff_const.mul (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t)).add
    (contDiff_const.mul <| ContDiff.sum fun j _ =>
      contDiff_const.mul (contDiff_const.mul
        (smooth_lap (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t))))

theorem iteratedFDeriv_const_zero_apply (r : ℕ) (x : V n) :
    iteratedFDeriv ℝ r (fun _ : V n => (0 : ℂ)) x = 0 := by
  cases r with
  | zero => ext m; simp
  | succ r => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]; rfl

/-- Pointwise time derivative of `vGlued`. -/
theorem hasDerivAt_vGlued {K : ℕ} (fl : ℕ → FlightData n K) (o : Orbit (n + 1)) (N : ℕ)
    (b_star ρ : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) (x : V (n + 1)) :
    HasDerivAt (fun s => vGlued fl o N b_star ρ h s x) (vtGlued fl o N b_star ρ h t x) t := by
  unfold vGlued vtGlued
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hc_d : HasDerivAt (fun s => ((chiFlight o N b_star ρ k s : ℝ) : ℂ) * (fl k).θ)
      (((deriv (chiFlight o N b_star ρ k) t : ℝ) : ℂ) * (fl k).θ) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((chiFlight_contDiff o N b_star ρ k).differentiable (by simp) t).hasDerivAt)).mul_const (fl k).θ)
  have hw_d : HasDerivAt (fun s => ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s x)
      (∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        (Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x)) t :=
    HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_freeWave hh (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t x).const_mul _
  exact (hc_d.mul hw_d).congr_deriv (by ring)

/-- Pointwise time derivative of `wallTraceVal Ω w (vGlued s) y`. -/
theorem hasDerivAt_wallTraceVal_vGlued (Ω : Set (V (n + 1))) (w : Wall)
    {K : ℕ} (fl : ℕ → FlightData n K) (o : Orbit (n + 1)) (N : ℕ)
    (b_star ρ : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) (y : V (n + 1)) :
    HasDerivAt (fun s => wallTraceVal Ω w (vGlued fl o N b_star ρ h s) y)
      (wallTraceVal Ω w (vtGlued fl o N b_star ρ h t) y) t := by
  have hv_lin : ∀ s : ℝ, wallTraceVal Ω w (vGlued fl o N b_star ρ h s) y =
      ∑ k ∈ Finset.range (N + 1), ((chiFlight o N b_star ρ k s : ℝ) : ℂ) * (fl k).θ *
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          wallTraceVal Ω w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) y := fun s => by
    unfold vGlued
    rw [wallTraceVal_finset_sum (Finset.range (N + 1)) Ω w _
      (fun k _ => contDiff_const.mul <| ContDiff.sum fun j _ =>
        contDiff_const.mul (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wallTraceVal_const_mul Ω w _ (ContDiff.sum fun j _ =>
        contDiff_const.mul (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s)),
      wallTraceVal_finset_sum Finset.univ Ω w _
        (fun j _ => contDiff_const.mul (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s))]
    congr 1; refine Finset.sum_congr rfl fun j _ =>
      wallTraceVal_const_mul Ω w _ (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) y
  have hvt_lin : wallTraceVal Ω w (vtGlued fl o N b_star ρ h t) y =
      ∑ k ∈ Finset.range (N + 1),
        (((deriv (chiFlight o N b_star ρ k) t : ℝ) : ℂ) * (fl k).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            wallTraceVal Ω w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) y +
        ((chiFlight o N b_star ρ k t : ℝ) : ℂ) * (fl k).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            wallTraceVal Ω w (fun x => Complex.I * (h : ℂ) *
              lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x) y) := by
    unfold vtGlued
    rw [wallTraceVal_finset_sum (Finset.range (N + 1)) Ω w _ (fun k _ =>
      (contDiff_const.mul <| ContDiff.sum fun j _ =>
        contDiff_const.mul (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t)).add
      (contDiff_const.mul <| ContDiff.sum fun j _ =>
        contDiff_const.mul (contDiff_const.mul
          (smooth_lap (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t)))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcdA : ContDiff ℝ ∞ (fun x => ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t x) :=
      ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)
    have hcdB : ContDiff ℝ ∞ (fun x => ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        (Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x)) :=
      ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space h _ _ _ _ _)))
    rw [wallTraceVal_add Ω w (contDiff_const.mul hcdA) (contDiff_const.mul hcdB),
      wallTraceVal_const_mul Ω w _ hcdA, wallTraceVal_const_mul Ω w _ hcdB,
      wallTraceVal_finset_sum Finset.univ Ω w _ (fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)),
      wallTraceVal_finset_sum Finset.univ Ω w _ (fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space h _ _ _ _ _))))]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ =>
        wallTraceVal_const_mul Ω w _ (freeWave_contDiff_space h _ _ _ _ _) y
    · congr 1; refine Finset.sum_congr rfl fun j _ =>
        wallTraceVal_const_mul Ω w _ (contDiff_const.mul (smooth_lap (freeWave_contDiff_space h _ _ _ _ _))) y
  simp_rw [hv_lin]
  rw [hvt_lin]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hc_d : HasDerivAt (fun s => ((chiFlight o N b_star ρ k s : ℝ) : ℂ) * (fl k).θ)
      (((deriv (chiFlight o N b_star ρ k) t : ℝ) : ℂ) * (fl k).θ) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((chiFlight_contDiff o N b_star ρ k).differentiable (by simp) t).hasDerivAt)).mul_const (fl k).θ)
  have hw_d : HasDerivAt (fun s => ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        wallTraceVal Ω w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) y)
      (∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        wallTraceVal Ω w (fun x => Complex.I * (h : ℂ) *
          lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x) y) t :=
    HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_wallTraceVal_freeWave Ω w hh (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t y).const_mul _
  exact (hc_d.mul hw_d).congr_deriv (by ring)

/-- Exact interior Schrödinger cancellation for `vGlued`:
`i h ∂_t vGlued + h² Δ vGlued` equals ONLY the `deriv (chiFlight ...)` commutator sum! -/
theorem pde_residual_vGlued {K : ℕ} (fl : ℕ → FlightData n K) (o : Orbit (n + 1)) (N : ℕ)
    (b_star ρ h t : ℝ) (x : V (n + 1)) :
    Complex.I * (h : ℂ) * vtGlued fl o N b_star ρ h t x +
      (h : ℂ) ^ 2 * lap (vGlued fl o N b_star ρ h t) x =
    Complex.I * (h : ℂ) * ∑ k ∈ Finset.range (N + 1),
      ((deriv (chiFlight o N b_star ρ k) t : ℝ) : ℂ) * (fl k).θ *
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t x := by
  have hlap : lap (vGlued fl o N b_star ρ h t) x =
      ∑ k ∈ Finset.range (N + 1), ((chiFlight o N b_star ρ k t : ℝ) : ℂ) * (fl k).θ *
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x := by
    unfold vGlued
    rw [lap_finset_sum (Finset.range (N + 1)) _ (fun k _ => contDiff_const.mul <| ContDiff.sum fun j _ =>
      contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lap_const_mul _ (ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)),
      lap_finset_sum Finset.univ _ (fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _))]
    congr 1; refine Finset.sum_congr rfl fun j _ => lap_const_mul _ (freeWave_contDiff_space h _ _ _ _ _) x
  rw [hlap]
  unfold vtGlued
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcancel : Complex.I * (h : ℂ) *
      (((chiFlight o N b_star ρ k t : ℝ) : ℂ) * (fl k).θ *
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          (Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x)) +
      (h : ℂ) ^ 2 *
      (((chiFlight o N b_star ρ k t : ℝ) : ℂ) * (fl k).θ *
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x) = 0 := by
    have hfactor : ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          (Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x) =
        Complex.I * (h : ℂ) * ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((h : ℂ) ^ 2 * (((chiFlight o N b_star ρ k t : ℝ) : ℂ) * (fl k).θ *
      ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) t) x)) * hi2
  linear_combination hcancel

/-- At `t = 0`, `vGlued` equals `packet h z.1 (ρ • z.2.val)` identically on all of `ℝ^{n+1}`! -/
theorem vGlued_zero_eq_packet {Ω : Set (V (n + 1))} (_hΩ : Domain Ω) {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K N : ℕ) {b_star ρ h : ℝ} (hb : 0 < b_star) (ht1 : 2 * b_star < o.t 1) :
    vGlued (flightRec hreg ch_at w K h ρ) o N b_star ρ h 0 = packet h z.1 (ρ • z.2.val) := by
  ext x
  unfold vGlued
  have hchi0 : chiFlight o N b_star ρ 0 0 = 1 := by
    unfold chiFlight
    simp only [mul_zero, ↓reduceIte, one_mul]
    split_ifs
    · rfl
    · apply stepDown_eq_one (by linarith)
      have : ((0 : ℕ) : ℤ) + 1 = 1 := rfl
      rw [this]; linarith [hreg.2.2.1]
  have hchik : ∀ k ∈ Finset.range (N + 1), k ≠ 0 → chiFlight o N b_star ρ k 0 = 0 := fun k _ hk => by
    unfold chiFlight
    simp only [mul_zero, hk, ↓reduceIte]
    have h1 : o.t 1 ≤ o.t k := hreg.mono.monotone (by omega)
    rw [stepUp_eq_zero (by linarith) (by linarith), zero_mul]
  rw [Finset.sum_eq_single 0 (fun k hk hne => by rw [hchik k hk hne]; simp)
    (fun h0 => (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim)]
  rw [hchi0, Complex.ofReal_one, one_mul]
  rw [Finset.sum_eq_single (0 : Fin (K + 1))]
  · simp [flightRec, hreg.2.2.2.2.1, freeWave_self_gauss]
  · intro j _ hj
    have hF0 : (flightRec hreg ch_at w K h ρ 0).F j = 0 := by simp [flightRec, hj]
    rw [hF0]
    unfold freeWave
    rw [show (flightRec hreg ch_at w K h ρ 0).tRef = 0 from rfl, sub_self, freeEvol_zero]
    simp
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Uniform continuity in `t` and boundedness of `utGlued` and `lap (uGlued)` on `Icc (-1) (T + 1)`
(for dominated convergence & differentiation inside `duhamel_L2_wall`). -/
theorem exists_glued_unif_bounds_and_time_cont {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    (w : Wall) {K : ℕ} (fl : ℕ → FlightData n K) (o : Orbit (n + 1)) (N : ℕ)
    {b_star ρ h : ℝ} (hb : 0 < b_star) (hh : 0 < h) (hh1 : h ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 3 / 2)
    (hp_le : ∀ k ≤ N, ‖(fl k).p‖ ≤ 2) (T : ℝ) :
    let u : ℝ → Func (n + 1) := fun s x =>
      vGlued fl o N b_star ρ h s x - liftWall Ω r_c hr_c w (vGlued fl o N b_star ρ h s) x
    let ut : ℝ → Func (n + 1) := fun s x =>
      vtGlued fl o N b_star ρ h s x - liftWall Ω r_c hr_c w (vtGlued fl o N b_star ρ h s) x
    (∃ M_ut : ℝ, 0 ≤ M_ut ∧ ∀ s ∈ Icc (-1) (T + 1), ∀ x : V (n + 1),
      ‖ut s x‖ ≤ M_ut ∧ ‖Complex.I * (h : ℂ) * ut s x + (h : ℂ) ^ 2 * lap (u s) x‖ ≤ M_ut) ∧
    (∀ x : V (n + 1), Continuous fun s => Complex.I * (h : ℂ) * ut s x + (h : ℂ) ^ 2 * lap (u s) x) := by
  intro u ut
  obtain ⟨C_st, hCst1, hCst⟩ := exists_unitStep_deriv_bound
  -- For each k ≤ N and j : Fin (K + 1), get uniform bounds on freeWave, i h Δ freeWave, liftWall, lap liftWall
  have hterm_unif : ∀ k ∈ Finset.range (N + 1), ∀ j : Fin (K + 1),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-1) (T + 1), ∀ x : V (n + 1),
        ‖freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s x‖ ≤ M ∧
        ‖Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) x‖ ≤ M ∧
        ‖liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) x‖ ≤ M ∧
        ‖lap (liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s)) x‖ ≤ M ∧
        ‖liftWall Ω r_c hr_c w (fun q => Complex.I * (h : ℂ) *
          lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) q) x‖ ≤ M := by
    intro k hk j
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpk := hp_le k hkN
    let Tmax : ℝ := max |-1 - (fl k).tRef| |T + 1 - (fl k).tRef|
    have hfw_b : ∀ H : 𝓢(V (n + 1), ℂ), ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-1) (T + 1), ∀ x : V (n + 1),
        ‖freeWave h (fl k).y (fl k).p (fl k).tRef H s x‖ ≤ M ∧
        ‖liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef H s) x‖ ≤ M ∧
        ‖lap (liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef H s)) x‖ ≤ M := fun H => by
      obtain ⟨M1, hM1_nn, hM1⟩ := exists_liftWall_freeWave_unif_bound hΩ hr_c hcol w hh hh1
        (fl k).y hpk (fl k).tRef H (-1) (T + 1)
      let M0 : ℝ := (4 * (1 + ((n + 1 : ℕ) : ℝ))) ^ 3 * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
        (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (1 + 2 * Tmax) ^ (n + 4) * schwartzL2 (n + 4) H
      refine ⟨max M0 M1, le_trans hM1_nn (le_max_right _ _), fun s hs x => ?_⟩
      have hdt : |s - (fl k).tRef| ≤ Tmax := by
        dsimp only [Tmax]; rw [abs_le]
        have h1 := abs_le.mp (le_max_left |-1 - (fl k).tRef| |T + 1 - (fl k).tRef|)
        have h2 := abs_le.mp (le_max_right |-1 - (fl k).tRef| |T + 1 - (fl k).tRef|)
        constructor <;> linarith [hs.1, hs.2]
      have h0 : ‖freeWave h (fl k).y (fl k).p (fl k).tRef H s x‖ ≤ M0 := by
        have h0_raw := freeWave_iteratedFDeriv_le_unif hh hh1 (fl k).y hpk (fl k).tRef H s x 0 (by omega)
        rw [norm_iteratedFDeriv_zero] at h0_raw
        refine h0_raw.trans ?_
        have hpow : (1 + 2 * |s - (fl k).tRef|) ^ (n + 1 + 3) ≤ (1 + 2 * Tmax) ^ (n + 4) := by
          rw [show n + 1 + 3 = n + 4 by omega]
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (schwartzL2_nonneg (n + 4) H))
          (by positivity : 0 ≤ (4 * (1 + ((n + 1 : ℕ) : ℝ))) ^ 3 * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
            (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6))
        simpa only [M0, show n + 1 + 3 = n + 4 by omega, mul_assoc] using hstep
      exact ⟨h0.trans (le_max_left _ _), (hM1 s hs x).1.trans (le_max_right _ _), (hM1 s hs x).2.trans (le_max_right _ _)⟩
    obtain ⟨M_0, hM0_nn, hM0⟩ := hfw_b ((fl k).F j)
    choose M_1 hM1_nn hM1 using fun i : Fin (n + 1) => hfw_b (coordDeriv i ((fl k).F j))
    choose M_2 hM2_nn hM2 using fun i : Fin (n + 1) => hfw_b (coordDeriv i (coordDeriv i ((fl k).F j)))
    let M_tot : ℝ := M_0 + (4 / h) * M_0 + (4 / Real.sqrt h) * (∑ i : Fin (n + 1), M_1 i) +
      ∑ i : Fin (n + 1), M_2 i
    have hMtot_nn : 0 ≤ M_tot :=
      add_nonneg (add_nonneg (add_nonneg hM0_nn (mul_nonneg (by positivity) hM0_nn))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hM1_nn i)))
        (Finset.sum_nonneg fun i _ => hM2_nn i)
    refine ⟨M_tot, hMtot_nn, fun s hs x => ?_⟩
    have h0_le : M_0 ≤ M_tot := by
      dsimp only [M_tot]
      have h1 : 0 ≤ (4 / h) * M_0 := mul_nonneg (by positivity) hM0_nn
      have h2 : 0 ≤ (4 / Real.sqrt h) * ∑ i : Fin (n + 1), M_1 i :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hM1_nn i)
      have h3 : 0 ≤ ∑ i : Fin (n + 1), M_2 i := Finset.sum_nonneg fun i _ => hM2_nn i
      linarith only [h1, h2, h3]
    have hc0 : ‖-Complex.I * ((‖(fl k).p‖ ^ 2 / h : ℝ) : ℂ)‖ ≤ 4 / h := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hh.le)]
      exact div_le_div_of_nonneg_right (by nlinarith only [hpk, norm_nonneg (fl k).p]) hh.le
    have hc1 : ∀ i : Fin (n + 1), ‖(-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ((fl k).p i : ℂ)‖ ≤ 4 / Real.sqrt h := fun i => by
      rw [norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg h))]
      have hpi : ‖(fl k).p i‖ ≤ 2 := (PiLp.norm_apply_le (fl k).p i).trans hpk
      calc 2 * (Real.sqrt h)⁻¹ * ‖(fl k).p i‖ ≤ 2 * (Real.sqrt h)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left hpi (by positivity)
        _ = 4 / Real.sqrt h := by ring
    have hlap_bd : ‖Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) x‖ ≤ M_tot := by
      rw [mul_lap_freeWave hh (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s x]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      have ha : ‖(-Complex.I * ((‖(fl k).p‖ ^ 2 / h : ℝ) : ℂ)) * freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s x‖ ≤
          (4 / h) * M_0 := by rw [norm_mul]; exact mul_le_mul hc0 (hM0 s hs x).1 (norm_nonneg _) (by positivity)
      have hb : ‖(-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ∑ i : Fin (n + 1),
            ((fl k).p i : ℂ) * freeWave h (fl k).y (fl k).p (fl k).tRef (coordDeriv i ((fl k).F j)) s x‖ ≤
          (4 / Real.sqrt h) * ∑ i : Fin (n + 1), M_1 i := by
        rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_assoc, norm_mul]; exact mul_le_mul (hc1 i) (hM1 i s hs x).1 (norm_nonneg _) (by positivity)
      have hc : ‖Complex.I * ∑ i : Fin (n + 1),
            freeWave h (fl k).y (fl k).p (fl k).tRef (coordDeriv i (coordDeriv i ((fl k).F j))) s x‖ ≤
          ∑ i : Fin (n + 1), M_2 i := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hM2 i s hs x).1)
      dsimp only [M_tot]; linarith only [ha, hb, hc, hM0_nn]
    have hlift_lap_bd : ‖liftWall Ω r_c hr_c w (fun q => Complex.I * (h : ℂ) *
          lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) q) x‖ ≤ M_tot := by
      have hfn : (fun q => Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) q) =
          fun q => ((-Complex.I * ((‖(fl k).p‖ ^ 2 / h : ℝ) : ℂ)) * freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s q +
            ∑ i : Fin (n + 1), ((-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ((fl k).p i : ℂ)) *
              freeWave h (fl k).y (fl k).p (fl k).tRef (coordDeriv i ((fl k).F j)) s q) +
            ∑ i : Fin (n + 1), Complex.I *
              freeWave h (fl k).y (fl k).p (fl k).tRef (coordDeriv i (coordDeriv i ((fl k).F j))) s q :=
        funext fun q => by
          rw [mul_lap_freeWave hh (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s q, Finset.mul_sum, Finset.mul_sum]
          congr 2; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfn]
      have hcd0 : ContDiff ℝ ∞ (fun q => (-Complex.I * ((‖(fl k).p‖ ^ 2 / h : ℝ) : ℂ)) *
          freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s q) :=
        contDiff_const.mul (freeWave_contDiff_space h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s)
      have hcd1 : ∀ i : Fin (n + 1), ContDiff ℝ ∞ (fun q => ((-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ((fl k).p i : ℂ)) *
          freeWave h (fl k).y (fl k).p (fl k).tRef (coordDeriv i ((fl k).F j)) s q) := fun i =>
        contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)
      have hcd2 : ∀ i : Fin (n + 1), ContDiff ℝ ∞ (fun q => Complex.I *
          freeWave h (fl k).y (fl k).p (fl k).tRef (coordDeriv i (coordDeriv i ((fl k).F j))) s q) := fun i =>
        contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)
      rw [liftWall_add Ω hr_c w (hcd0.add (ContDiff.sum fun i _ => hcd1 i)) (ContDiff.sum fun i _ => hcd2 i),
        liftWall_add Ω hr_c w hcd0 (ContDiff.sum fun i _ => hcd1 i),
        liftWall_const_mul Ω hr_c w _ (freeWave_contDiff_space h _ _ _ _ _),
        liftWall_finset_sum Finset.univ Ω hr_c w _ (fun i _ => hcd1 i),
        liftWall_finset_sum Finset.univ Ω hr_c w _ (fun i _ => hcd2 i)]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      have ha : ‖(-Complex.I * ((‖(fl k).p‖ ^ 2 / h : ℝ) : ℂ)) *
            liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) x‖ ≤ (4 / h) * M_0 := by
        rw [norm_mul]; exact mul_le_mul hc0 (hM0 s hs x).2.1 (norm_nonneg _) (by positivity)
      have hb : ‖∑ i : Fin (n + 1), liftWall Ω r_c hr_c w (fun q => ((-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ((fl k).p i : ℂ)) *
            freeWave h (fl k).y (fl k).p (fl k).tRef (coordDeriv i ((fl k).F j)) s q) x‖ ≤
          (4 / Real.sqrt h) * ∑ i : Fin (n + 1), M_1 i := by
        refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        rw [liftWall_const_mul Ω hr_c w _ (freeWave_contDiff_space h _ _ _ _ _), norm_mul]
        exact mul_le_mul (hc1 i) (hM1 i s hs x).2.1 (norm_nonneg _) (by positivity)
      have hc : ‖∑ i : Fin (n + 1), liftWall Ω r_c hr_c w (fun q => Complex.I *
            freeWave h (fl k).y (fl k).p (fl k).tRef (coordDeriv i (coordDeriv i ((fl k).F j))) s q) x‖ ≤
          ∑ i : Fin (n + 1), M_2 i := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [liftWall_const_mul Ω hr_c w _ (freeWave_contDiff_space h _ _ _ _ _), norm_mul, Complex.norm_I, one_mul]
        exact (hM2 i s hs x).2.1
      dsimp only [M_tot]; linarith only [ha, hb, hc, hM0_nn]
    exact ⟨(hM0 s hs x).1.trans h0_le, hlap_bd, (hM0 s hs x).2.1.trans h0_le,
      (hM0 s hs x).2.2.trans h0_le, hlift_lap_bd⟩
  -- Assemble global uniform bound M_ut by summing over k ∈ range (N + 1) and j : Fin (K + 1)
  choose Mkj hMkj_nn hMkj using fun (k : Fin (N + 1)) (j : Fin (K + 1)) =>
    hterm_unif k.1 (Finset.mem_range.mpr k.2) j
  let S_M : ℝ := ∑ k : Fin (N + 1), ‖(fl k.1).θ‖ * ∑ j : Fin (K + 1), Mkj k j
  have hSM_nn : 0 ≤ S_M := Finset.sum_nonneg fun k _ =>
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => hMkj_nn k j)
  let M_ut : ℝ := 4 * (1 + 6 * C_st / b_star) * S_M
  have hMut_nn : 0 ≤ M_ut := mul_nonneg (by positivity) hSM_nn
  have hδ1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hδ_pow1 : ∀ j : Fin (K + 1), ‖(Real.sqrt h : ℂ) ^ j.1‖ ≤ 1 := fun j => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg h)]
    exact pow_le_one₀ (Real.sqrt_nonneg h) hδ1
  have hchi_b : ∀ k s, ‖((chiFlight o N b_star ρ k s : ℝ) : ℂ)‖ ≤ 1 := fun k s => by
    rw [Complex.norm_real, Real.norm_of_nonneg (chiFlight_nonneg o N b_star ρ k s)]
    exact chiFlight_le_one o N b_star ρ k s
  have hchid_b : ∀ k s, ‖((deriv (chiFlight o N b_star ρ k) s : ℝ) : ℂ)‖ ≤ 6 * C_st / b_star := fun k s => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact chiFlight_deriv_bounds o N hb hρ0 hρ2 hCst k s
  -- Linearity expansion of liftWall (vGlued s), lap (liftWall (vGlued s)), liftWall (vtGlued s)
  have hlift_v : ∀ s x, liftWall Ω r_c hr_c w (vGlued fl o N b_star ρ h s) x =
      ∑ k ∈ Finset.range (N + 1), ((chiFlight o N b_star ρ k s : ℝ) : ℂ) * (fl k).θ *
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) x := fun s x => by
    unfold vGlued
    rw [liftWall_finset_sum (Finset.range (N + 1)) Ω hr_c w _
      (fun k _ => contDiff_const.mul <| ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [liftWall_const_mul Ω hr_c w _ (ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)),
      liftWall_finset_sum Finset.univ Ω hr_c w _ (fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _))]
    congr 1; refine Finset.sum_congr rfl fun j _ => liftWall_const_mul Ω hr_c w _ (freeWave_contDiff_space h _ _ _ _ _) x
  have hlap_lift_v : ∀ s x, lap (liftWall Ω r_c hr_c w (vGlued fl o N b_star ρ h s)) x =
      ∑ k ∈ Finset.range (N + 1), ((chiFlight o N b_star ρ k s : ℝ) : ℂ) * (fl k).θ *
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          lap (liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s)) x := fun s x => by
    have hfn : liftWall Ω r_c hr_c w (vGlued fl o N b_star ρ h s) =
        fun q => ∑ k ∈ Finset.range (N + 1), ((chiFlight o N b_star ρ k s : ℝ) : ℂ) * (fl k).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) q :=
      funext (hlift_v s)
    rw [hfn, lap_finset_sum (Finset.range (N + 1)) _ (fun k _ => contDiff_const.mul <| ContDiff.sum fun j _ =>
      contDiff_const.mul (liftWall_contDiff hΩ hr_c hcol w (freeWave_contDiff_space h _ _ _ _ _)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lap_const_mul _ (ContDiff.sum fun j _ => contDiff_const.mul (liftWall_contDiff hΩ hr_c hcol w (freeWave_contDiff_space h _ _ _ _ _))),
      lap_finset_sum Finset.univ _ (fun j _ => contDiff_const.mul (liftWall_contDiff hΩ hr_c hcol w (freeWave_contDiff_space h _ _ _ _ _)))]
    congr 1; refine Finset.sum_congr rfl fun j _ =>
      lap_const_mul _ (liftWall_contDiff hΩ hr_c hcol w (freeWave_contDiff_space h _ _ _ _ _)) x
  have hlift_vt : ∀ s x, liftWall Ω r_c hr_c w (vtGlued fl o N b_star ρ h s) x =
      ∑ k ∈ Finset.range (N + 1),
        (((deriv (chiFlight o N b_star ρ k) s : ℝ) : ℂ) * (fl k).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            liftWall Ω r_c hr_c w (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) x +
        ((chiFlight o N b_star ρ k s : ℝ) : ℂ) * (fl k).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            liftWall Ω r_c hr_c w (fun q => Complex.I * (h : ℂ) *
              lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) q) x) := fun s x => by
    unfold vtGlued
    rw [liftWall_finset_sum (Finset.range (N + 1)) Ω hr_c w _ (fun k _ =>
      (contDiff_const.mul <| ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)).add
      (contDiff_const.mul <| ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space h _ _ _ _ _)))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcdA : ContDiff ℝ ∞ (fun q => ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s q) :=
      ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)
    have hcdB : ContDiff ℝ ∞ (fun q => ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
        (Complex.I * (h : ℂ) * lap (freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s) q)) :=
      ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space h _ _ _ _ _)))
    rw [liftWall_add Ω hr_c w (contDiff_const.mul hcdA) (contDiff_const.mul hcdB),
      liftWall_const_mul Ω hr_c w _ hcdA, liftWall_const_mul Ω hr_c w _ hcdB,
      liftWall_finset_sum Finset.univ Ω hr_c w _ (fun j _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)),
      liftWall_finset_sum Finset.univ Ω hr_c w _ (fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space h _ _ _ _ _))))]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ => liftWall_const_mul Ω hr_c w _ (freeWave_contDiff_space h _ _ _ _ _) x
    · congr 1; refine Finset.sum_congr rfl fun j _ =>
        liftWall_const_mul Ω hr_c w _ (contDiff_const.mul (smooth_lap (freeWave_contDiff_space h _ _ _ _ _))) x
  -- Rewrite residual cleanly: i h ut + h² Δ u = (i h vt + h² Δ v) - i h lift(vt) - h² Δ(lift v)
  have hres_eq : ∀ s x, Complex.I * (h : ℂ) * ut s x + (h : ℂ) ^ 2 * lap (u s) x =
      (Complex.I * (h : ℂ) * ∑ k ∈ Finset.range (N + 1),
        ((deriv (chiFlight o N b_star ρ k) s : ℝ) : ℂ) * (fl k).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s x) -
      Complex.I * (h : ℂ) * liftWall Ω r_c hr_c w (vtGlued fl o N b_star ρ h s) x -
      (h : ℂ) ^ 2 * lap (liftWall Ω r_c hr_c w (vGlued fl o N b_star ρ h s)) x := fun s x => by
    have hlap_u : lap (u s) x = lap (vGlued fl o N b_star ρ h s) x -
        lap (liftWall Ω r_c hr_c w (vGlued fl o N b_star ρ h s)) x := by
      have hsub : u s = fun q => vGlued fl o N b_star ρ h s q + (-1 : ℂ) * liftWall Ω r_c hr_c w (vGlued fl o N b_star ρ h s) q :=
        funext fun q => by dsimp only [u]; ring
      rw [hsub, lap_add (vGlued_contDiff fl o N b_star ρ h s)
        (contDiff_const.mul (liftWall_contDiff hΩ hr_c hcol w (vGlued_contDiff fl o N b_star ρ h s))),
        lap_const_mul _ (liftWall_contDiff hΩ hr_c hcol w (vGlued_contDiff fl o N b_star ρ h s))]; ring
    rw [hlap_u]; dsimp only [ut]
    have hpde := pde_residual_vGlued fl o N b_star ρ h s x
    linear_combination hpde
  constructor
  · refine ⟨M_ut, hMut_nn, fun s hs x => ?_⟩
    have hsum_range_le : ∀ (A : ℕ → ℂ) (C : ℝ), 0 ≤ C →
        (∀ k : Fin (N + 1), ‖A k.1‖ ≤ C * (‖(fl k.1).θ‖ * ∑ j : Fin (K + 1), Mkj k j)) →
        ‖∑ k ∈ Finset.range (N + 1), A k‖ ≤ C * S_M := fun A C hC hA => by
      rw [← Fin.sum_univ_eq_sum_range]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hA k
    have hvt_bd : ‖vtGlued fl o N b_star ρ h s x‖ ≤ (1 + 6 * C_st / b_star) * S_M := by
      unfold vtGlued
      refine hsum_range_le _ (1 + 6 * C_st / b_star) (by positivity) fun k => ?_
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖((deriv (chiFlight o N b_star ρ k.1) s : ℝ) : ℂ) * (fl k.1).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            freeWave h (fl k.1).y (fl k.1).p (fl k.1).tRef ((fl k.1).F j) s x‖ ≤
          (6 * C_st / b_star) * (‖(fl k.1).θ‖ * ∑ j : Fin (K + 1), Mkj k j) := by
        rw [norm_mul, norm_mul, mul_assoc]
        refine mul_le_mul (hchid_b k.1 s) ?_ (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact (mul_le_mul (hδ_pow1 j) (hMkj k j s hs x).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖((chiFlight o N b_star ρ k.1 s : ℝ) : ℂ) * (fl k.1).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            (Complex.I * (h : ℂ) * lap (freeWave h (fl k.1).y (fl k.1).p (fl k.1).tRef ((fl k.1).F j) s) x)‖ ≤
          1 * (‖(fl k.1).θ‖ * ∑ j : Fin (K + 1), Mkj k j) := by
        rw [norm_mul, norm_mul, mul_assoc]
        refine mul_le_mul (hchi_b k.1 s) ?_ (by positivity) zero_le_one
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact (mul_le_mul (hδ_pow1 j) (hMkj k j s hs x).2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith only [h1, h2]
    have hlift_vt_bd : ‖liftWall Ω r_c hr_c w (vtGlued fl o N b_star ρ h s) x‖ ≤ (1 + 6 * C_st / b_star) * S_M := by
      rw [hlift_vt s x]
      refine hsum_range_le _ (1 + 6 * C_st / b_star) (by positivity) fun k => ?_
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖((deriv (chiFlight o N b_star ρ k.1) s : ℝ) : ℂ) * (fl k.1).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            liftWall Ω r_c hr_c w (freeWave h (fl k.1).y (fl k.1).p (fl k.1).tRef ((fl k.1).F j) s) x‖ ≤
          (6 * C_st / b_star) * (‖(fl k.1).θ‖ * ∑ j : Fin (K + 1), Mkj k j) := by
        rw [norm_mul, norm_mul, mul_assoc]
        refine mul_le_mul (hchid_b k.1 s) ?_ (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact (mul_le_mul (hδ_pow1 j) (hMkj k j s hs x).2.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖((chiFlight o N b_star ρ k.1 s : ℝ) : ℂ) * (fl k.1).θ *
          ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
            liftWall Ω r_c hr_c w (fun q => Complex.I * (h : ℂ) *
              lap (freeWave h (fl k.1).y (fl k.1).p (fl k.1).tRef ((fl k.1).F j) s) q) x‖ ≤
          1 * (‖(fl k.1).θ‖ * ∑ j : Fin (K + 1), Mkj k j) := by
        rw [norm_mul, norm_mul, mul_assoc]
        refine mul_le_mul (hchi_b k.1 s) ?_ (by positivity) zero_le_one
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact (mul_le_mul (hδ_pow1 j) (hMkj k j s hs x).2.2.2.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith only [h1, h2]
    have hlap_lv_bd : ‖lap (liftWall Ω r_c hr_c w (vGlued fl o N b_star ρ h s)) x‖ ≤ 1 * S_M := by
      rw [hlap_lift_v s x]
      refine hsum_range_le _ 1 zero_le_one fun k => ?_
      rw [norm_mul, norm_mul, mul_assoc]
      refine mul_le_mul (hchi_b k.1 s) ?_ (by positivity) zero_le_one
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
      rw [norm_mul]
      exact (mul_le_mul (hδ_pow1 j) (hMkj k j s hs x).2.2.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hint_bd : ‖∑ k ∈ Finset.range (N + 1), ((deriv (chiFlight o N b_star ρ k) s : ℝ) : ℂ) * (fl k).θ *
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          freeWave h (fl k).y (fl k).p (fl k).tRef ((fl k).F j) s x‖ ≤ (6 * C_st / b_star) * S_M := by
      refine hsum_range_le _ (6 * C_st / b_star) (by positivity) fun k => ?_
      rw [norm_mul, norm_mul, mul_assoc]
      refine mul_le_mul (hchid_b k.1 s) ?_ (by positivity) (by positivity)
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
      rw [norm_mul]
      exact (mul_le_mul (hδ_pow1 j) (hMkj k j s hs x).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hih : ‖Complex.I * (h : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]; exact hh1
    have hh2 : ‖(h : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]; exact pow_le_one₀ hh.le hh1
    constructor
    · refine (norm_sub_le _ _).trans ?_
      dsimp only [M_ut]; linarith only [hvt_bd, hlift_vt_bd, hSM_nn,
        show 0 ≤ (6 * C_st / b_star) * S_M from mul_nonneg (by positivity) hSM_nn]
    · rw [hres_eq s x]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      rw [norm_mul (Complex.I * (h : ℂ)), norm_mul (Complex.I * (h : ℂ)), norm_mul ((h : ℂ) ^ 2)]
      have h1 := (mul_le_mul hih hint_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 := (mul_le_mul hih hlift_vt_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h3 := (mul_le_mul hh2 hlap_lv_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      dsimp only [M_ut]; linarith only [h1, h2, h3, hSM_nn,
        show 0 ≤ (6 * C_st / b_star) * S_M from mul_nonneg (by positivity) hSM_nn]
  · -- Continuity in s for each x
    intro x
    simp_rw [hres_eq _ x, hlift_vt _ x, hlap_lift_v _ x]
    have hchi_c : ∀ k, Continuous fun s => ((chiFlight o N b_star ρ k s : ℝ) : ℂ) := fun k =>
      Complex.continuous_ofReal.comp (chiFlight_contDiff o N b_star ρ k).continuous
    have hchid_c : ∀ k, Continuous fun s => ((deriv (chiFlight o N b_star ρ k) s : ℝ) : ℂ) := fun k =>
      Complex.continuous_ofReal.comp ((chiFlight_contDiff o N b_star ρ k).continuous_deriv (by simp))
    have hlift_fw_c : ∀ (y p : V (n + 1)) (t₀ : ℝ) (H : 𝓢(V (n + 1), ℂ)),
        Continuous fun s => liftWall Ω r_c hr_c w (freeWave h y p t₀ H s) x := fun y p t₀ H => by
      by_cases hx : |sd Ω x| < r_c
      · simp only [liftWall, hx, ↓reduceIte]
        exact continuous_const.mul
          (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_wallTraceVal_freeWave Ω w hh y p t₀ H s (retract Ω x)).continuousAt)
      · simp only [liftWall, hx, ↓reduceIte]; exact continuous_const
    have hlift_lap_fw_c : ∀ (y p : V (n + 1)) (t₀ : ℝ) (H : 𝓢(V (n + 1), ℂ)),
        Continuous fun s => liftWall Ω r_c hr_c w (fun q => Complex.I * (h : ℂ) * lap (freeWave h y p t₀ H s) q) x := fun y p t₀ H => by
      have hfn : ∀ s, liftWall Ω r_c hr_c w (fun q => Complex.I * (h : ℂ) * lap (freeWave h y p t₀ H s) q) x =
          ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * liftWall Ω r_c hr_c w (freeWave h y p t₀ H s) x +
            ∑ i : Fin (n + 1), ((-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * (p i : ℂ)) *
              liftWall Ω r_c hr_c w (freeWave h y p t₀ (coordDeriv i H) s) x) +
            ∑ i : Fin (n + 1), Complex.I *
              liftWall Ω r_c hr_c w (freeWave h y p t₀ (coordDeriv i (coordDeriv i H)) s) x := fun s => by
        have hq : (fun q => Complex.I * (h : ℂ) * lap (freeWave h y p t₀ H s) q) =
            fun q => ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * freeWave h y p t₀ H s q +
              ∑ i : Fin (n + 1), ((-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * (p i : ℂ)) *
                freeWave h y p t₀ (coordDeriv i H) s q) +
              ∑ i : Fin (n + 1), Complex.I * freeWave h y p t₀ (coordDeriv i (coordDeriv i H)) s q :=
          funext fun q => by rw [mul_lap_freeWave hh y p t₀ H s q, Finset.mul_sum, Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hq,
          liftWall_add Ω hr_c w ((contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)).add
            (ContDiff.sum fun i _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)))
            (ContDiff.sum fun i _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)),
          liftWall_add Ω hr_c w (contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _))
            (ContDiff.sum fun i _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)),
          liftWall_const_mul Ω hr_c w _ (freeWave_contDiff_space h _ _ _ _ _),
          liftWall_finset_sum Finset.univ Ω hr_c w _ (fun i _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _)),
          liftWall_finset_sum Finset.univ Ω hr_c w _ (fun i _ => contDiff_const.mul (freeWave_contDiff_space h _ _ _ _ _))]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun i _ => liftWall_const_mul Ω hr_c w _ (freeWave_contDiff_space h _ _ _ _ _) x
        · refine Finset.sum_congr rfl fun i _ => liftWall_const_mul Ω hr_c w _ (freeWave_contDiff_space h _ _ _ _ _) x
      simp_rw [hfn]
      exact ((continuous_const.mul (hlift_fw_c y p t₀ H)).add
        (continuous_sum_finset _ fun i _ => continuous_const.mul (hlift_fw_c y p t₀ (coordDeriv i H)))).add
        (continuous_sum_finset _ fun i _ => continuous_const.mul (hlift_fw_c y p t₀ (coordDeriv i (coordDeriv i H))))
    refine ((continuous_const.mul (continuous_sum_finset _ fun k _ =>
      ((hchid_c k).mul continuous_const).mul (continuous_sum_finset _ fun j _ =>
        continuous_const.mul (continuous_freeWave_time hh (fl k).y (fl k).p (fl k).tRef ((fl k).F j) x)))).sub
      (continuous_const.mul (continuous_sum_finset _ fun k _ =>
        (((hchid_c k).mul continuous_const).mul (continuous_sum_finset _ fun j _ =>
          continuous_const.mul (hlift_fw_c (fl k).y (fl k).p (fl k).tRef ((fl k).F j)))).add
        (((hchi_c k).mul continuous_const).mul (continuous_sum_finset _ fun j _ =>
          continuous_const.mul (hlift_lap_fw_c (fl k).y (fl k).p (fl k).tRef ((fl k).F j))))))).sub
      (continuous_const.mul (continuous_sum_finset _ fun k _ =>
        ((hchi_c k).mul continuous_const).mul (continuous_sum_finset _ fun j _ =>
          continuous_const.mul (continuous_lap_liftWall_freeWave_time hΩ hr_c hcol w hh (fl k).y (fl k).p (fl k).tRef ((fl k).F j) x))))

/-! ## Section 5: Non-Return Overlap Bound & Unconditional `PacketComparison` -/

/-- Phase-space overlap decay between `packet h x₁ p₁` and `freeWave h y₂ p₂ t₂ F t`! -/
theorem freeWave_overlap_decay (m : ℕ) {h : ℝ} (hh : 0 < h)
    (x₁ p₁ y₂ p₂ : V d) (t₂ : ℝ) (F : 𝓢(V d, ℂ)) (t : ℝ) :
    let δ : ℝ := Real.sqrt h
    let x₂ : V d := y₂ + (2 * (t - t₂)) • p₂
    ‖∫ x : V d, conj (packet h x₁ p₁ x) * freeWave h y₂ p₂ t₂ F t x‖ ≤
      ((4 * Real.pi * (1 + (d : ℝ)) ^ 2) ^ m /
        (1 + (‖x₁ - x₂‖ + ‖p₁ - p₂‖) / δ) ^ m) *
      schwartzL2 m (gaussSchwartz (d := d)) * (1 + 2 * |t - t₂|) ^ m * schwartzL2 m F := by
  intro δ x₂
  let H : 𝓢(V d, ℂ) := freeEvol (t - t₂) F
  let φ₀ : ℂ := Complex.exp (Complex.I * ((‖p₂‖ ^ 2 * (t - t₂) / h : ℝ) : ℂ))
  have hφ0 : ‖φ₀‖ = 1 := by
    dsimp only [φ₀]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hpt : ∀ x : V d, freeWave h y₂ p₂ t₂ F t x =
      φ₀ * (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((inner ℝ p₂ (x - x₂) / h : ℝ) : ℂ)) * H (δ⁻¹ • (x - x₂))) := fun x => by
    unfold freeWave
    have hx_eq : x - y₂ - (2 * (t - t₂)) • p₂ = x - x₂ := by dsimp only [x₂]; abel
    have hph : (inner ℝ p₂ (x - y₂) - ‖p₂‖ ^ 2 * (t - t₂)) / h =
        ‖p₂‖ ^ 2 * (t - t₂) / h + inner ℝ p₂ (x - x₂) / h := by
      have hin : inner ℝ p₂ (x - x₂) = inner ℝ p₂ (x - y₂) - 2 * (t - t₂) * ‖p₂‖ ^ 2 := by
        rw [show x - x₂ = (x - y₂) - (2 * (t - t₂)) • p₂ by dsimp only [x₂]; abel,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hin]; ring
    rw [hx_eq, hph]; dsimp only [φ₀, H, δ]
    push_cast; rw [mul_add, Complex.exp_add]; ring
  have hpack : ∀ x : V d, packet h x₁ p₁ x =
      ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (x - x₁) / h : ℝ) : ℂ)) *
        gaussSchwartz (δ⁻¹ • (x - x₁)) := fun _ => rfl
  have hint_eq : (∫ x : V d, conj (packet h x₁ p₁ x) * freeWave h y₂ p₂ t₂ F t x) =
      φ₀ * ∫ x : V d,
        conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (x - x₁) / h : ℝ) : ℂ)) *
          gaussSchwartz (δ⁻¹ • (x - x₁))) *
        (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (x - x₂) / h : ℝ) : ℂ)) *
          H (δ⁻¹ • (x - x₂))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hpt x, hpack x]; ring
  rw [hint_eq, norm_mul, hφ0, one_mul]
  have hdec := packet_overlap_decay m hh x₁ p₁ x₂ p₂ (gaussSchwartz (d := d)) H
  have hfe := schwartzL2_freeEvol m (t - t₂) F
  refine hdec.trans ?_
  have hnn : 0 ≤ ((4 * Real.pi * (1 + (d : ℝ)) ^ 2) ^ m /
      (1 + (‖x₁ - x₂‖ + ‖p₁ - p₂‖) / δ) ^ m) * schwartzL2 m (gaussSchwartz (d := d)) :=
    mul_nonneg (by positivity) (schwartzL2_nonneg _ _)
  exact (mul_le_mul_of_nonneg_left hfe hnn).trans_eq (by ring)

/-- Phase-space non-return separation for active flights `1 ≤ k ≤ N` at `t ∈ [0, Tz]`:
`min ((1 / 2) * h ^ β) ((1 / 2) * L⁻¹) ≤ ‖o.atFlight k (2 ρ t) - z.1‖ + ‖ρ • o.u k - ρ • z.2.val‖`! -/
theorem active_flight_phase_sep {Ω : Set (V d)} (hΩ : Domain Ω)
    {z : State d} {o : Orbit d} (hreg : Regular Ω z o)
    {L N : ℕ} {c_0 ρ Tz ε : ℝ} (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ 1 / 20)
    (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 3 / 2)
    (hN_le : N ≤ L) (hTz_ltL : 8 * Tz < L) (hN1 : 4 * Tz < o.t (N + 1))
    (hsd_z : (L : ℝ)⁻¹ < sd Ω z.1)
    (hnoNear : ∀ s ≤ 8 * Tz, ¬ Near Ω L ε z s)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ Tz)
    (hact : chiFlight o N (4 * c_0 * (L : ℝ)⁻¹) ρ k t ≠ 0) :
    min ((1 / 2 : ℝ) * ε) ((1 / 2 : ℝ) * (L : ℝ)⁻¹) ≤
      ‖z.1 - o.atFlight k (2 * ρ * t)‖ + ‖ρ • z.2.val - ρ • o.u k‖ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 1 ≤ L := le_trans hk1 (le_trans hkN hN_le); exact_mod_cast (by omega : 0 < L)
  have hLinv_pos : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL_pos
  let b_star : ℝ := 4 * c_0 * (L : ℝ)⁻¹
  have hb_pos : 0 < b_star := by positivity
  let s : ℝ := 2 * ρ * t
  have hdist_z_fr : ∀ y ∈ frontier Ω, (L : ℝ)⁻¹ < ‖z.1 - y‖ := fun y hy => by
    have hsd_eq : sd Ω z.1 = infDist z.1 Ωᶜ := by
      unfold sd; rw [infDist_zero_of_mem_closure (subset_closure hreg.1), sub_zero]
    have hy_c : y ∈ Ωᶜ := fun hmem => hy.2 (hΩ.2.2.1.interior_eq.symm ▸ hmem)
    have hle : sd Ω z.1 ≤ ‖z.1 - y‖ := by
      rw [hsd_eq, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy_c
    linarith
  have hsupp := chiFlight_support hb_pos k t hact
  by_cases h1 : s < o.t k
  · have hlo : o.t k - 2 * b_star < s := hsupp.1 hk1
    have hclose : ‖o.atFlight k s - o.y k‖ ≤ 2 * b_star := by
      rw [Orbit.atFlight, add_sub_cancel_left, norm_smul, hreg.speed k, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have htri : ‖z.1 - o.y k‖ ≤ ‖z.1 - o.atFlight k s‖ + ‖o.atFlight k s - o.y k‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z.1 - o.atFlight k s) (o.atFlight k s - o.y k)
    have hzy := hdist_z_fr (o.y k) (hreg.hit k)
    have h2b : 2 * b_star ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ := by dsimp only [b_star]; nlinarith only [hc0_le, hLinv_pos]
    have hpos_ge : (1 / 2 : ℝ) * (L : ℝ)⁻¹ ≤ ‖z.1 - o.atFlight k s‖ := by linarith
    exact (min_le_right _ _).trans (le_add_of_le_of_nonneg hpos_ge (norm_nonneg _))
  · by_cases h2 : o.t (k + 1) ≤ s
    · have hk_ltN : k < N := by
        by_contra hge; have hkEq : k = N := by omega
        rw [hkEq] at h2
        have hs3 : s ≤ 3 * Tz := by dsimp only [s]; nlinarith only [ht0, htT, hρ2]
        linarith
      have hhi : s < o.t (k + 1) + 2 * b_star := hsupp.2 hk_ltN
      have hclose : ‖o.atFlight k s - o.y (k + 1)‖ ≤ 2 * b_star := by
        rw [← hreg.endpt k, Orbit.atFlight, Orbit.atFlight,
          show o.y k + (s - o.t k) • o.u k - (o.y k + (o.t (k + 1) - o.t k) • o.u k) = (s - o.t (k + 1)) • o.u k by module,
          norm_smul, hreg.speed k, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have htri : ‖z.1 - o.y (k + 1)‖ ≤ ‖z.1 - o.atFlight k s‖ + ‖o.atFlight k s - o.y (k + 1)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z.1 - o.atFlight k s) (o.atFlight k s - o.y (k + 1))
      have hzy := hdist_z_fr (o.y (k + 1)) (hreg.hit (k + 1))
      have h2b : 2 * b_star ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ := by dsimp only [b_star]; nlinarith only [hc0_le, hLinv_pos]
      have hpos_ge : (1 / 2 : ℝ) * (L : ℝ)⁻¹ ≤ ‖z.1 - o.atFlight k s‖ := by linarith
      exact (min_le_right _ _).trans (le_add_of_le_of_nonneg hpos_ge (norm_nonneg _))
    · -- Interior of flight k: o.t k ≤ s < o.t (k + 1) → ¬ Near Ω L ε z s!
      push Not at h1 h2
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le hreg.2.2.1 (hreg.mono.monotone (by omega))) h1
      have hs_le8 : s ≤ 8 * Tz := by dsimp only [s]; nlinarith only [ht0, htT, hρ2]
      have hs_leL : s ≤ L := (hs_le8.trans_lt hTz_ltL).le
      have hnn := hnoNear s hs_le8
      have hsep : ε < ‖o.atFlight k s - z.1‖ + ‖o.u k - z.2.val‖ := by
        by_contra hle; push Not at hle
        exact hnn ⟨hs_pos, hs_leL, o, hreg, k, hk1, le_trans hkN hN_le, h1, h2, hle⟩
      have hvel : ‖ρ • z.2.val - ρ • o.u k‖ = ρ * ‖o.u k - z.2.val‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
      rw [norm_sub_rev z.1, hvel]
      have h12 : (1 / 2 : ℝ) * (‖o.atFlight k s - z.1‖ + ‖o.u k - z.2.val‖) ≤
          ‖o.atFlight k s - z.1‖ + ρ * ‖o.u k - z.2.val‖ := by
        nlinarith only [hρ1, norm_nonneg (o.atFlight k s - z.1), norm_nonneg (o.u k - z.2.val)]
      exact (min_le_left _ _).trans (by linarith only [hsep, h12])


end Weyl.Dyn
