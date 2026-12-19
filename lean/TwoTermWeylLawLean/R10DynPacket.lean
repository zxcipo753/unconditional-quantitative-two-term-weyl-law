module

public import TwoTermWeylLawLean.R10DynPacketGlued
public import TwoTermWeylLawLean.Chord
public import TwoTermWeylLawLean.UniformTube

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate ComplexInnerProductSpace SchwartzMap

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 6: Modular Helpers and `PacketRun` Bundle for `PacketComparison` -/

/-- Chart evaluation point `y + ch.Q.symm (insertV (Fin.last n) q (ch.φ q))` is `C^∞` and equals `y` at `0`. -/
private theorem chartMap_contDiff_and_zero {Ω : Set (V (n + 1))} {y : V (n + 1)} (ch : BoundaryChart Ω y) :
    let z_y : V n → V (n + 1) := fun q => y + ch.Q.symm (insertV (Fin.last n) q (ch.φ q))
    ContDiff ℝ ∞ z_y ∧ z_y 0 = y := by
  intro z_y
  refine ⟨contDiff_const.add (ch.Q.symm.toContinuousLinearMap.contDiff.comp
      ((insertLastCLM n).contDiff.comp (contDiff_id.prodMk ch.hφ_smooth))), ?_⟩
  have h0 : insertV (Fin.last n) (0 : V n) (ch.φ 0) = 0 := by
    ext l; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨j, rfl⟩
    · simp [insertV_apply_self, ch.hφ_zero]
    · simp only [insertV_apply_succAbove]; rfl
  simp [z_y, h0]

/-- `q ↦ wallTraceVal Ω w f (z_y q)` is `ContDiffAt ℝ r` at `0` for every smooth `f` and `y ∈ frontier Ω`. -/
private theorem wallTraceVal_chart_contDiffAt {Ω : Set (V (n + 1))} (hΩ : Domain Ω) (w : Wall)
    {y : V (n + 1)} (hy : y ∈ frontier Ω) (ch : BoundaryChart Ω y) (r : ℕ)
    {f : Func (n + 1)} (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ r (fun q : V n =>
      wallTraceVal Ω w f (y + ch.Q.symm (insertV (Fin.last n) q (ch.φ q)))) 0 := by
  let z_y : V n → V (n + 1) := fun q => y + ch.Q.symm (insertV (Fin.last n) q (ch.φ q))
  obtain ⟨hz_cd, hz0⟩ := chartMap_contDiff_and_zero ch
  refine ContDiffAt.of_le ?_ (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  cases w with
  | dirichlet => exact hf.contDiffAt.comp 0 hz_cd.contDiffAt
  | neumann =>
    have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) (z_y 0) := by
      change ContDiffAt ℝ ∞ (sd Ω) ((fun q => y + ch.Q.symm (insertV (Fin.last n) q (ch.φ q))) 0)
      rw [hz0]; exact hΩ.2.2.2.2 y hy
    have hn_cd : ContDiffAt ℝ ∞ (normal Ω) (z_y 0) := by
      have heq : normal Ω = fun q => -gradient (sd Ω) q := by ext q; simp [normal]
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
        (hsd_cd.fderiv_right (by simp))).neg
    exact ((hf.contDiffAt.fderiv_right (by simp)).comp 0 hz_cd.contDiffAt).clm_apply (hn_cd.comp 0 hz_cd.contDiffAt)

/-- Linearity of `iteratedFDeriv ℝ r _ 0` on finite sums of `ContDiffAt ℝ r _ 0` functions. -/
private theorem iteratedFDeriv_finset_sum_zero {ι : Type*} (s : Finset ι) (r : ℕ)
    (f : ι → V n → ℂ) (hf : ∀ i ∈ s, ContDiffAt ℝ r (f i) 0) :
    iteratedFDeriv ℝ r (∑ i ∈ s, f i) 0 = ∑ i ∈ s, iteratedFDeriv ℝ r (f i) 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact iteratedFDeriv_const_zero_apply r 0
  | insert a s ha ih =>
    have hcs : ContDiffAt ℝ r (∑ i ∈ s, f i) 0 := by
      have heq : (∑ i ∈ s, f i) = fun q => ∑ i ∈ s, f i q := funext fun q => Finset.sum_apply q s f
      rw [heq]; exact ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      iteratedFDeriv_add_apply (hf a (Finset.mem_insert_self a s)) hcs,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Bundled opaque parameters for a single positive-time packet-comparison run.
Keeping all constants as structure fields prevents `isDefEq` / `positivity` from unfolding nested `let`s. -/
private structure PacketRun (n : ℕ) where
  Ω : Set (V (n + 1))
  hΩ : Domain Ω
  w : Wall
  S : Spectrum (n + 1)
  hS : BasisFor Ω (w.D Ω) 0 S
  β : ℝ
  hβ : 0 < β
  hβ' : β < 1 / 2
  u : ℝ
  hu : 0 < u
  -- Atlas, collar, liftWall, spacing, step bounds
  r₀ : ℝ
  B : ℕ → ℝ
  hr₀ : 0 < r₀
  hB_nn : ∀ m, 0 ≤ B m
  ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y
  hch_r : ∀ y hy, (ch_at y hy).r = r₀
  hch_B : ∀ y hy m q, ‖iteratedFDeriv ℝ m (ch_at y hy).φ q‖ ≤ B m
  r_c : ℝ
  C_col : ℝ
  hr_c : 0 < r_c
  hCcol : 1 ≤ C_col
  hcol2 : ∀ x : V (n + 1), |sd Ω x| ≤ r_c →
    ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω ∧
    ContDiffAt ℝ ∞ (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ ≤ C_col
  C_lift : ℝ
  hClift : 1 ≤ C_lift
  hlift_bd : ∀ (w' : Wall) (v : Func (n + 1)), ContDiff ℝ ∞ v → ∀ M : ℝ, 0 ≤ M →
    (∀ y ∈ frontier Ω, ∃ ch : BoundaryChart Ω y, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun q : V n => wallTraceVal Ω w' v (y + ch.Q.symm (insertV (Fin.last n) q (ch.φ q)))) 0‖ ≤ M) →
    ∀ x : V (n + 1), ‖liftWall Ω r_c hr_c w' v x‖ ≤ C_lift * M ∧ ‖lap (liftWall Ω r_c hr_c w' v) x‖ ≤ C_lift * M
  c_sp : ℝ
  hc_sp : 0 < c_sp
  C_st : ℝ
  hCst1 : 1 ≤ C_st
  hCst : ∀ s : ℝ, |deriv unitStep s| ≤ C_st ∧ |deriv (deriv unitStep) s| ≤ C_st
  c_0 : ℝ
  hc0_pos : 0 < c_0
  hc0_20 : c_0 ≤ 1 / 20
  hc0_rc : 8 * c_0 ≤ r_c
  hc0_r0 : 16 * c_0 ≤ r₀
  hc0_sp : 40 * c_0 ≤ c_sp
  hc0_col : 16 * C_col * c_0 ≤ 1
  hc0_B2 : 2000 * (B 2 + 1) * c_0 ≤ 1
  -- Orders & asymptotic bounds
  K : ℕ
  m_dec : ℕ
  m_ov : ℕ
  hm_dec_ge : 2 * (n + 30) ≤ m_dec
  hm_ov_ge : 20 / (1 / 2 - β) < (m_ov : ℝ)
  C_pair : ℝ
  P_pair : ℕ
  m_pair : ℕ
  hCpair : 1 ≤ C_pair
  hpair : ∀ {r' : ℝ}, 0 < r' →
    ∀ {y : V (n + 1)} (ch : BoundaryChart Ω y), ch.r = r' → (∀ m q, ‖iteratedFDeriv ℝ m ch.φ q‖ ≤ B m) →
    ∀ {y' : V (n + 1)} (ch' : BoundaryChart Ω y'), ch'.r = r' → (∀ m q, ‖iteratedFDeriv ℝ m ch'.φ q‖ ≤ B m) →
    ‖y' - y‖ < r' / 2 →
    ∀ {p_in : V (n + 1)} {α : ℝ}, ‖p_in‖ ≤ 2 → 0 < α → α ≤ 1 → α / 2 ≤ |(ch.Q p_in) (Fin.last n)| →
    ∀ {h : ℝ}, 0 < h → h ≤ 1 →
    ∀ {b_s t₀ t : ℝ}, 0 ≤ b_s → b_s ≤ 1 → 100 * B 2 * b_s ≤ α / 4 → |t - t₀| ≤ b_s →
    ∀ (F_in : Fin (K + 1) → 𝓢(V (n + 1), ℂ)),
      let p_loc := ch.Q p_in
      let p_out := ch.Q.symm (reflectLast n p_loc)
      let F_loc := fun j => compLIE ch.Q (F_in j)
      let F_out := fun j => compLIE ch.Q.symm (reflectProfiles ch.φ p_loc w K F_loc j)
      let v_pair : Func (n + 1) := fun x =>
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          (freeWave h y p_in t₀ (F_in j) t x + freeWave h y p_out t₀ (F_out j) t x)
      let vt_pair : Func (n + 1) := fun x =>
        ∑ j : Fin (K + 1), ((Real.sqrt h : ℂ) ^ j.1) *
          (Complex.I * (h : ℂ) * lap (freeWave h y p_in t₀ (F_in j) t) x +
            Complex.I * (h : ℂ) * lap (freeWave h y p_out t₀ (F_out j) t) x)
      ∀ m ≤ 2,
        ‖iteratedFDeriv ℝ m (fun q : V n => wallTraceVal Ω w v_pair (y' + ch'.Q.symm (insertV (Fin.last n) q (ch'.φ q)))) 0‖ ≤
          C_pair * (1 / α) ^ P_pair * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) *
            (Real.sqrt h) ^ (K + 1) * gradedNorm K m_pair (stepLoss (n := n) w K) F_loc ∧
        ‖iteratedFDeriv ℝ m (fun q : V n => wallTraceVal Ω w vt_pair (y' + ch'.Q.symm (insertV (Fin.last n) q (ch'.φ q)))) 0‖ ≤
          C_pair * (1 / α) ^ P_pair * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) *
            (Real.sqrt h) ^ (K + 1) * gradedNorm K m_pair (stepLoss (n := n) w K) F_loc
  C_sep : ℝ
  hCsep : 1 ≤ C_sep
  hsep : ∀ {y : V (n + 1)}, y ∈ frontier Ω → ∀ (ch : BoundaryChart Ω y), (∀ k q, ‖iteratedFDeriv ℝ k ch.φ q‖ ≤ B k) →
    ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ (y₀ : V (n + 1)) {p : V (n + 1)}, ‖p‖ ≤ 2 →
    ∀ (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ)) (w' : Wall) (t : ℝ) {D : ℝ}, 0 < D →
    D ≤ ‖y - (y₀ + (2 * (t - t₀)) • p)‖ → ∀ r ≤ 2,
      ‖iteratedFDeriv ℝ r (fun q : V n =>
        wallTraceVal Ω w' (freeWave h y₀ p t₀ F t) (y + ch.Q.symm (insertV (Fin.last n) q (ch.φ q)))) 0‖ ≤
        C_sep * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (Real.sqrt h / D) ^ m_dec *
          (1 + 2 * |t - t₀|) ^ (m_dec + n + 4) * schwartzL2 (m_dec + n + 4) F
  C_sepL : ℝ
  hCsepL : 1 ≤ C_sepL
  hsepL : ∀ {y : V (n + 1)}, y ∈ frontier Ω → ∀ (ch : BoundaryChart Ω y), (∀ k q, ‖iteratedFDeriv ℝ k ch.φ q‖ ≤ B k) →
    ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ (y₀ : V (n + 1)) {p : V (n + 1)}, ‖p‖ ≤ 2 →
    ∀ (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ)) (w' : Wall) (t : ℝ) {D : ℝ}, 0 < D →
    D ≤ ‖y - (y₀ + (2 * (t - t₀)) • p)‖ → ∀ r ≤ 2,
      ‖iteratedFDeriv ℝ r (fun q : V n =>
        wallTraceVal Ω w' (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x)
          (y + ch.Q.symm (insertV (Fin.last n) q (ch.φ q)))) 0‖ ≤
        C_sepL * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * (Real.sqrt h / D) ^ m_dec *
          (1 + 2 * |t - t₀|) ^ (m_dec + n + 4) * schwartzL2 (m_dec + n + 6) F
  m_tot : ℕ
  hm_pair_le : m_pair ≤ m_tot
  hm_dec_le : m_dec + n + 6 ≤ m_tot
  hm_ov_le : m_ov ≤ m_tot
  C_step : ℝ
  γ_sem : ℝ
  hCstep : 1 ≤ C_step
  hγ_nn : 0 ≤ γ_sem
  G0 : ℝ
  hG0_nn : 0 ≤ G0
  -- Aggregate opaque constants
  T_fl : ℝ
  hTfl_eq : T_fl = 1 + 2 * (diam Ω + 2)
  hTfl_ge1 : 1 ≤ T_fl
  C_bd_core : ℝ
  hCbd_core_eq : C_bd_core = C_pair * C_step * G0
  hCbd_core_nn : 0 ≤ C_bd_core
  C_bd_sep : ℝ
  hCbd_sep_eq : C_bd_sep = (K + 1 : ℝ) * (C_sep + C_sepL) * (1 + 6 * C_st / (4 * c_0)) * T_fl ^ (m_dec + n + 4) * G0
  hCbd_sep_nn : 0 ≤ C_bd_sep
  C_bd : ℝ
  hCbd_eq : C_bd = C_bd_core + 4 * C_bd_sep
  hCbd_nn : 0 ≤ C_bd
  C_int : ℝ
  hCint_eq : C_int = (K + 1 : ℝ) * (6 * C_st / (4 * c_0)) * (1 + ((n + 1 : ℕ) : ℝ)) ^ m_dec *
    Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) * T_fl ^ (m_dec + (n + 1)) * G0
  hCint_nn : 0 ≤ C_int
  C_duh : ℝ
  hCduh_eq : C_duh = Real.sqrt (vol Ω) * (C_int + 2 * C_lift * C_bd) + 2 * Real.sqrt (vol Ω) * C_lift * C_bd
  hCduh_nn : 0 ≤ C_duh
  C_comp : ℝ
  hCcomp_eq : C_comp = (K + 1 : ℝ) * ((1 + ((n + 1 : ℕ) : ℝ)) ^ m_dec * schwartzL2 m_dec (gaussSchwartz (d := n + 1))) * G0
  hCcomp_nn : 0 ≤ C_comp
  C_ov : ℝ
  hCov_eq : C_ov = (K + 1 : ℝ) * (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ m_ov *
    schwartzL2 m_ov (gaussSchwartz (d := n + 1)) * T_fl ^ m_ov * (G0 + schwartzL2 m_ov (gaussSchwartz (d := n + 1)))
  hCov_nn : 0 ≤ C_ov
  -- Run-specific parameters (h, L, z, o, N, ρ, T)
  h : ℝ
  hh : 0 < h
  hh16 : h ≤ 1 / 16
  hh1 : h ≤ 1
  L : ℕ
  hL1 : 1 ≤ L
  hL_pos : (0 : ℝ) < (L : ℝ)
  hL_ge1 : (1 : ℝ) ≤ (L : ℝ)
  hLinv_pos : 0 < (L : ℝ)⁻¹
  hLinv_le1 : (L : ℝ)⁻¹ ≤ 1
  z : State (n + 1)
  o : Orbit (n + 1)
  N : ℕ
  hreg : Regular Ω z o
  Tz : ℝ
  hTz_eq : Tz = Budget.duration Ω L (h ^ β) z
  hTz_pos : 0 < Tz
  hTz_ge : u ≤ Tz
  hTz_ltL : 8 * Tz < (L : ℝ)
  hN_le : N ≤ L
  hN1_gt : 4 * Tz < o.t (N + 1)
  hsd_z : (L : ℝ)⁻¹ < sd Ω z.1
  hnoNear : ∀ s ≤ 8 * Tz, ¬ Near Ω L (h ^ β) z s
  hnoThin : ∀ s ∈ Icc (-(2 + diam Ω)) (2 * (L : ℝ) + (2 + diam Ω)),
    Impact.flow Ω s z ∉ Collar.thin Ω ((L : ℝ)⁻¹ ^ 2) (L : ℝ)⁻¹
  ρ : ℝ
  hρ : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
  hρ_pos : 0 < ρ
  T : ℝ
  hT0 : 0 ≤ T
  hT_le : T ≤ Tz
  -- Derived Ehrenfest & orbit inequalities
  hexp_sem : Real.exp (γ_sem * (L : ℝ)) ≤ h ^ (-(1 / 2 : ℝ))
  hL_Ppair : (L : ℝ) ^ P_pair ≤ h ^ (-(1 / 2 : ℝ))
  hL_pow4 : (L : ℝ) ^ 4 ≤ h ^ (-(1 / 2 : ℝ))
  hD_ratio : Real.sqrt h / (c_0 * (L : ℝ)⁻¹ ^ 2) ≤ h ^ (1 / 4 : ℝ)
  hR_ratio : Real.sqrt h / (L : ℝ)⁻¹ ≤ h ^ (1 / 4 : ℝ)
  hβ_le_Linv : h ^ β ≤ (L : ℝ)⁻¹
  hb_le_u : 4 * c_0 * (L : ℝ)⁻¹ ≤ u
  hb_le1 : 4 * c_0 * (L : ℝ)⁻¹ ≤ 1
  halpha : ∀ j : ℕ, 1 ≤ j → j ≤ N → (L : ℝ)⁻¹ < Charge.alpha Ω o j
  hgap : ∀ k : ℕ, 1 ≤ k → k ≤ N → o.t k + 5 * (4 * c_0 * (L : ℝ)⁻¹) < o.t (k + 1)
  hgrad_k : ∀ k ≤ N, gradedNorm K m_tot (stepLoss (n := n) w K) (flightRec hreg ch_at w K h ρ k).F ≤
    Real.exp (γ_sem * (L : ℝ)) * G0
  hgrad_loc : ∀ k < N,
    let prev := flightRec hreg ch_at w K h ρ k
    let next := flightRec hreg ch_at w K h ρ (k + 1)
    let ch := ch_at (o.y (k + 1)) (hreg.hit (k + 1))
    gradedNorm K m_tot (stepLoss (n := n) w K)
      (fun j => compLIE ch.Q (freeEvol (next.tRef - prev.tRef) (prev.F j))) ≤
      C_step * Real.exp (γ_sem * (L : ℝ)) * G0
  hδ_pow_core : (Real.sqrt h) ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 10) * (Real.sqrt h) ^ (K + 1) ≤ h ^ 10
  hδ_pow_sep : (Real.sqrt h) ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 8) * (h ^ (1 / 4 : ℝ)) ^ m_dec ≤ h ^ 10

private def PacketRun.fl (P : PacketRun n) : ℕ → FlightData n P.K :=
  flightRec P.hreg P.ch_at P.w P.K P.h P.ρ

private def PacketRun.δ (P : PacketRun n) : ℝ := Real.sqrt P.h

private def PacketRun.b_star (P : PacketRun n) : ℝ := 4 * P.c_0 * (P.L : ℝ)⁻¹

private theorem PacketRun.hcol1 (P : PacketRun n) :
    ∀ x : V (n + 1), |sd P.Ω x| ≤ P.r_c → ContDiffAt ℝ ∞ (sd P.Ω) x ∧ retract P.Ω x ∈ frontier P.Ω :=
  fun x hx => ⟨(P.hcol2 x hx).1, (P.hcol2 x hx).2.1⟩

private theorem PacketRun.hδ_pos (P : PacketRun n) : 0 < P.δ := Real.sqrt_pos.mpr P.hh
private theorem PacketRun.hδ_le1 (P : PacketRun n) : P.δ ≤ 1 := Real.sqrt_le_one.mpr P.hh1
private theorem PacketRun.hb_pos (P : PacketRun n) : 0 < P.b_star := by
  dsimp only [PacketRun.b_star]
  exact mul_pos (mul_pos (by norm_num) P.hc0_pos) P.hLinv_pos

private theorem PacketRun.hfl_theta (P : PacketRun n) (k : ℕ) : ‖(P.fl k).θ‖ = 1 :=
  flightRec_norm_theta P.hreg P.ch_at P.w P.K P.h P.ρ k

private theorem PacketRun.hfl_p (P : PacketRun n) (k : ℕ) : ‖(P.fl k).p‖ ≤ 2 := by
  dsimp only [PacketRun.fl]
  rw [flightRec_norm_p P.hreg P.ch_at P.w P.K P.h P.hρ_pos.le k]
  linarith [P.hρ.2]

private theorem PacketRun.hL_h12 (P : PacketRun n) : (P.L : ℝ) ≤ P.h ^ (-(1 / 2 : ℝ)) :=
  (le_self_pow₀ P.hL_ge1 (by norm_num : 4 ≠ 0)).trans P.hL_pow4

private theorem PacketRun.h2h_le1 (P : PacketRun n) : 2 * P.h ^ (1 / 2 : ℝ) ≤ 1 := by
  have hsq := Real.sqrt_le_sqrt P.hh16
  rw [Real.sqrt_eq_rpow] at hsq
  have h14 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by norm_num
  linarith

/-- Helper 1: Separated single-flight `C^2_u` boundary trace bound for both `v` and `i h Δ v`. -/
private theorem packet_sep_flight_bound (P : PacketRun n)
    {s : ℝ} {y : V (n + 1)} (hy : y ∈ frontier P.Ω)
    {k : ℕ} (hk : k ≤ P.N)
    (hdist : P.c_0 * (P.L : ℝ)⁻¹ ^ 2 ≤ ‖y - P.o.atFlight k (2 * P.ρ * s)‖)
    (hdt : |s - (P.fl k).tRef| ≤ diam P.Ω + 2)
    {r : ℕ} (hr : r ≤ 2) :
    let ch_y := P.ch_at y hy
    let z_y : V n → V (n + 1) := fun q => y + ch_y.Q.symm (insertV (Fin.last n) q (ch_y.φ q))
    ‖iteratedFDeriv ℝ r (fun q : V n =>
      wallTraceVal P.Ω P.w (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
        freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) (z_y q)) 0‖ ≤
      (P.K + 1 : ℝ) * P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) ∧
    ‖iteratedFDeriv ℝ r (fun q : V n =>
      wallTraceVal P.Ω P.w (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
        (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) x)) (z_y q)) 0‖ ≤
      (P.K + 1 : ℝ) * P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) := by
  intro ch_y z_y
  have hδ := P.hδ_pos
  have hδ1 := P.hδ_le1
  have hD_pos : 0 < P.c_0 * (P.L : ℝ)⁻¹ ^ 2 := mul_pos P.hc0_pos (sq_pos_of_pos P.hLinv_pos)
  have hcenter : (P.fl k).y + (2 * (s - (P.fl k).tRef)) • (P.fl k).p = P.o.atFlight k (2 * P.ρ * s) :=
    flightRec_center P.hreg P.ch_at P.w P.K P.h P.hρ_pos.ne' k s
  have hdist' : P.c_0 * (P.L : ℝ)⁻¹ ^ 2 ≤ ‖y - ((P.fl k).y + (2 * (s - (P.fl k).tRef)) • (P.fl k).p)‖ :=
    hcenter.symm ▸ hdist
  have hsum_it : ∀ (g : Fin (P.K + 1) → Func (n + 1)), (∀ j, ContDiff ℝ ∞ (g j)) →
      iteratedFDeriv ℝ r (fun q : V n => wallTraceVal P.Ω P.w (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * g j x) (z_y q)) 0 =
      ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) • iteratedFDeriv ℝ r (fun q : V n => wallTraceVal P.Ω P.w (g j) (z_y q)) 0 := fun g hg => by
    have hfn : (fun q : V n => wallTraceVal P.Ω P.w (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * g j x) (z_y q)) =
        ∑ j : Fin (P.K + 1), fun q => ((P.δ : ℂ) ^ j.1) • wallTraceVal P.Ω P.w (g j) (z_y q) := by
      ext q; rw [wallTraceVal_finset_sum Finset.univ P.Ω P.w _ (fun j _ => contDiff_const.mul (hg j)), Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => by rw [wallTraceVal_const_mul P.Ω P.w _ (hg j)]; rfl
    rw [hfn, iteratedFDeriv_finset_sum_zero Finset.univ r _ fun j _ =>
      (wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r (hg j)).const_smul ((P.δ : ℂ) ^ j.1)]
    refine Finset.sum_congr rfl fun j _ => by
      change iteratedFDeriv ℝ r (((P.δ : ℂ) ^ j.1) • fun q : V n => wallTraceVal P.Ω P.w (g j) (z_y q)) 0 = _
      exact iteratedFDeriv_const_smul_apply (wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r (hg j))
  have hδ_le8 : P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 6) ≤ P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 8) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hdt_pow : (1 + 2 * |s - (P.fl k).tRef|) ^ (P.m_dec + n + 4) ≤ P.T_fl ^ (P.m_dec + n + 4) :=
    pow_le_pow_left₀ (by linarith [abs_nonneg (s - (P.fl k).tRef)]) (by rw [P.hTfl_eq]; linarith) _
  have hD_pow : (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec ≤ (P.h ^ (1 / 4 : ℝ)) ^ P.m_dec :=
    pow_le_pow_left₀ (div_nonneg hδ.le hD_pos.le) P.hD_ratio P.m_dec
  have hsch_le : ∀ j : Fin (P.K + 1), schwartzL2 (P.m_dec + n + 6) ((P.fl k).F j) ≤ P.h ^ (-(1 / 2 : ℝ)) * P.G0 := fun j => by
    have hm1 : P.m_dec + n + 6 ≤ P.m_tot + (P.K - j.1) * stepLoss (n := n) P.w P.K :=
      le_trans P.hm_dec_le (Nat.le_add_right _ _)
    exact (schwartzL2_le_gradedNorm P.K P.m_tot _ _ j hm1).trans
      ((P.hgrad_k k hk).trans (mul_le_mul_of_nonneg_right P.hexp_sem P.hG0_nn))
  have h10_half : P.h ^ (10 : ℝ) * P.h ^ (-(1 / 2 : ℝ)) = P.h ^ (19 / 2 : ℝ) := by
    rw [← Real.rpow_add P.hh]; norm_num
  have hδj : ∀ j : Fin (P.K + 1), ‖(P.δ : ℂ) ^ j.1‖ ≤ 1 := fun j => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]; exact pow_le_one₀ hδ.le hδ1
  have hδ_pow_sep_r : P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 8) * (P.h ^ (1 / 4 : ℝ)) ^ P.m_dec ≤ P.h ^ (10 : ℝ) := by
    simpa [Real.rpow_natCast, PacketRun.δ] using P.hδ_pow_sep
  have hTfl_pow_nn : 0 ≤ P.T_fl ^ (P.m_dec + n + 4) := pow_nonneg (by linarith [P.hTfl_ge1]) _
  constructor
  · rw [hsum_it _ (fun j => freeWave_contDiff_space P.h _ _ _ _ _)]
    refine (norm_sum_le _ _).trans ?_
    have hti : ∀ j : Fin (P.K + 1),
        ‖((P.δ : ℂ) ^ j.1) • iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w
          (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) (z_y q)) 0‖ ≤
        P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) := fun j => by
      rw [norm_smul]
      have hb := P.hsep hy ch_y (P.hch_B y hy) P.hh P.hh1 (P.fl k).y (P.hfl_p k) (P.fl k).tRef ((P.fl k).F j) P.w s
        hD_pos hdist' r hr
      have hsm : schwartzL2 (P.m_dec + n + 4) ((P.fl k).F j) ≤ P.h ^ (-(1 / 2 : ℝ)) * P.G0 :=
        (schwartzL2_mono (by omega) _).trans (hsch_le j)
      refine (mul_le_mul (hδj j) hb (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      have h1 : P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 6) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec ≤ P.h ^ (10 : ℝ) :=
        (mul_le_mul hδ_le8 hD_pow (pow_nonneg (div_nonneg hδ.le hD_pos.le) _) (Real.rpow_nonneg hδ.le _)).trans hδ_pow_sep_r
      have h2 := mul_le_mul h1 (mul_le_mul hdt_pow hsm (schwartzL2_nonneg _ _) hTfl_pow_nn)
        (mul_nonneg (pow_nonneg (by linarith [abs_nonneg (s - (P.fl k).tRef)]) _) (schwartzL2_nonneg _ _))
        (Real.rpow_nonneg P.hh.le _)
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [P.hCsep] : 0 ≤ P.C_sep)
      calc P.C_sep * P.δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec *
              (1 + 2 * |s - (P.fl k).tRef|) ^ (P.m_dec + n + 4) * schwartzL2 (P.m_dec + n + 4) ((P.fl k).F j)
          = P.C_sep * ((P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 6) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec) *
              ((1 + 2 * |s - (P.fl k).tRef|) ^ (P.m_dec + n + 4) * schwartzL2 (P.m_dec + n + 4) ((P.fl k).F j))) := by
            have hneg : -((n + 1 : ℕ) : ℝ) / 2 - 6 = -(((n + 1 : ℕ) : ℝ) / 2) - 6 := by ring
            rw [hneg]; ring
        _ ≤ P.C_sep * (P.h ^ (10 : ℝ) * (P.T_fl ^ (P.m_dec + n + 4) * (P.h ^ (-(1 / 2 : ℝ)) * P.G0))) := h3
        _ = P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) := by rw [← h10_half]; ring
    refine (Finset.sum_le_sum fun j _ => hti j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)
  · rw [hsum_it _ (fun j => contDiff_const.mul (smooth_lap (freeWave_contDiff_space P.h _ _ _ _ _)))]
    refine (norm_sum_le _ _).trans ?_
    have hti : ∀ j : Fin (P.K + 1),
        ‖((P.δ : ℂ) ^ j.1) • iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w
          (fun x => Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) x)
          (z_y q)) 0‖ ≤
        P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) := fun j => by
      rw [norm_smul]
      have hb := P.hsepL hy ch_y (P.hch_B y hy) P.hh P.hh1 (P.fl k).y (P.hfl_p k) (P.fl k).tRef ((P.fl k).F j) P.w s
        hD_pos hdist' r hr
      refine (mul_le_mul (hδj j) hb (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      have h1 : P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 8) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec ≤ P.h ^ (10 : ℝ) :=
        (mul_le_mul_of_nonneg_left hD_pow (Real.rpow_nonneg hδ.le _)).trans hδ_pow_sep_r
      have h2 := mul_le_mul h1 (mul_le_mul hdt_pow (hsch_le j) (schwartzL2_nonneg _ _) hTfl_pow_nn)
        (mul_nonneg (pow_nonneg (by linarith [abs_nonneg (s - (P.fl k).tRef)]) _) (schwartzL2_nonneg _ _))
        (Real.rpow_nonneg P.hh.le _)
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [P.hCsepL] : 0 ≤ P.C_sepL)
      calc P.C_sepL * P.δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec *
              (1 + 2 * |s - (P.fl k).tRef|) ^ (P.m_dec + n + 4) * schwartzL2 (P.m_dec + n + 6) ((P.fl k).F j)
          = P.C_sepL * ((P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 8) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec) *
              ((1 + 2 * |s - (P.fl k).tRef|) ^ (P.m_dec + n + 4) * schwartzL2 (P.m_dec + n + 6) ((P.fl k).F j))) := by
            have hneg : -((n + 1 : ℕ) : ℝ) / 2 - 8 = -(((n + 1 : ℕ) : ℝ) / 2) - 8 := by ring
            rw [hneg]; ring
        _ ≤ P.C_sepL * (P.h ^ (10 : ℝ) * (P.T_fl ^ (P.m_dec + n + 4) * (P.h ^ (-(1 / 2 : ℝ)) * P.G0))) := h3
        _ = P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) := by rw [← h10_half]; ring
    refine (Finset.sum_le_sum fun j _ => hti j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

/-- Helper 2: Boundary `C^2_u` bound on a core reflection window `|2 ρ s - o.t k₀| ≤ b_*`. -/
private theorem packet_bd_core_bound (P : PacketRun n)
    {s : ℝ} (hs : s ∈ Icc 0 P.Tz) {y : V (n + 1)} (hy : y ∈ frontier P.Ω)
    {k₀ : ℕ} (hk0_1 : 1 ≤ k₀) (hk0_N : k₀ ≤ P.N) (hwin : |2 * P.ρ * s - P.o.t k₀| ≤ P.b_star)
    {r : ℕ} (hr : r ≤ 2) :
    let ch_y := P.ch_at y hy
    let z_y : V n → V (n + 1) := fun q => y + ch_y.Q.symm (insertV (Fin.last n) q (ch_y.φ q))
    ‖iteratedFDeriv ℝ r (fun q : V n => wallTraceVal P.Ω P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s) (z_y q)) 0‖ ≤
      P.C_bd * P.h ^ 8 ∧
    ‖iteratedFDeriv ℝ r (fun q : V n => wallTraceVal P.Ω P.w (vtGlued P.fl P.o P.N P.b_star P.ρ P.h s) (z_y q)) 0‖ ≤
      P.C_bd * P.h ^ 8 := by
  intro ch_y z_y
  obtain ⟨hprev1, hcurr1, hoth0, hder0⟩ := chiFlight_core_window P.hb_pos P.hρ_pos P.hgap hk0_1 hk0_N hwin
  let prev := P.fl (k₀ - 1)
  let next := P.fl k₀
  have hk0_succ : (k₀ - 1) + 1 = k₀ := by omega
  have hk0_int : ((k₀ - 1 : ℕ) : ℤ) + 1 = (k₀ : ℤ) := by omega
  let y_k : V (n + 1) := P.o.y (((k₀ - 1 : ℕ) : ℤ) + 1)
  have hyk_eq : y_k = P.o.y k₀ := by dsimp only [y_k]; rw [hk0_int]
  let ch_k := P.ch_at y_k (P.hreg.hit (((k₀ - 1 : ℕ) : ℤ) + 1))
  let Δt : ℝ := next.tRef - prev.tRef
  let F_in : Fin (P.K + 1) → 𝓢(V (n + 1), ℂ) := fun j => freeEvol Δt (prev.F j)
  let p_in : V (n + 1) := prev.p
  let p_loc : V (n + 1) := ch_k.Q p_in
  let p_out : V (n + 1) := ch_k.Q.symm (reflectLast n p_loc)
  let F_loc : Fin (P.K + 1) → 𝓢(V (n + 1), ℂ) := fun j => compLIE ch_k.Q (F_in j)
  let F_out : Fin (P.K + 1) → 𝓢(V (n + 1), ℂ) := fun j => compLIE ch_k.Q.symm (reflectProfiles ch_k.φ p_loc P.w P.K F_loc j)
  have hnext_eq : next = flightRec P.hreg P.ch_at P.w P.K P.h P.ρ ((k₀ - 1) + 1) := by
    dsimp only [next, PacketRun.fl]; rw [hk0_succ]
  have hp_out_eq : p_out = next.p := by
    have h1 := flightRec_reflect_p P.hΩ P.hreg P.ch_at P.w P.K P.h P.ρ (k₀ - 1)
    simpa only [p_out, p_loc, p_in, ch_k, y_k, prev, next, PacketRun.fl, hk0_succ] using h1
  have hF_out_eq : F_out = next.F := by
    funext j
    have hnext_tRef : next.tRef = P.o.t (((k₀ - 1 : ℕ) : ℤ) + 1) / (2 * P.ρ) := by rw [hnext_eq]; rfl
    change (compLIE ch_k.Q.symm) (reflectProfiles ch_k.φ p_loc P.w P.K F_loc j) = next.F j
    rw [hnext_eq]
    dsimp only [flightRec, F_loc, F_in, p_loc, p_in, Δt, ch_k, y_k, prev, PacketRun.fl]
    rw [hnext_tRef]
  have hpair_sum : ∀ f : ℕ → ℂ, (∀ k ≤ P.N, k ≠ k₀ - 1 → k ≠ k₀ → f k = 0) →
      (∑ k ∈ Finset.range (P.N + 1), f k) = f (k₀ - 1) + f k₀ := fun f hf => by
    have hsub : ({k₀ - 1, k₀} : Finset ℕ) ⊆ Finset.range (P.N + 1) := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub (fun k hk hnot => hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      (fun h1 => hnot (by simp [h1])) (fun h2 => hnot (by simp [h2]))),
      Finset.sum_pair (by omega : k₀ - 1 ≠ k₀)]
  by_cases hnear : ‖y - P.o.y k₀‖ < P.r₀ / 2
  · -- Subcase A1: near hit y_{k₀}, apply P.hpair!
    have hnear' : ‖y - y_k‖ < P.r₀ / 2 := hyk_eq.symm ▸ hnear
    have hv_pair_eq : vGlued P.fl P.o P.N P.b_star P.ρ P.h s = fun x => next.θ *
        ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          (freeWave P.h y_k p_in next.tRef (F_in j) s x + freeWave P.h y_k p_out next.tRef (F_out j) s x) := by
      ext x; unfold vGlued
      rw [hpair_sum _ (fun k hk h1 h2 => by rw [hoth0 k hk h1 h2]; simp)]
      rw [hprev1, hcurr1, Complex.ofReal_one, one_mul, one_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsh := flightRec_shift_freeWave P.hreg P.ch_at P.w P.K P.h P.hρ_pos.ne' (k₀ - 1) j s x
      simp only [hk0_succ] at hsh
      have hnext_y : next.y = y_k := by rw [hnext_eq]; rfl
      rw [← hp_out_eq, ← hF_out_eq, hnext_y]
      change (P.fl (k₀ - 1)).θ * (((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl (k₀ - 1)).y (P.fl (k₀ - 1)).p (P.fl (k₀ - 1)).tRef ((P.fl (k₀ - 1)).F j) s x) +
          next.θ * (((P.δ : ℂ) ^ j.1) * freeWave P.h y_k p_out next.tRef (F_out j) s x) = _
      dsimp only [next, y_k, p_in, F_in, Δt, prev, PacketRun.fl] at hsh ⊢
      linear_combination ((P.δ : ℂ) ^ j.1) * hsh
    have hvt_pair_eq : vtGlued P.fl P.o P.N P.b_star P.ρ P.h s = fun x => next.θ *
        ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          (Complex.I * (P.h : ℂ) * lap (freeWave P.h y_k p_in next.tRef (F_in j) s) x +
            Complex.I * (P.h : ℂ) * lap (freeWave P.h y_k p_out next.tRef (F_out j) s) x) := by
      ext x; unfold vtGlued
      rw [hpair_sum _ (fun k hk h1 h2 => by rw [hder0 k hk, hoth0 k hk h1 h2]; simp)]
      rw [hder0 (k₀ - 1) (by omega), hder0 k₀ hk0_N, hprev1, hcurr1]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsh := flightRec_shift_lap_freeWave P.hreg P.ch_at P.w P.K P.h P.hρ_pos.ne' (k₀ - 1) j s x
      simp only [hk0_succ] at hsh
      have hnext_y : next.y = y_k := by rw [hnext_eq]; rfl
      rw [← hp_out_eq, ← hF_out_eq, hnext_y]
      change (P.fl (k₀ - 1)).θ * (((P.δ : ℂ) ^ j.1) * (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl (k₀ - 1)).y (P.fl (k₀ - 1)).p (P.fl (k₀ - 1)).tRef ((P.fl (k₀ - 1)).F j) s) x)) +
          next.θ * (((P.δ : ℂ) ^ j.1) * (Complex.I * (P.h : ℂ) * lap (freeWave P.h y_k p_out next.tRef (F_out j) s) x)) = _
      dsimp only [next, y_k, p_in, F_in, Δt, prev, PacketRun.fl] at hsh ⊢
      linear_combination ((P.δ : ℂ) ^ j.1) * hsh
    have hα_range := Charge.alpha_range P.hΩ P.hreg k₀
    have hα_gt : (P.L : ℝ)⁻¹ < Charge.alpha P.Ω P.o k₀ := P.halpha k₀ hk0_1 hk0_N
    have hp_last : Charge.alpha P.Ω P.o k₀ / 2 ≤ |(ch_k.Q p_in) (Fin.last n)| := by
      have hQ_n : ch_k.Q (normal P.Ω (P.o.y k₀)) = -axis (Fin.last n) := by
        have h1 := ch_k.hQ_normal; rw [map_neg] at h1
        rw [← hyk_eq]; exact neg_eq_iff_eq_neg.mp h1
      have hval : (ch_k.Q p_in) (Fin.last n) = -(P.ρ * Charge.alpha P.Ω P.o k₀) := by
        have h1 : inner ℝ (ch_k.Q p_in) (axis (Fin.last n)) = (ch_k.Q p_in) (Fin.last n) := by
          rw [axis, EuclideanSpace.inner_single_right]; simp
        rw [← h1, ← neg_neg (axis (Fin.last n)), ← hQ_n, inner_neg_right, ch_k.Q.inner_map_map]
        dsimp only [p_in, prev, PacketRun.fl]; rw [flightRec_p, real_inner_smul_left]
        unfold Charge.alpha
        have hsub : (k₀ : ℤ) - 1 = ((k₀ - 1 : ℕ) : ℤ) := by omega
        rw [hsub]
      rw [hval, abs_neg, abs_of_pos (mul_pos P.hρ_pos hα_range.1)]
      nlinarith only [P.hρ.1, hα_range.1]
    have hts_le : |s - next.tRef| ≤ P.b_star := by
      have heq : s - next.tRef = (2 * P.ρ * s - P.o.t k₀) / (2 * P.ρ) := by
        rw [hnext_eq]; simp only [flightRec, hk0_int]; field_simp [P.hρ_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos (by norm_num) P.hρ_pos)]
      exact (div_le_self (abs_nonneg _) (by linarith [P.hρ.1])).trans hwin
    have hbs_small : 100 * P.B 2 * P.b_star ≤ Charge.alpha P.Ω P.o k₀ / 4 := by
      have h1 : 100 * P.B 2 * P.b_star = (400 * P.B 2 * P.c_0) * (P.L : ℝ)⁻¹ := by dsimp only [PacketRun.b_star]; ring
      have h2 : 400 * P.B 2 * P.c_0 ≤ 1 / 4 := by nlinarith only [P.hc0_B2, P.hB_nn 2, P.hc0_pos]
      have h3 := mul_le_mul_of_nonneg_right h2 P.hLinv_pos.le
      linarith only [h1, h3, hα_gt]
    have hpair_bd := P.hpair P.hr₀ ch_k (P.hch_r _ _) (P.hch_B _ _) ch_y (P.hch_r _ _) (P.hch_B _ _) hnear'
      (P.hfl_p (k₀ - 1)) hα_range.1 hα_range.2 hp_last P.hh P.hh1 P.hb_pos.le P.hb_le1 hbs_small hts_le F_in
    have hFloc_bd : gradedNorm P.K P.m_pair (stepLoss (n := n) P.w P.K) F_loc ≤ P.C_step * P.h ^ (-(1 / 2 : ℝ)) * P.G0 := by
      have hmono : gradedNorm P.K P.m_pair (stepLoss (n := n) P.w P.K) F_loc ≤
          gradedNorm P.K P.m_tot (stepLoss (n := n) P.w P.K) F_loc := by
        unfold gradedNorm; exact Finset.sum_le_sum fun j _ => schwartzL2_mono (by have := P.hm_pair_le; omega) _
      have hl := P.hgrad_loc (k₀ - 1) (by omega)
      simp only [hk0_succ] at hl
      exact hmono.trans (hl.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left P.hexp_sem (by linarith [P.hCstep])) P.hG0_nn))
    have h1α : (1 / Charge.alpha P.Ω P.o k₀) ^ P.P_pair ≤ P.h ^ (-(1 / 2 : ℝ)) := by
      have h1 : 1 / Charge.alpha P.Ω P.o k₀ ≤ (P.L : ℝ) := by
        rw [div_le_iff₀ hα_range.1]
        have := mul_lt_mul_of_pos_left hα_gt P.hL_pos
        rw [mul_inv_cancel₀ P.hL_pos.ne'] at this
        exact this.le
      exact (pow_le_pow_left₀ (div_nonneg zero_le_one hα_range.1.le) h1 P.P_pair).trans P.hL_Ppair
    have hcore_final : P.C_pair * (1 / Charge.alpha P.Ω P.o k₀) ^ P.P_pair *
        P.δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) * P.δ ^ (P.K + 1) * gradedNorm P.K P.m_pair (stepLoss (n := n) P.w P.K) F_loc ≤
        P.C_bd * P.h ^ 8 := by
      have hstep1 : (1 / Charge.alpha P.Ω P.o k₀) ^ P.P_pair * (P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 10) * P.δ ^ (P.K + 1)) *
          gradedNorm P.K P.m_pair (stepLoss (n := n) P.w P.K) F_loc ≤
          P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (10 : ℝ) * (P.C_step * P.h ^ (-(1 / 2 : ℝ)) * P.G0) :=
        mul_le_mul (mul_le_mul h1α (by simpa [Real.rpow_natCast, PacketRun.δ] using P.hδ_pow_core)
            (mul_nonneg (Real.rpow_nonneg P.hδ_pos.le _) (pow_nonneg P.hδ_pos.le _)) (Real.rpow_nonneg P.hh.le _))
          hFloc_bd (gradedNorm_nonneg _ _ _ _) (mul_nonneg (Real.rpow_nonneg P.hh.le _) (Real.rpow_nonneg P.hh.le _))
      have hpow9 : P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (10 : ℝ) * P.h ^ (-(1 / 2 : ℝ)) = P.h ^ (9 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add P.hh, ← Real.rpow_add P.hh]; congr 1; norm_num
      have hh98 : P.h ^ (9 : ℝ) ≤ P.h ^ 8 := by
        rw [← Real.rpow_natCast P.h 8]; exact Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hstep1 (by linarith [P.hCpair] : 0 ≤ P.C_pair)
      have hbd_le : P.C_bd_core ≤ P.C_bd := by rw [P.hCbd_eq]; linarith only [P.hCbd_sep_nn]
      have hstep2 : P.C_bd_core * P.h ^ (9 : ℝ) ≤ P.C_bd * P.h ^ 8 :=
        mul_le_mul hbd_le hh98 (Real.rpow_nonneg P.hh.le _) P.hCbd_nn
      calc P.C_pair * (1 / Charge.alpha P.Ω P.o k₀) ^ P.P_pair * P.δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) *
              P.δ ^ (P.K + 1) * gradedNorm P.K P.m_pair (stepLoss (n := n) P.w P.K) F_loc
          = P.C_pair * ((1 / Charge.alpha P.Ω P.o k₀) ^ P.P_pair * (P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 10) * P.δ ^ (P.K + 1)) *
              gradedNorm P.K P.m_pair (stepLoss (n := n) P.w P.K) F_loc) := by
            have hneg : -((n + 1 : ℕ) : ℝ) / 2 - 10 = -(((n + 1 : ℕ) : ℝ) / 2) - 10 := by ring
            rw [hneg]; ring
        _ ≤ P.C_pair * (P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (10 : ℝ) * (P.C_step * P.h ^ (-(1 / 2 : ℝ)) * P.G0)) := hmul
        _ = P.C_bd_core * P.h ^ (9 : ℝ) := by rw [P.hCbd_core_eq, ← hpow9]; ring
        _ ≤ P.C_bd * P.h ^ 8 := hstep2
    have hv_cd : ContDiff ℝ ∞ (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
        (freeWave P.h y_k p_in next.tRef (F_in j) s x + freeWave P.h y_k p_out next.tRef (F_out j) s x)) :=
      ContDiff.sum fun j _ => contDiff_const.mul ((freeWave_contDiff_space P.h _ _ _ _ _).add (freeWave_contDiff_space P.h _ _ _ _ _))
    have hvt_cd : ContDiff ℝ ∞ (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
        (Complex.I * (P.h : ℂ) * lap (freeWave P.h y_k p_in next.tRef (F_in j) s) x +
          Complex.I * (P.h : ℂ) * lap (freeWave P.h y_k p_out next.tRef (F_out j) s) x)) :=
      ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_const.mul (smooth_lap (freeWave_contDiff_space P.h _ _ _ _ _))).add
        (contDiff_const.mul (smooth_lap (freeWave_contDiff_space P.h _ _ _ _ _))))
    have htr_smul : ∀ (f : Func (n + 1)), ContDiff ℝ ∞ f →
        ‖iteratedFDeriv ℝ r (fun q : V n => wallTraceVal P.Ω P.w (fun x => next.θ * f x) (z_y q)) 0‖ =
        ‖iteratedFDeriv ℝ r (fun q : V n => wallTraceVal P.Ω P.w f (z_y q)) 0‖ := fun f hf => by
      have hfn : (fun q : V n => wallTraceVal P.Ω P.w (fun x => next.θ * f x) (z_y q)) =
          next.θ • fun q => wallTraceVal P.Ω P.w f (z_y q) := by
        ext q; exact wallTraceVal_const_mul P.Ω P.w next.θ hf (z_y q)
      rw [hfn, iteratedFDeriv_const_smul_apply (wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r hf),
        norm_smul, P.hfl_theta k₀, one_mul]
    rw [hv_pair_eq, hvt_pair_eq, htr_smul _ hv_cd, htr_smul _ hvt_cd]
    exact ⟨(hpair_bd r hr).1.trans hcore_final, (hpair_bd r hr).2.trans hcore_final⟩
  · -- Subcase A2: ‖y - o.y k₀‖ ≥ r₀ / 2 → both flights k₀ - 1 and k₀ are distance ≥ c_0 L⁻² from y!
    push Not at hnear
    have hdist_two : ∀ k ∈ ({k₀ - 1, k₀} : Finset ℕ),
        P.c_0 * (P.L : ℝ)⁻¹ ^ 2 ≤ ‖y - P.o.atFlight k (2 * P.ρ * s)‖ ∧ |s - (P.fl k).tRef| ≤ diam P.Ω + 2 := fun k hk => by
      have hk_le : k ≤ P.N := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
      have hact_k : chiFlight P.o P.N P.b_star P.ρ k s ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · rw [hprev1]; exact one_ne_zero
        · rw [hcurr1]; exact one_ne_zero
      have hdt_k := chiFlight_active_dt_bound (h := P.h) P.hΩ P.hreg P.ch_at P.w P.K P.hb_pos P.hb_le1 P.hρ.1 P.hρ.2 P.hN1_gt hk_le hs.1 hs.2 (Or.inl hact_k)
      have hclose : ‖P.o.atFlight k (2 * P.ρ * s) - P.o.y k₀‖ ≤ P.b_star := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · have hend := P.hreg.endpt (k₀ - 1 : ℕ)
          have hk1 : ((k₀ - 1 : ℕ) : ℤ) + 1 = (k₀ : ℤ) := by omega
          rw [hk1] at hend
          rw [← hend, Orbit.atFlight, Orbit.atFlight,
            show P.o.y (k₀ - 1 : ℕ) + (2 * P.ρ * s - P.o.t (k₀ - 1 : ℕ)) • P.o.u (k₀ - 1 : ℕ) -
              (P.o.y (k₀ - 1 : ℕ) + (P.o.t k₀ - P.o.t (k₀ - 1 : ℕ)) • P.o.u (k₀ - 1 : ℕ)) =
              (2 * P.ρ * s - P.o.t k₀) • P.o.u (k₀ - 1 : ℕ) by module,
            norm_smul, P.hreg.speed (k₀ - 1 : ℕ), mul_one, Real.norm_eq_abs]
          exact hwin
        · rw [Orbit.atFlight, add_sub_cancel_left, norm_smul, P.hreg.speed k, mul_one, Real.norm_eq_abs]
          exact hwin
      have htri : ‖y - P.o.y k₀‖ ≤ ‖y - P.o.atFlight k (2 * P.ρ * s)‖ + ‖P.o.atFlight k (2 * P.ρ * s) - P.o.y k₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y - P.o.atFlight k (2 * P.ρ * s)) (P.o.atFlight k (2 * P.ρ * s) - P.o.y k₀)
      have hb_r0 : P.b_star ≤ P.r₀ / 4 := by dsimp only [PacketRun.b_star]; nlinarith only [P.hc0_r0, P.hLinv_le1, P.hc0_pos]
      have hc0_r0' : P.c_0 * (P.L : ℝ)⁻¹ ^ 2 ≤ P.r₀ / 4 := by
        have h1 : (P.L : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ P.hLinv_pos.le P.hLinv_le1
        nlinarith only [P.hc0_r0, P.hc0_pos, h1]
      exact ⟨by linarith only [hnear, hclose, htri, hb_r0, hc0_r0'], hdt_k⟩
    have hv_two : vGlued P.fl P.o P.N P.b_star P.ρ P.h s = fun x =>
        (P.fl (k₀ - 1)).θ * (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          freeWave P.h (P.fl (k₀ - 1)).y (P.fl (k₀ - 1)).p (P.fl (k₀ - 1)).tRef ((P.fl (k₀ - 1)).F j) s x) +
        (P.fl k₀).θ * (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          freeWave P.h (P.fl k₀).y (P.fl k₀).p (P.fl k₀).tRef ((P.fl k₀).F j) s x) := by
      ext x; unfold vGlued
      rw [hpair_sum _ (fun k hk h1 h2 => by rw [hoth0 k hk h1 h2]; simp),
        hprev1, hcurr1, Complex.ofReal_one, one_mul, one_mul]
      rfl
    have hvt_two : vtGlued P.fl P.o P.N P.b_star P.ρ P.h s = fun x =>
        (P.fl (k₀ - 1)).θ * (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl (k₀ - 1)).y (P.fl (k₀ - 1)).p (P.fl (k₀ - 1)).tRef ((P.fl (k₀ - 1)).F j) s) x)) +
        (P.fl k₀).θ * (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k₀).y (P.fl k₀).p (P.fl k₀).tRef ((P.fl k₀).F j) s) x)) := by
      ext x; unfold vtGlued
      rw [hpair_sum _ (fun k hk h1 h2 => by rw [hder0 k hk, hoth0 k hk h1 h2]; simp),
        hder0 (k₀ - 1) (by omega), hder0 k₀ hk0_N, hprev1, hcurr1]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      rfl
    have hadd_norm : ∀ (c₁ c₂ : ℂ) (f₁ f₂ : Func (n + 1)), ‖c₁‖ = 1 → ‖c₂‖ = 1 →
        ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
        ‖iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w (fun x => c₁ * f₁ x + c₂ * f₂ x) (z_y q)) 0‖ ≤
          ‖iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w f₁ (z_y q)) 0‖ +
          ‖iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w f₂ (z_y q)) 0‖ := fun c₁ c₂ f₁ f₂ hc1 hc2 hf1 hf2 => by
      have hfn : (fun q => wallTraceVal P.Ω P.w (fun x => c₁ * f₁ x + c₂ * f₂ x) (z_y q)) =
          (fun q => c₁ • wallTraceVal P.Ω P.w f₁ (z_y q)) + (fun q => c₂ • wallTraceVal P.Ω P.w f₂ (z_y q)) := by
        ext q; rw [wallTraceVal_add P.Ω P.w (contDiff_const.mul hf1) (contDiff_const.mul hf2),
          wallTraceVal_const_mul P.Ω P.w c₁ hf1, wallTraceVal_const_mul P.Ω P.w c₂ hf2]; rfl
      have hcd1 := wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r hf1
      have hcd2 := wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r hf2
      rw [hfn, iteratedFDeriv_add_apply (hcd1.const_smul c₁) (hcd2.const_smul c₂)]
      change ‖iteratedFDeriv ℝ r (c₁ • fun q : V n => wallTraceVal P.Ω P.w f₁ (z_y q)) 0 +
        iteratedFDeriv ℝ r (c₂ • fun q : V n => wallTraceVal P.Ω P.w f₂ (z_y q)) 0‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply hcd1, iteratedFDeriv_const_smul_apply hcd2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hc1, hc2, one_mul, one_mul]
    have hh19 : P.h ^ (19 / 2 : ℝ) ≤ P.h ^ 8 := by
      rw [← Real.rpow_natCast P.h 8]; exact Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 (by norm_num)
    have hd1 := hdist_two (k₀ - 1) (by simp)
    have hd2 := hdist_two k₀ (by simp)
    have hs1 := packet_sep_flight_bound P hy (by omega) hd1.1 hd1.2 hr
    have hs2 := packet_sep_flight_bound P hy hk0_N hd2.1 hd2.2 hr
    have hTfl_pow_nn : 0 ≤ P.T_fl ^ (P.m_dec + n + 4) := pow_nonneg (by linarith [P.hTfl_ge1]) _
    have hK1_nn : (0 : ℝ) ≤ (P.K + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.K]
    have hst_nn : 0 ≤ 6 * P.C_st / (4 * P.c_0) := div_nonneg (by linarith [P.hCst1]) (by linarith [P.hc0_pos])
    have hCsep_le : 2 * ((P.K + 1 : ℝ) * P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0) ≤ P.C_bd := by
      have ha : P.C_sep ≤ (P.C_sep + P.C_sepL) * (1 + 6 * P.C_st / (4 * P.c_0)) := by
        nlinarith only [hst_nn, P.hCsep, P.hCsepL]
      have h1 : (P.K + 1 : ℝ) * P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0 ≤ P.C_bd_sep := by
        rw [P.hCbd_sep_eq]
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (mul_nonneg hTfl_pow_nn P.hG0_nn)) hK1_nn
        exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
      rw [P.hCbd_eq]; linarith only [h1, P.hCbd_core_nn, P.hCbd_sep_nn]
    have hCsepL_le : 2 * ((P.K + 1 : ℝ) * P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0) ≤ P.C_bd := by
      have ha : P.C_sepL ≤ (P.C_sep + P.C_sepL) * (1 + 6 * P.C_st / (4 * P.c_0)) := by
        nlinarith only [hst_nn, P.hCsep, P.hCsepL]
      have h1 : (P.K + 1 : ℝ) * P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0 ≤ P.C_bd_sep := by
        rw [P.hCbd_sep_eq]
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (mul_nonneg hTfl_pow_nn P.hG0_nn)) hK1_nn
        exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
      rw [P.hCbd_eq]; linarith only [h1, P.hCbd_core_nn, P.hCbd_sep_nn]
    constructor
    · rw [hv_two]
      refine (hadd_norm _ _ _ _ (P.hfl_theta _) (P.hfl_theta _)
        (ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space P.h _ _ _ _ _))
        (ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space P.h _ _ _ _ _))).trans ?_
      have hsum := add_le_add hs1.1 hs2.1
      have hfac : (P.K + 1 : ℝ) * P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) +
          (P.K + 1 : ℝ) * P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) =
          (2 * ((P.K + 1 : ℝ) * P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0)) * P.h ^ (19 / 2 : ℝ) := by ring
      have hstep := mul_le_mul hCsep_le hh19 (Real.rpow_nonneg P.hh.le _) P.hCbd_nn
      linarith only [hsum, hfac, hstep]
    · rw [hvt_two]
      refine (hadd_norm _ _ _ _ (P.hfl_theta _) (P.hfl_theta _)
        (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space P.h _ _ _ _ _))))
        (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space P.h _ _ _ _ _))))).trans ?_
      have hsum := add_le_add hs1.2 hs2.2
      have hfac : (P.K + 1 : ℝ) * P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) +
          (P.K + 1 : ℝ) * P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0 * P.h ^ (19 / 2 : ℝ) =
          (2 * ((P.K + 1 : ℝ) * P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0)) * P.h ^ (19 / 2 : ℝ) := by ring
      have hstep := mul_le_mul hCsepL_le hh19 (Real.rpow_nonneg P.hh.le _) P.hCbd_nn
      linarith only [hsum, hfac, hstep]

/-- Helper 3: Boundary `C^2_u` bound off all core windows. -/
private theorem packet_bd_offcore_bound (P : PacketRun n)
    {s : ℝ} (hs : s ∈ Icc 0 P.Tz) {y : V (n + 1)} (hy : y ∈ frontier P.Ω)
    (hcore : ∀ k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ P.N → P.b_star < |2 * P.ρ * s - P.o.t k₀|)
    {r : ℕ} (hr : r ≤ 2) :
    let ch_y := P.ch_at y hy
    let z_y : V n → V (n + 1) := fun q => y + ch_y.Q.symm (insertV (Fin.last n) q (ch_y.φ q))
    ‖iteratedFDeriv ℝ r (fun q : V n => wallTraceVal P.Ω P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s) (z_y q)) 0‖ ≤
      P.C_bd * P.h ^ 8 ∧
    ‖iteratedFDeriv ℝ r (fun q : V n => wallTraceVal P.Ω P.w (vtGlued P.fl P.o P.N P.b_star P.ρ P.h s) (z_y q)) 0‖ ≤
      P.C_bd * P.h ^ 8 := by
  intro ch_y z_y
  have hsum_range_it : ∀ (g : ℕ → Func (n + 1)), (∀ k ∈ Finset.range (P.N + 1), ContDiff ℝ ∞ (g k)) →
      iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w (fun x => ∑ k ∈ Finset.range (P.N + 1), g k x) (z_y q)) 0 =
      ∑ k ∈ Finset.range (P.N + 1), iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w (g k) (z_y q)) 0 := fun g hg => by
    have hfn : (fun q => wallTraceVal P.Ω P.w (fun x => ∑ k ∈ Finset.range (P.N + 1), g k x) (z_y q)) =
        ∑ k ∈ Finset.range (P.N + 1), fun q => wallTraceVal P.Ω P.w (g k) (z_y q) := by
      ext q; rw [wallTraceVal_finset_sum _ P.Ω P.w _ hg, Finset.sum_apply]
    rw [hfn]
    exact iteratedFDeriv_finset_sum_zero (Finset.range (P.N + 1)) r _
      fun k hk => wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r (hg k hk)
  have hNL_h : ((P.N + 1 : ℕ) : ℝ) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) ≤ 2 * P.h ^ 8 := by
    have hN1_le : ((P.N + 1 : ℕ) : ℝ) ≤ 2 * (P.L : ℝ) := by
      have : (P.N : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast P.hN_le
      push_cast; linarith [P.hL_ge1]
    have hL2_le : (P.L : ℝ) ^ 2 ≤ P.h ^ (-(1 / 2 : ℝ)) :=
      (pow_le_pow_right₀ P.hL_ge1 (by norm_num : 2 ≤ 4)).trans P.hL_pow4
    have hpow9 : P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (19 / 2 : ℝ) = P.h ^ (9 : ℝ) := by
      rw [← Real.rpow_add P.hh]; norm_num
    have hh98 : P.h ^ (9 : ℝ) ≤ P.h ^ 8 := by
      rw [← Real.rpow_natCast P.h 8]; exact Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 (by norm_num)
    calc ((P.N + 1 : ℕ) : ℝ) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ)
        ≤ (2 * (P.L : ℝ)) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN1_le P.hL_pos.le) (Real.rpow_nonneg P.hh.le _)
      _ = 2 * ((P.L : ℝ) ^ 2 * P.h ^ (19 / 2 : ℝ)) := by ring
      _ ≤ 2 * (P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (19 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2_le (Real.rpow_nonneg P.hh.le _)) (by norm_num)
      _ = 2 * P.h ^ (9 : ℝ) := by rw [hpow9]
      _ ≤ 2 * P.h ^ 8 := mul_le_mul_of_nonneg_left hh98 (by norm_num)
  have hTfl_pow_nn : 0 ≤ P.T_fl ^ (P.m_dec + n + 4) := pow_nonneg (by linarith [P.hTfl_ge1]) _
  have hK1_nn : (0 : ℝ) ≤ (P.K + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.K]
  have hst_nn : 0 ≤ 6 * P.C_st / (4 * P.c_0) := div_nonneg (by linarith [P.hCst1]) (by linarith [P.hc0_pos])
  have hCsep_le_sep : (P.K + 1 : ℝ) * P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0 ≤ P.C_bd_sep := by
    have ha : P.C_sep ≤ (P.C_sep + P.C_sepL) * (1 + 6 * P.C_st / (4 * P.c_0)) := by nlinarith only [hst_nn, P.hCsep, P.hCsepL]
    rw [P.hCbd_sep_eq]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (mul_nonneg hTfl_pow_nn P.hG0_nn)) hK1_nn
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
  have hCsepL_le_sep : (P.K + 1 : ℝ) * P.C_sepL * P.T_fl ^ (P.m_dec + n + 4) * P.G0 ≤ P.C_bd_sep := by
    have ha : P.C_sepL ≤ (P.C_sep + P.C_sepL) * (1 + 6 * P.C_st / (4 * P.c_0)) := by nlinarith only [hst_nn, P.hCsep, P.hCsepL]
    rw [P.hCbd_sep_eq]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (mul_nonneg hTfl_pow_nn P.hG0_nn)) hK1_nn
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
  have hCst_sep_le : (6 * P.C_st / (4 * P.c_0)) * ((P.K + 1 : ℝ) * P.C_sep * P.T_fl ^ (P.m_dec + n + 4) * P.G0) ≤ P.C_bd_sep := by
    have ha : (6 * P.C_st / (4 * P.c_0)) * P.C_sep ≤ (P.C_sep + P.C_sepL) * (1 + 6 * P.C_st / (4 * P.c_0)) := by
      nlinarith only [hst_nn, P.hCsep, P.hCsepL]
    rw [P.hCbd_sep_eq]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (mul_nonneg hTfl_pow_nn P.hG0_nn)) hK1_nn
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
  constructor
  · unfold vGlued
    rw [hsum_range_it _ (fun k _ => contDiff_const.mul <| ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space P.h _ _ _ _ _))]
    refine (norm_sum_le _ _).trans ?_
    have htk : ∀ k ∈ Finset.range (P.N + 1),
        ‖iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w (fun x => ((chiFlight P.o P.N P.b_star P.ρ k s : ℝ) : ℂ) * (P.fl k).θ *
          ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) (z_y q)) 0‖ ≤
        P.C_bd_sep * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) := fun k hk => by
      have hkN : k ≤ P.N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hchi0 : chiFlight P.o P.N P.b_star P.ρ k s = 0
      · have h0 : (fun q => wallTraceVal P.Ω P.w (fun x => ((chiFlight P.o P.N P.b_star P.ρ k s : ℝ) : ℂ) * (P.fl k).θ *
            ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) (z_y q)) =
            fun _ => 0 := by
          ext q; rw [hchi0]; simp only [Complex.ofReal_zero, zero_mul]
          cases P.w with
          | dirichlet => rfl
          | neumann => change fderiv ℝ (fun _ => (0 : ℂ)) _ _ = 0; simp
        rw [h0, iteratedFDeriv_const_zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg P.hCbd_sep_nn P.hL_pos.le) (Real.rpow_nonneg P.hh.le _)
      · have hdist := chiFlight_off_core_frontier_dist P.hΩ P.hr_c P.hCcol P.hcol2
          (add_nonneg (by norm_num) (Metric.diam_nonneg (s := P.Ω))) P.hreg P.hL1 P.hc0_pos P.hc0_20 P.hc0_rc P.hc0_col
          P.hρ.1 P.hρ.2 P.hTz_ge P.hb_le_u P.hTz_ltL P.hN1_gt P.hsd_z P.hnoThin P.halpha hs.1 hs.2 hcore hkN hchi0 y hy
        have hdt := chiFlight_active_dt_bound (h := P.h) P.hΩ P.hreg P.ch_at P.w P.K P.hb_pos P.hb_le1 P.hρ.1 P.hρ.2 P.hN1_gt hkN hs.1 hs.2 (Or.inl hchi0)
        have hfn : (fun q => wallTraceVal P.Ω P.w (fun x => ((chiFlight P.o P.N P.b_star P.ρ k s : ℝ) : ℂ) * (P.fl k).θ *
              ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) (z_y q)) =
            (((chiFlight P.o P.N P.b_star P.ρ k s : ℝ) : ℂ) * (P.fl k).θ) • fun q => wallTraceVal P.Ω P.w
              (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) (z_y q) := by
          ext q; exact wallTraceVal_const_mul P.Ω P.w _ (ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space P.h _ _ _ _ _)) (z_y q)
        rw [hfn, iteratedFDeriv_const_smul_apply (wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r
            (ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space P.h _ _ _ _ _))),
          norm_smul, norm_mul, P.hfl_theta k, mul_one, Complex.norm_real, Real.norm_of_nonneg (chiFlight_nonneg _ _ _ _ _ _)]
        have hbase := (packet_sep_flight_bound P hy hkN hdist hdt hr).1
        refine (mul_le_mul (chiFlight_le_one P.o P.N P.b_star P.ρ k s) hbase (norm_nonneg _) zero_le_one).trans ?_
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (hCsep_le_sep.trans (le_mul_of_one_le_right P.hCbd_sep_nn P.hL_ge1)) (Real.rpow_nonneg P.hh.le _)
    refine (Finset.sum_le_sum htk).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep : ((P.N + 1 : ℕ) : ℝ) * (P.C_bd_sep * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ)) =
        P.C_bd_sep * (((P.N + 1 : ℕ) : ℝ) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ)) := by ring
    rw [hstep]
    have h1 := mul_le_mul_of_nonneg_left hNL_h P.hCbd_sep_nn
    have h2 : P.C_bd_sep * (2 * P.h ^ 8) ≤ P.C_bd * P.h ^ 8 := by
      have : 2 * P.C_bd_sep ≤ P.C_bd := by rw [P.hCbd_eq]; linarith only [P.hCbd_core_nn, P.hCbd_sep_nn]
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right this (pow_nonneg P.hh.le 8))
    exact h1.trans h2
  · unfold vtGlued
    rw [hsum_range_it _ (fun k _ =>
      (contDiff_const.mul <| ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space P.h _ _ _ _ _)).add
      (contDiff_const.mul <| ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space P.h _ _ _ _ _)))))]
    refine (norm_sum_le _ _).trans ?_
    have htk : ∀ k ∈ Finset.range (P.N + 1),
        ‖iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w (fun x =>
          ((deriv (chiFlight P.o P.N P.b_star P.ρ k) s : ℝ) : ℂ) * (P.fl k).θ *
            ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x +
          ((chiFlight P.o P.N P.b_star P.ρ k s : ℝ) : ℂ) * (P.fl k).θ *
            ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
              (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) x)) (z_y q)) 0‖ ≤
        2 * P.C_bd_sep * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) := fun k hk => by
      have hkN : k ≤ P.N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcd1 : ContDiff ℝ ∞ (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) :=
        ContDiff.sum fun j _ => contDiff_const.mul (freeWave_contDiff_space P.h _ _ _ _ _)
      have hcd2 : ContDiff ℝ ∞ (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) x)) :=
        ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.mul (smooth_lap (freeWave_contDiff_space P.h _ _ _ _ _)))
      let a_k : ℂ := ((deriv (chiFlight P.o P.N P.b_star P.ρ k) s : ℝ) : ℂ) * (P.fl k).θ
      let b_k : ℂ := ((chiFlight P.o P.N P.b_star P.ρ k s : ℝ) : ℂ) * (P.fl k).θ
      have hsplit : (fun q => wallTraceVal P.Ω P.w (fun x =>
            a_k * (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) +
            b_k * (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
                (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) x))) (z_y q)) =
          (fun q => a_k • wallTraceVal P.Ω P.w (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) (z_y q)) +
          (fun q => b_k • wallTraceVal P.Ω P.w (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) x)) (z_y q)) := by
        ext q; rw [wallTraceVal_add P.Ω P.w (contDiff_const.mul hcd1) (contDiff_const.mul hcd2),
          wallTraceVal_const_mul P.Ω P.w a_k hcd1, wallTraceVal_const_mul P.Ω P.w b_k hcd2]; rfl
      have hcdA := wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r hcd1
      have hcdB := wallTraceVal_chart_contDiffAt P.hΩ P.w hy ch_y r hcd2
      change ‖iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w (fun x =>
          a_k * (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) +
          b_k * (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) x))) (z_y q)) 0‖ ≤ _
      rw [hsplit, iteratedFDeriv_add_apply (hcdA.const_smul a_k) (hcdB.const_smul b_k)]
      change ‖iteratedFDeriv ℝ r (a_k • fun q : V n => wallTraceVal P.Ω P.w _ (z_y q)) 0 +
        iteratedFDeriv ℝ r (b_k • fun q : V n => wallTraceVal P.Ω P.w _ (z_y q)) 0‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply hcdA, iteratedFDeriv_const_smul_apply hcdB]
      refine (norm_add_le _ _).trans ?_
      have hA : ‖a_k •
          iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) (z_y q)) 0‖ ≤
          P.C_bd_sep * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) := by
        dsimp only [a_k]
        by_cases hd0 : deriv (chiFlight P.o P.N P.b_star P.ρ k) s = 0
        · rw [hd0]; simp only [Complex.ofReal_zero, zero_mul, zero_smul, norm_zero]
          exact mul_nonneg (mul_nonneg P.hCbd_sep_nn P.hL_pos.le) (Real.rpow_nonneg P.hh.le _)
        · have hdist := chiFlight_deriv_exterior_dist P.hΩ P.hcol2 P.hreg P.hL1 P.hc0_pos P.hc0_rc P.hc0_col P.halpha hkN hd0 y (frontier_subset_closure hy)
          have hdt := chiFlight_active_dt_bound (h := P.h) P.hΩ P.hreg P.ch_at P.w P.K P.hb_pos P.hb_le1 P.hρ.1 P.hρ.2 P.hN1_gt hkN hs.1 hs.2 (Or.inr hd0)
          rw [norm_smul, norm_mul, P.hfl_theta k, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hd_bd : |deriv (chiFlight P.o P.N P.b_star P.ρ k) s| ≤ (6 * P.C_st / (4 * P.c_0)) * (P.L : ℝ) := by
            refine (chiFlight_deriv_bounds P.o P.N P.hb_pos P.hρ_pos.le P.hρ.2 P.hCst k s).trans_eq ?_
            dsimp only [PacketRun.b_star]; field_simp [P.hc0_pos.ne', P.hL_pos.ne']
          have hbase := (packet_sep_flight_bound P hy hkN hdist hdt hr).1
          refine (mul_le_mul hd_bd hbase (norm_nonneg _) (mul_nonneg hst_nn P.hL_pos.le)).trans ?_
          have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCst_sep_le P.hL_pos.le) (Real.rpow_nonneg P.hh.le (19 / 2 : ℝ))
          exact (le_of_eq (by ring)).trans hstep
      have hB : ‖b_k •
          iteratedFDeriv ℝ r (fun q => wallTraceVal P.Ω P.w (fun x => ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            (Complex.I * (P.h : ℂ) * lap (freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s) x)) (z_y q)) 0‖ ≤
          P.C_bd_sep * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) := by
        dsimp only [b_k]
        by_cases hc0 : chiFlight P.o P.N P.b_star P.ρ k s = 0
        · rw [hc0]; simp only [Complex.ofReal_zero, zero_mul, zero_smul, norm_zero]
          exact mul_nonneg (mul_nonneg P.hCbd_sep_nn P.hL_pos.le) (Real.rpow_nonneg P.hh.le _)
        · have hdist := chiFlight_off_core_frontier_dist P.hΩ P.hr_c P.hCcol P.hcol2
            (add_nonneg (by norm_num) (Metric.diam_nonneg (s := P.Ω))) P.hreg P.hL1 P.hc0_pos P.hc0_20 P.hc0_rc P.hc0_col
            P.hρ.1 P.hρ.2 P.hTz_ge P.hb_le_u P.hTz_ltL P.hN1_gt P.hsd_z P.hnoThin P.halpha hs.1 hs.2 hcore hkN hc0 y hy
          have hdt := chiFlight_active_dt_bound (h := P.h) P.hΩ P.hreg P.ch_at P.w P.K P.hb_pos P.hb_le1 P.hρ.1 P.hρ.2 P.hN1_gt hkN hs.1 hs.2 (Or.inl hc0)
          rw [norm_smul, norm_mul, P.hfl_theta k, mul_one, Complex.norm_real, Real.norm_of_nonneg (chiFlight_nonneg _ _ _ _ _ _)]
          have hbase := (packet_sep_flight_bound P hy hkN hdist hdt hr).2
          refine (mul_le_mul (chiFlight_le_one _ _ _ _ _ _) hbase (norm_nonneg _) zero_le_one).trans ?_
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (hCsepL_le_sep.trans (le_mul_of_one_le_right P.hCbd_sep_nn P.hL_ge1)) (Real.rpow_nonneg P.hh.le _)
      linarith only [hA, hB]
    refine (Finset.sum_le_sum htk).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep : ((P.N + 1 : ℕ) : ℝ) * (2 * P.C_bd_sep * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ)) =
        (2 * P.C_bd_sep) * (((P.N + 1 : ℕ) : ℝ) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ)) := by ring
    rw [hstep]
    have h1 := mul_le_mul_of_nonneg_left hNL_h (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.hCbd_sep_nn)
    have h2 : (2 * P.C_bd_sep) * (2 * P.h ^ 8) ≤ P.C_bd * P.h ^ 8 := by
      have : 4 * P.C_bd_sep ≤ P.C_bd := by rw [P.hCbd_eq]; linarith only [P.hCbd_core_nn]
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right this (pow_nonneg P.hh.le 8))
    exact h1.trans h2


/-- Helper 4: Duhamel energy comparison between `corr h hS p_Lp T` and `⟪p_Lp, vGlued T⟫`. -/
private theorem packet_duhamel_corr_bound (P : PacketRun n) :
    let p_Lp : Space P.Ω := packetLp P.hΩ P.h P.z.1 (P.ρ • P.z.2.val)
    let vT_Lp : Space P.Ω :=
      (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1
        (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h P.T).continuous).toLp _
    ‖corr P.h P.hS p_Lp P.T - inner ℂ p_Lp vT_Lp‖ ≤ 2 * P.C_duh * P.h ^ 4 := by
  intro p_Lp vT_Lp
  let u : ℝ → Func (n + 1) := fun s x =>
    vGlued P.fl P.o P.N P.b_star P.ρ P.h s x - liftWall P.Ω P.r_c P.hr_c P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s) x
  let ut : ℝ → Func (n + 1) := fun s x =>
    vtGlued P.fl P.o P.N P.b_star P.ρ P.h s x - liftWall P.Ω P.r_c P.hr_c P.w (vtGlued P.fl P.o P.N P.b_star P.ρ P.h s) x
  have hu_smooth : ∀ s : ℝ, ContDiff ℝ ∞ (u s) := fun s =>
    (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s).sub
      (liftWall_contDiff P.hΩ P.hr_c P.hcol1 P.w (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s))
  have hut_smooth : ∀ s : ℝ, ContDiff ℝ ∞ (ut s) := fun s =>
    (vtGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s).sub
      (liftWall_contDiff P.hΩ P.hr_c P.hcol1 P.w (vtGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s))
  have hu_bc : ∀ s : ℝ, WallBC P.Ω P.w (u s) := fun s =>
    sub_liftWall_wallBC P.hΩ P.hr_c P.hcol1 P.w (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s)
  have hu_deriv : ∀ s : ℝ, ∀ x : V (n + 1), HasDerivAt (fun r => u r x) (ut s x) s := fun s x =>
    (hasDerivAt_vGlued P.fl P.o P.N P.b_star P.ρ P.hh s x).sub
      (liftWall_hasDerivAt_time P.Ω P.hr_c P.w _ _ s
        (fun y _ => hasDerivAt_wallTraceVal_vGlued P.Ω P.w P.fl P.o P.N P.b_star P.ρ P.hh s y)
        (fun z hz => (P.hcol1 z hz.le).2) x)
  obtain ⟨⟨M_ut, hMut_nn, hMut⟩, hres_time⟩ := exists_glued_unif_bounds_and_time_cont P.hΩ P.hr_c P.hcol1
    P.w P.fl P.o P.N P.hb_pos P.hh P.hh1 P.hρ_pos.le P.hρ.2 (fun k _ => P.hfl_p k) P.T
  have hpair_deriv : ∀ j : ℕ, ∀ s ∈ Icc 0 P.T,
      HasDerivAt (fun r => pair P.Ω (u r) (P.S.φ j).f) (pair P.Ω (ut s) (P.S.φ j).f) s :=
    pair_hasDerivAt_of_uniform_bound P.hΩ P.hS P.hT0 hMut_nn u ut
      (fun r _ => (hu_smooth r).continuous) (fun r _ => (hut_smooth r).continuous)
      (fun r hr x _ => (hMut r hr x).1) (fun r _ x _ => hu_deriv r x)
  have hres_cont : ∀ j : ℕ, ContinuousOn
      (fun s => pair P.Ω (fun x => Complex.I * (P.h : ℂ) * ut s x + ((P.h : ℂ) ^ 2) * lap (u s) x) (P.S.φ j).f)
      (Icc 0 P.T) :=
    pair_continuousOn_of_uniform_bound P.hΩ P.hS hMut_nn
      (fun s x => Complex.I * (P.h : ℂ) * ut s x + ((P.h : ℂ) ^ 2) * lap (u s) x)
      (fun s _ => ((contDiff_const.mul (hut_smooth s)).add (contDiff_const.mul (smooth_lap (hu_smooth s)))).continuous)
      (fun s hs x _ => (hMut s hs x).2)
      (fun x _ => hres_time x)
  -- Boundary C^2_u bound on ALL of [0, Tz] → uniform liftWall & lap liftWall bounds!
  have hlift_v : ∀ s ∈ Icc 0 P.Tz, ∀ x : V (n + 1),
      ‖liftWall P.Ω P.r_c P.hr_c P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s) x‖ ≤ P.C_lift * (P.C_bd * P.h ^ 8) ∧
      ‖lap (liftWall P.Ω P.r_c P.hr_c P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s)) x‖ ≤ P.C_lift * (P.C_bd * P.h ^ 8) := fun s hs =>
    P.hlift_bd P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s) (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s)
      (P.C_bd * P.h ^ 8) (mul_nonneg P.hCbd_nn (pow_nonneg P.hh.le 8)) fun y hy => by
        refine ⟨P.ch_at y hy, fun r hr => ?_⟩
        by_cases hcore : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ P.N ∧ |2 * P.ρ * s - P.o.t k₀| ≤ P.b_star
        · rcases hcore with ⟨k₀, hk0_1, hk0_N, hwin⟩
          exact (packet_bd_core_bound P hs hy hk0_1 hk0_N hwin hr).1
        · push Not at hcore
          exact (packet_bd_offcore_bound P hs hy hcore hr).1
  have hlift_vt : ∀ s ∈ Icc 0 P.Tz, ∀ x : V (n + 1),
      ‖liftWall P.Ω P.r_c P.hr_c P.w (vtGlued P.fl P.o P.N P.b_star P.ρ P.h s) x‖ ≤ P.C_lift * (P.C_bd * P.h ^ 8) := fun s hs x =>
    (P.hlift_bd P.w (vtGlued P.fl P.o P.N P.b_star P.ρ P.h s) (vtGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s)
      (P.C_bd * P.h ^ 8) (mul_nonneg P.hCbd_nn (pow_nonneg P.hh.le 8)) (fun y hy => by
        refine ⟨P.ch_at y hy, fun r hr => ?_⟩
        by_cases hcore : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ P.N ∧ |2 * P.ρ * s - P.o.t k₀| ≤ P.b_star
        · rcases hcore with ⟨k₀, hk0_1, hk0_N, hwin⟩
          exact (packet_bd_core_bound P hs hy hk0_1 hk0_N hwin hr).2
        · push Not at hcore
          exact (packet_bd_offcore_bound P hs hy hcore hr).2) x).1
  -- Interior commutator bound on [0, Tz] × Ω
  have hcomm_bd : ∀ s ∈ Icc 0 P.Tz, ∀ x ∈ P.Ω,
      ‖∑ k ∈ Finset.range (P.N + 1),
        ((deriv (chiFlight P.o P.N P.b_star P.ρ k) s : ℝ) : ℂ) * (P.fl k).θ *
          ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x‖ ≤
        P.C_int * P.h ^ 8 := fun s hs x hx => by
    have hD_pos : 0 < P.c_0 * (P.L : ℝ)⁻¹ ^ 2 := mul_pos P.hc0_pos (sq_pos_of_pos P.hLinv_pos)
    have hδ := P.hδ_pos
    have hδ1 := P.hδ_le1
    have hδ_le8 : P.δ ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤ P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 8) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have hD_pow : (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec ≤ (P.h ^ (1 / 4 : ℝ)) ^ P.m_dec :=
      pow_le_pow_left₀ (div_nonneg hδ.le hD_pos.le) P.hD_ratio P.m_dec
    have hδ_pow_sep_r : P.δ ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 8) * (P.h ^ (1 / 4 : ℝ)) ^ P.m_dec ≤ P.h ^ (10 : ℝ) := by
      simpa [Real.rpow_natCast, PacketRun.δ] using P.hδ_pow_sep
    have h10_half : P.h ^ (10 : ℝ) * P.h ^ (-(1 / 2 : ℝ)) = P.h ^ (19 / 2 : ℝ) := by
      rw [← Real.rpow_add P.hh]; norm_num
    have hδj : ∀ j : Fin (P.K + 1), ‖(P.δ : ℂ) ^ j.1‖ ≤ 1 := fun j => by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]; exact pow_le_one₀ hδ.le hδ1
    have hst_nn : 0 ≤ 6 * P.C_st / (4 * P.c_0) := div_nonneg (by linarith [P.hCst1]) (by linarith [P.hc0_pos])
    have hTfl_nn : 0 ≤ P.T_fl ^ (P.m_dec + (n + 1)) := pow_nonneg (by linarith [P.hTfl_ge1]) _
    have hpre_nn : 0 ≤ (1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) :=
      mul_nonneg (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]) _) (Real.rpow_nonneg Real.pi_pos.le _)
    refine (norm_sum_le _ _).trans ?_
    have htk : ∀ k ∈ Finset.range (P.N + 1),
        ‖((deriv (chiFlight P.o P.N P.b_star P.ρ k) s : ℝ) : ℂ) * (P.fl k).θ *
          ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x‖ ≤
        P.C_int * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) := fun k hk => by
      have hkN : k ≤ P.N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hd0 : deriv (chiFlight P.o P.N P.b_star P.ρ k) s = 0
      · rw [hd0]; simp only [Complex.ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg P.hCint_nn P.hL_pos.le) (Real.rpow_nonneg P.hh.le _)
      · have hdist := chiFlight_deriv_exterior_dist P.hΩ P.hcol2 P.hreg P.hL1 P.hc0_pos P.hc0_rc P.hc0_col
          P.halpha hkN hd0 x (subset_closure hx)
        have hdt := chiFlight_active_dt_bound (h := P.h) P.hΩ P.hreg P.ch_at P.w P.K P.hb_pos P.hb_le1 P.hρ.1 P.hρ.2 P.hN1_gt hkN hs.1 hs.2 (Or.inr hd0)
        have hcenter : (P.fl k).y + (2 * (s - (P.fl k).tRef)) • (P.fl k).p = P.o.atFlight k (2 * P.ρ * s) :=
          flightRec_center P.hreg P.ch_at P.w P.K P.h P.hρ_pos.ne' k s
        have hdt_pow : (1 + 2 * |s - (P.fl k).tRef|) ^ (P.m_dec + (n + 1)) ≤ P.T_fl ^ (P.m_dec + (n + 1)) := by
          change |s - (P.fl k).tRef| ≤ diam P.Ω + 2 at hdt
          exact pow_le_pow_left₀ (by linarith [abs_nonneg (s - (P.fl k).tRef)]) (by rw [P.hTfl_eq]; linarith) _
        have hd_bd : |deriv (chiFlight P.o P.N P.b_star P.ρ k) s| ≤ (6 * P.C_st / (4 * P.c_0)) * (P.L : ℝ) := by
          refine (chiFlight_deriv_bounds P.o P.N P.hb_pos P.hρ_pos.le P.hρ.2 P.hCst k s).trans_eq ?_
          dsimp only [PacketRun.b_star]; field_simp [P.hc0_pos.ne', P.hL_pos.ne']
        rw [norm_mul, norm_mul, P.hfl_theta k, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hsum_j : ‖∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
              freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x‖ ≤
            (P.K + 1 : ℝ) * ((1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
              P.T_fl ^ (P.m_dec + (n + 1)) * P.G0) * P.h ^ (19 / 2 : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have hj_b : ∀ j : Fin (P.K + 1),
              ‖((P.δ : ℂ) ^ j.1) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x‖ ≤
              (1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
                P.T_fl ^ (P.m_dec + (n + 1)) * P.G0 * P.h ^ (19 / 2 : ℝ) := fun j => by
            rw [norm_mul]
            have hfw := freeWave_norm_le_of_dist P.m_dec P.hh (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s hD_pos (hcenter.symm ▸ hdist)
            have hsch : schwartzL2 (P.m_dec + (n + 1)) ((P.fl k).F j) ≤ P.h ^ (-(1 / 2 : ℝ)) * P.G0 := by
              have hm1 : P.m_dec + (n + 1) ≤ P.m_tot + (P.K - j.1) * stepLoss (n := n) P.w P.K := by
                have := P.hm_dec_le; omega
              exact (schwartzL2_le_gradedNorm P.K P.m_tot _ _ j hm1).trans
                ((P.hgrad_k k hkN).trans (mul_le_mul_of_nonneg_right P.hexp_sem P.hG0_nn))
            refine (mul_le_mul (hδj j) hfw (norm_nonneg _) zero_le_one).trans ?_
            rw [one_mul]
            have h1 : P.δ ^ (-((n + 1 : ℕ) : ℝ) / 2) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec ≤ P.h ^ (10 : ℝ) :=
              (mul_le_mul hδ_le8 hD_pow (pow_nonneg (div_nonneg hδ.le hD_pos.le) _) (Real.rpow_nonneg hδ.le _)).trans hδ_pow_sep_r
            have h2 := mul_le_mul h1 (mul_le_mul hdt_pow hsch (schwartzL2_nonneg _ _) hTfl_nn)
              (mul_nonneg (pow_nonneg (by linarith [abs_nonneg (s - (P.fl k).tRef)]) _) (schwartzL2_nonneg _ _))
              (Real.rpow_nonneg P.hh.le _)
            have h3 := mul_le_mul_of_nonneg_left h2 hpre_nn
            calc (1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
                    P.δ ^ (-((n + 1 : ℕ) : ℝ) / 2) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec *
                    (1 + 2 * |s - (P.fl k).tRef|) ^ (P.m_dec + (n + 1)) * schwartzL2 (P.m_dec + (n + 1)) ((P.fl k).F j)
                = ((1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2)) *
                    ((P.δ ^ (-((n + 1 : ℕ) : ℝ) / 2) * (P.δ / (P.c_0 * (P.L : ℝ)⁻¹ ^ 2)) ^ P.m_dec) *
                      ((1 + 2 * |s - (P.fl k).tRef|) ^ (P.m_dec + (n + 1)) * schwartzL2 (P.m_dec + (n + 1)) ((P.fl k).F j))) := by ring
              _ ≤ ((1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2)) *
                    (P.h ^ (10 : ℝ) * (P.T_fl ^ (P.m_dec + (n + 1)) * (P.h ^ (-(1 / 2 : ℝ)) * P.G0))) := h3
              _ = (1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
                    P.T_fl ^ (P.m_dec + (n + 1)) * P.G0 * P.h ^ (19 / 2 : ℝ) := by rw [← h10_half]; ring
          refine (Finset.sum_le_sum fun j _ => hj_b j).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact le_of_eq (by ring)
        refine (mul_le_mul hd_bd hsum_j (norm_nonneg _) (mul_nonneg hst_nn P.hL_pos.le)).trans ?_
        rw [P.hCint_eq]; exact le_of_eq (by ring)
    refine (Finset.sum_le_sum htk).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hNL_h : ((P.N + 1 : ℕ) : ℝ) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) ≤ P.h ^ 8 := by
      have hN1_le : ((P.N + 1 : ℕ) : ℝ) ≤ 2 * (P.L : ℝ) := by
        have : (P.N : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast P.hN_le
        push_cast; linarith [P.hL_ge1]
      have hL2_le : (P.L : ℝ) ^ 2 ≤ P.h ^ (-(1 / 2 : ℝ)) :=
        (pow_le_pow_right₀ P.hL_ge1 (by norm_num : 2 ≤ 4)).trans P.hL_pow4
      have hpow9 : P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (19 / 2 : ℝ) = P.h ^ (1 / 2 : ℝ) * P.h ^ (17 / 2 : ℝ) := by
        rw [← Real.rpow_add P.hh, ← Real.rpow_add P.hh]; congr 1; norm_num
      have h17_8 : P.h ^ (17 / 2 : ℝ) ≤ P.h ^ 8 := by
        rw [← Real.rpow_natCast P.h 8]; exact Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 (by norm_num)
      calc ((P.N + 1 : ℕ) : ℝ) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ)
          ≤ (2 * (P.L : ℝ)) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN1_le P.hL_pos.le) (Real.rpow_nonneg P.hh.le _)
        _ = 2 * ((P.L : ℝ) ^ 2 * P.h ^ (19 / 2 : ℝ)) := by ring
        _ ≤ 2 * (P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (19 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2_le (Real.rpow_nonneg P.hh.le _)) (by norm_num)
        _ = (2 * P.h ^ (1 / 2 : ℝ)) * P.h ^ (17 / 2 : ℝ) := by rw [hpow9]; ring
        _ ≤ 1 * P.h ^ 8 := mul_le_mul P.h2h_le1 h17_8 (Real.rpow_nonneg P.hh.le _) zero_le_one
        _ = P.h ^ 8 := one_mul _
    calc ((P.N + 1 : ℕ) : ℝ) * (P.C_int * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ))
        = P.C_int * (((P.N + 1 : ℕ) : ℝ) * (P.L : ℝ) * P.h ^ (19 / 2 : ℝ)) := by ring
      _ ≤ P.C_int * P.h ^ 8 := mul_le_mul_of_nonneg_left hNL_h P.hCint_nn
  -- Combine commutator + liftWall bounds into pointwise PDE residual bound on [0, T] × Ω
  have hres_pt : ∀ s ∈ Icc 0 P.T, ∀ x ∈ P.Ω,
      ‖Complex.I * (P.h : ℂ) * ut s x + ((P.h : ℂ) ^ 2) * lap (u s) x‖ ≤
        (P.C_int + 2 * P.C_lift * P.C_bd) * P.h ^ 8 := fun s hs x hx => by
    have hsTz : s ∈ Icc 0 P.Tz := ⟨hs.1, hs.2.trans P.hT_le⟩
    have hlap_u : lap (u s) x = lap (vGlued P.fl P.o P.N P.b_star P.ρ P.h s) x -
        lap (liftWall P.Ω P.r_c P.hr_c P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s)) x := by
      have hsub : u s = fun q => vGlued P.fl P.o P.N P.b_star P.ρ P.h s q +
          (-1 : ℂ) * liftWall P.Ω P.r_c P.hr_c P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s) q :=
        funext fun q => by dsimp only [u]; ring
      rw [hsub, lap_add (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s)
        (contDiff_const.mul (liftWall_contDiff P.hΩ P.hr_c P.hcol1 P.w (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s))),
        lap_const_mul _ (liftWall_contDiff P.hΩ P.hr_c P.hcol1 P.w (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h s))]; ring
    have hres_eq : Complex.I * (P.h : ℂ) * ut s x + ((P.h : ℂ) ^ 2) * lap (u s) x =
        Complex.I * (P.h : ℂ) * (∑ k ∈ Finset.range (P.N + 1),
          ((deriv (chiFlight P.o P.N P.b_star P.ρ k) s : ℝ) : ℂ) * (P.fl k).θ *
            ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
              freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) s x) -
        Complex.I * (P.h : ℂ) * liftWall P.Ω P.r_c P.hr_c P.w (vtGlued P.fl P.o P.N P.b_star P.ρ P.h s) x -
        ((P.h : ℂ) ^ 2) * lap (liftWall P.Ω P.r_c P.hr_c P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h s)) x := by
      rw [hlap_u]; dsimp only [ut, PacketRun.δ]
      linear_combination pde_residual_vGlued P.fl P.o P.N P.b_star P.ρ P.h s x
    have hih : ‖Complex.I * (P.h : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg P.hh.le]; exact P.hh1
    have hh2 : ‖(P.h : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg P.hh.le]; exact pow_le_one₀ P.hh.le P.hh1
    rw [hres_eq]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_mul (Complex.I * (P.h : ℂ)), norm_mul (Complex.I * (P.h : ℂ)), norm_mul ((P.h : ℂ) ^ 2)]
    have h1 := (mul_le_mul hih (hcomm_bd s hsTz x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 := (mul_le_mul hih (hlift_vt s hsTz x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 := (mul_le_mul hh2 (hlift_v s hsTz x).2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith only [h1, h2, h3]
  -- Apply duhamel_L2_wall
  let M_res : ℝ := Real.sqrt (vol P.Ω) * ((P.C_int + 2 * P.C_lift * P.C_bd) * P.h ^ 8)
  have hMres_nn : 0 ≤ M_res := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (add_nonneg P.hCint_nn (mul_nonneg (mul_nonneg (by norm_num) (by linarith [P.hClift])) P.hCbd_nn)) (pow_nonneg P.hh.le 8))
  have hduh := duhamel_L2_wall P.hΩ P.hS P.hh P.hT0 hMres_nn u ut
    (fun s _ => hu_smooth s) (fun s _ => hu_bc s)
    (fun s _ => bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1 (hut_smooth s).continuous)
    hpair_deriv hres_cont
    (fun s hs => norm_toLp_le_of_bound P.hΩ _
      (mul_nonneg (add_nonneg P.hCint_nn (mul_nonneg (mul_nonneg (by norm_num) (by linarith [P.hClift])) P.hCbd_nn)) (pow_nonneg P.hh.le 8))
      (hres_pt s hs))
  let u0_Lp : Space P.Ω := (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1 (hu_smooth 0).continuous).toLp (u 0)
  let uT_Lp : Space P.Ω := (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1 (hu_smooth P.T).continuous).toLp (u P.T)
  let lv0_Lp : Space P.Ω := (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1
    (liftWall_contDiff P.hΩ P.hr_c P.hcol1 P.w (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h 0)).continuous).toLp _
  let lvT_Lp : Space P.Ω := (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1
    (liftWall_contDiff P.hΩ P.hr_c P.hcol1 P.w (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h P.T)).continuous).toLp _
  -- Exact initial match: vGlued 0 = packet, so u0_Lp = p_Lp - lv0_Lp
  have h2b_t1 : 2 * P.b_star < P.o.t 1 := by
    have ht1 := (orbit_t0_t1_bounds P.hΩ P.hreg P.hsd_z).2
    have h1 : 2 * P.b_star ≤ (2 / 5 : ℝ) * (P.L : ℝ)⁻¹ := by
      dsimp only [PacketRun.b_star]; nlinarith only [P.hc0_20, P.hLinv_pos]
    linarith only [ht1, h1, P.hLinv_pos]
  have hv0_eq := vGlued_zero_eq_packet (ρ := P.ρ) (h := P.h) P.hΩ P.hreg P.ch_at P.w P.K P.N P.hb_pos h2b_t1
  have hu0_sub : u0_Lp - p_Lp = -lv0_Lp := by
    apply Lp.ext
    filter_upwards [(bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1 (hu_smooth 0).continuous).coeFn_toLp,
      packetLp_ae P.hΩ P.h P.z.1 (P.ρ • P.z.2.val),
      (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1
        (liftWall_contDiff P.hΩ P.hr_c P.hcol1 P.w (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h 0)).continuous).coeFn_toLp,
      Lp.coeFn_sub u0_Lp p_Lp, Lp.coeFn_neg lv0_Lp] with x hx1 hx2 hx3 hx4 hx5
    rw [hx4, hx5, Pi.sub_apply, Pi.neg_apply, hx1, hx2, hx3]
    change (vGlued P.fl P.o P.N P.b_star P.ρ P.h 0 x -
      liftWall P.Ω P.r_c P.hr_c P.w (vGlued P.fl P.o P.N P.b_star P.ρ P.h 0) x) -
      packet P.h P.z.1 (P.ρ • P.z.2.val) x = _
    dsimp only [PacketRun.fl]; rw [hv0_eq]; ring
  have huT_sub : uT_Lp - vT_Lp = -lvT_Lp := by
    apply Lp.ext
    filter_upwards [(bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1 (hu_smooth P.T).continuous).coeFn_toLp,
      (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1
        (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h P.T).continuous).coeFn_toLp,
      (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1
        (liftWall_contDiff P.hΩ P.hr_c P.hcol1 P.w (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h P.T)).continuous).coeFn_toLp,
      Lp.coeFn_sub uT_Lp vT_Lp, Lp.coeFn_neg lvT_Lp] with x hx1 hx2 hx3 hx4 hx5
    rw [hx4, hx5, Pi.sub_apply, Pi.neg_apply, hx1, hx2, hx3]; dsimp only [u]; ring
  have hunit_sub : ∀ a b : Space P.Ω, unitary P.h P.hS P.T (a - b) =
      unitary P.h P.hS P.T a - unitary P.h P.hS P.T b := fun a b => by
    apply (hilbertBasis P.hS).repr.injective
    ext j
    change coeff P.hS (unitary P.h P.hS P.T (a - b)) j =
      ((hilbertBasis P.hS).repr (unitary P.h P.hS P.T a - unitary P.h P.hS P.T b)) j
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
    change coeff P.hS (unitary P.h P.hS P.T (a - b)) j =
      coeff P.hS (unitary P.h P.hS P.T a) j - coeff P.hS (unitary P.h P.hS P.T b) j
    rw [coeff_unitary, coeff_unitary, coeff_unitary]
    change phaseMul P.h P.S P.T j * ((hilbertBasis P.hS).repr (a - b) j) = _
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, mul_sub]; rfl
  have hlv0_bd : ‖lv0_Lp‖ ≤ Real.sqrt (vol P.Ω) * (P.C_lift * (P.C_bd * P.h ^ 8)) :=
    norm_toLp_le_of_bound P.hΩ _ (mul_nonneg (by linarith [P.hClift]) (mul_nonneg P.hCbd_nn (pow_nonneg P.hh.le 8)))
      (fun x _ => (hlift_v 0 ⟨le_rfl, P.hTz_pos.le⟩ x).1)
  have hlvT_bd : ‖lvT_Lp‖ ≤ Real.sqrt (vol P.Ω) * (P.C_lift * (P.C_bd * P.h ^ 8)) :=
    norm_toLp_le_of_bound P.hΩ _ (mul_nonneg (by linarith [P.hClift]) (mul_nonneg P.hCbd_nn (pow_nonneg P.hh.le 8)))
      (fun x _ => (hlift_v P.T ⟨P.hT0, P.hT_le⟩ x).1)
  have hh84 : P.h ^ 8 ≤ P.h ^ 4 := by
    rw [← Real.rpow_natCast P.h 8, ← Real.rpow_natCast P.h 4]
    exact Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 (by norm_num)
  have hTh_84 : (P.T / P.h) * P.h ^ 8 ≤ P.h ^ 4 := by
    have hT_h12 : P.T ≤ P.h ^ (-(1 / 2 : ℝ)) := by
      have : P.T ≤ (P.L : ℝ) := by linarith only [P.hT_le, P.hTz_ltL, P.hTz_pos]
      exact this.trans P.hL_h12
    have hpow : P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (7 : ℝ) = P.h ^ (13 / 2 : ℝ) := by
      rw [← Real.rpow_add P.hh]; congr 1; norm_num
    have h13 : P.h ^ (13 / 2 : ℝ) ≤ P.h ^ 4 := by
      rw [← Real.rpow_natCast P.h 4]; exact Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 (by norm_num)
    calc (P.T / P.h) * P.h ^ 8 = P.T * P.h ^ 7 := by field_simp [P.hh.ne']
      _ ≤ P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (7 : ℝ) := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right hT_h12 (pow_nonneg P.hh.le 7)
      _ = P.h ^ (13 / 2 : ℝ) := hpow
      _ ≤ P.h ^ 4 := h13
  have hL2_diff : ‖unitary P.h P.hS P.T p_Lp - vT_Lp‖ ≤ P.C_duh * P.h ^ 4 := by
    have hdecomp : unitary P.h P.hS P.T p_Lp - vT_Lp =
        (unitary P.h P.hS P.T p_Lp - unitary P.h P.hS P.T u0_Lp) +
        (unitary P.h P.hS P.T u0_Lp - uT_Lp) + (uT_Lp - vT_Lp) := by abel
    rw [hdecomp]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have hClift_nn : 0 ≤ P.C_lift := by linarith [P.hClift]
    have hA : ‖unitary P.h P.hS P.T p_Lp - unitary P.h P.hS P.T u0_Lp‖ ≤
        Real.sqrt (vol P.Ω) * P.C_lift * P.C_bd * P.h ^ 4 := by
      rw [← hunit_sub, norm_unitary, norm_sub_rev, hu0_sub, norm_neg]
      refine hlv0_bd.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hh84
        (mul_nonneg (Real.sqrt_nonneg (vol P.Ω)) (mul_nonneg hClift_nn P.hCbd_nn))
      exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
    have hB : ‖unitary P.h P.hS P.T u0_Lp - uT_Lp‖ ≤
        Real.sqrt (vol P.Ω) * (P.C_int + 2 * P.C_lift * P.C_bd) * P.h ^ 4 := by
      rw [norm_sub_rev]
      refine hduh.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hTh_84
        (mul_nonneg (Real.sqrt_nonneg (vol P.Ω)) (add_nonneg P.hCint_nn (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hClift_nn) P.hCbd_nn)))
      dsimp only [M_res]
      exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
    have hC : ‖uT_Lp - vT_Lp‖ ≤ Real.sqrt (vol P.Ω) * P.C_lift * P.C_bd * P.h ^ 4 := by
      rw [huT_sub, norm_neg]
      refine hlvT_bd.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hh84
        (mul_nonneg (Real.sqrt_nonneg (vol P.Ω)) (mul_nonneg hClift_nn P.hCbd_nn))
      exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
    rw [P.hCduh_eq]; linarith only [hA, hB, hC]
  have hcorr_diff : corr P.h P.hS p_Lp P.T - inner ℂ p_Lp vT_Lp = inner ℂ p_Lp (unitary P.h P.hS P.T p_Lp - vT_Lp) := by
    unfold corr; rw [inner_sub_right]
  rw [hcorr_diff]
  refine (norm_inner_le_norm p_Lp _).trans ?_
  have hp1 : ‖p_Lp‖ ≤ 1 := packetLp_norm_le_one P.hΩ P.hh P.z.1 (P.ρ • P.z.2.val)
  have h1 := (mul_le_mul hp1 hL2_diff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith only [h1, mul_nonneg P.hCduh_nn (pow_nonneg P.hh.le 4)]

/-- Helper 5: Inner-product comparison between `⟪p_Lp, vGlued T⟫` and `corr0 h (ρ • z.2) T`
via complement truncation (`m_dec`) and phase-space non-return overlap (`m_ov`). -/
private theorem packet_inner_corr0_bound (P : PacketRun n) :
    let p_Lp : Space P.Ω := packetLp P.hΩ P.h P.z.1 (P.ρ • P.z.2.val)
    let vT_Lp : Space P.Ω :=
      (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1
        (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h P.T).continuous).toLp _
    ‖inner ℂ p_Lp vT_Lp - corr0 P.h (P.ρ • P.z.2.val) P.T‖ ≤ (P.C_comp + 2 * P.C_ov) * P.h ^ 4 := by
  intro p_Lp vT_Lp
  let p₀ : V (n + 1) := P.ρ • P.z.2.val
  have hδ := P.hδ_pos
  have hδ1 := P.hδ_le1
  have hδj : ∀ j : Fin (P.K + 1), ‖(P.δ : ℂ) ^ j.1‖ ≤ 1 := fun j => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]; exact pow_le_one₀ hδ.le hδ1
  -- Express ⟪p_Lp, vT_Lp⟫ as finite sum of Ω-integrals of conj(packet) * freeWave
  have hpack_sq : Integrable (fun x : V (n + 1) => ‖packet P.h P.z.1 p₀ x‖ ^ 2) volume := by
    have heq : (fun x : V (n + 1) => ‖packet P.h P.z.1 p₀ x‖ ^ 2) =
        fun x => ‖freeWave P.h P.z.1 p₀ 0 (gaussSchwartz (d := n + 1)) 0 x‖ ^ 2 := by
      ext x; rw [freeWave_self_gauss]
    rw [heq]; exact (freeWave_L2_sq P.hh P.z.1 p₀ 0 (gaussSchwartz (d := n + 1)) 0).1
  have hprod_int : ∀ k : ℕ, ∀ j : Fin (P.K + 1),
      Integrable (fun x : V (n + 1) => conj (packet P.h P.z.1 p₀ x) *
        freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x) volume := fun k j => by
    have hfw_sq := (freeWave_L2_sq P.hh (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T).1
    have hc : Continuous (fun x : V (n + 1) => conj (packet P.h P.z.1 p₀ x) *
        freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x) :=
      (Complex.continuous_conj.comp (packet_contDiff P.h P.z.1 p₀).continuous).mul
        (freeWave_contDiff_space P.h _ _ _ _ _).continuous
    refine ((hpack_sq.add hfw_sq).const_mul (1 / 2 : ℝ)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, RCLike.norm_conj]
    have hsq : 0 ≤ (‖packet P.h P.z.1 p₀ x‖ - ‖freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x‖) ^ 2 := sq_nonneg _
    dsimp only [Pi.add_apply]; nlinarith only [hsq]
  have hinner_eq : inner ℂ p_Lp vT_Lp =
      ∑ k ∈ Finset.range (P.N + 1), ((chiFlight P.o P.N P.b_star P.ρ k P.T : ℝ) : ℂ) * (P.fl k).θ *
        ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          ∫ x in P.Ω, conj (packet P.h P.z.1 p₀ x) *
            freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x := by
    have h1 : inner ℂ p_Lp vT_Lp = ∫ x in P.Ω, conj (packet P.h P.z.1 p₀ x) * vGlued P.fl P.o P.N P.b_star P.ρ P.h P.T x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [packetLp_ae P.hΩ P.h P.z.1 p₀,
        (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1 (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h P.T).continuous).coeFn_toLp] with x hpx hvx
      rw [hpx, hvx, RCLike.inner_apply]; ring
    rw [h1]
    have hpt : ∀ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) * vGlued P.fl P.o P.N P.b_star P.ρ P.h P.T x =
        ∑ k ∈ Finset.range (P.N + 1), ((chiFlight P.o P.N P.b_star P.ρ k P.T : ℝ) : ℂ) * (P.fl k).θ *
          ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            (conj (packet P.h P.z.1 p₀ x) * freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x) := fun x => by
      unfold vGlued; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, mul_comm (conj _), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by dsimp only [PacketRun.δ]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun k _ => (integrable_finsetSum _ (fun j _ => (hprod_int k j).integrableOn.const_mul _)).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hprod_int k j).integrableOn.const_mul _)]
    congr 1; refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  let fullSum : ℂ :=
    ∑ k ∈ Finset.range (P.N + 1), ((chiFlight P.o P.N P.b_star P.ρ k P.T : ℝ) : ℂ) * (P.fl k).θ *
      ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
        ∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
          freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x
  -- Step 1: Complement truncation bound ‖inner ℂ p_Lp vT_Lp - fullSum‖ ≤ C_comp * h^4
  have hcomp_bd : ‖inner ℂ p_Lp vT_Lp - fullSum‖ ≤ P.C_comp * P.h ^ 4 := by
    rw [hinner_eq]; dsimp only [fullSum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hR_pow : (P.δ / (P.L : ℝ)⁻¹) ^ P.m_dec ≤ P.h ^ (15 : ℝ) := by
      have h1 : (P.δ / (P.L : ℝ)⁻¹) ^ P.m_dec ≤ (P.h ^ (1 / 4 : ℝ)) ^ P.m_dec :=
        pow_le_pow_left₀ (div_nonneg hδ.le P.hLinv_pos.le) P.hR_ratio P.m_dec
      have h2 : (P.h ^ (1 / 4 : ℝ)) ^ P.m_dec = P.h ^ ((P.m_dec : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul P.hh.le]; congr 1; ring
      have h3 : (15 : ℝ) ≤ (P.m_dec : ℝ) / 4 := by
        have hm60 : (60 : ℝ) ≤ (P.m_dec : ℝ) := by exact_mod_cast (by have := P.hm_dec_ge; omega : 60 ≤ P.m_dec)
        linarith
      exact h1.trans (h2.symm ▸ Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 h3)
    have hpre_nn : 0 ≤ (1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * schwartzL2 P.m_dec (gaussSchwartz (d := n + 1)) :=
      mul_nonneg (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]) _) (schwartzL2_nonneg _ _)
    have htk : ∀ k ∈ Finset.range (P.N + 1),
        ‖((chiFlight P.o P.N P.b_star P.ρ k P.T : ℝ) : ℂ) * (P.fl k).θ *
          (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            ∫ x in P.Ω, conj (packet P.h P.z.1 p₀ x) *
              freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x) -
          ((chiFlight P.o P.N P.b_star P.ρ k P.T : ℝ) : ℂ) * (P.fl k).θ *
          (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            ∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
              freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x)‖ ≤
        P.C_comp * P.h ^ (29 / 2 : ℝ) := fun k hk => by
      have hkN : k ≤ P.N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_mul, P.hfl_theta k, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (chiFlight_nonneg _ _ _ _ _ _)]
      refine (mul_le_mul (chiFlight_le_one _ _ _ _ _ _) (norm_sum_le _ _) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      have hj_b : ∀ j : Fin (P.K + 1),
          ‖((P.δ : ℂ) ^ j.1) * (∫ x in P.Ω, conj (packet P.h P.z.1 p₀ x) *
              freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x) -
            ((P.δ : ℂ) ^ j.1) * (∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
              freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x)‖ ≤
          ((1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * schwartzL2 P.m_dec (gaussSchwartz (d := n + 1))) *
            P.G0 * P.h ^ (29 / 2 : ℝ) := fun j => by
        rw [← mul_sub, norm_mul]
        have hfw_l2 := freeWave_L2_sq P.hh (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T
        have htr := norm_pair_sub_integral_le_complement P.hΩ P.hLinv_pos P.hsd_z.le P.hh P.m_dec hfw_l2.1 (hprod_int k j)
        rw [hfw_l2.2, Real.sqrt_sq (normL2S_nonneg _)] at htr
        have hsch : normL2S ((P.fl k).F j) ≤ P.h ^ (-(1 / 2 : ℝ)) * P.G0 := by
          change schwartzL2 0 ((P.fl k).F j) ≤ _
          exact (schwartzL2_le_gradedNorm P.K P.m_tot _ _ j (Nat.zero_le _)).trans
            ((P.hgrad_k k hkN).trans (mul_le_mul_of_nonneg_right P.hexp_sem P.hG0_nn))
        have hpow : P.h ^ (15 : ℝ) * P.h ^ (-(1 / 2 : ℝ)) = P.h ^ (29 / 2 : ℝ) := by
          rw [← Real.rpow_add P.hh]; congr 1; norm_num
        refine (mul_le_mul (hδj j) htr (norm_nonneg _) zero_le_one).trans ?_
        rw [one_mul]
        have h1 := mul_le_mul hR_pow hsch (normL2S_nonneg _) (Real.rpow_nonneg P.hh.le _)
        have h2 := mul_le_mul_of_nonneg_left h1 hpre_nn
        calc ((1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * schwartzL2 P.m_dec (gaussSchwartz (d := n + 1))) *
                (P.δ / (P.L : ℝ)⁻¹) ^ P.m_dec * normL2S ((P.fl k).F j)
            = ((1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * schwartzL2 P.m_dec (gaussSchwartz (d := n + 1))) *
                ((P.δ / (P.L : ℝ)⁻¹) ^ P.m_dec * normL2S ((P.fl k).F j)) := by ring
          _ ≤ ((1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * schwartzL2 P.m_dec (gaussSchwartz (d := n + 1))) *
                (P.h ^ (15 : ℝ) * (P.h ^ (-(1 / 2 : ℝ)) * P.G0)) := h2
          _ = ((1 + ((n + 1 : ℕ) : ℝ)) ^ P.m_dec * schwartzL2 P.m_dec (gaussSchwartz (d := n + 1))) *
                P.G0 * P.h ^ (29 / 2 : ℝ) := by rw [← hpow]; ring
      refine (Finset.sum_le_sum fun j _ => hj_b j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, P.hCcomp_eq]
      exact le_of_eq (by ring)
    refine (Finset.sum_le_sum htk).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_h4 : ((P.N + 1 : ℕ) : ℝ) * P.h ^ (29 / 2 : ℝ) ≤ P.h ^ 4 := by
      have hN1_le : ((P.N + 1 : ℕ) : ℝ) ≤ 2 * (P.L : ℝ) := by
        have : (P.N : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast P.hN_le
        push_cast; linarith [P.hL_ge1]
      have hpow : P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (29 / 2 : ℝ) = P.h ^ (1 / 2 : ℝ) * P.h ^ (27 / 2 : ℝ) := by
        rw [← Real.rpow_add P.hh, ← Real.rpow_add P.hh]; congr 1; norm_num
      have h27 : P.h ^ (27 / 2 : ℝ) ≤ P.h ^ 4 := by
        rw [← Real.rpow_natCast P.h 4]; exact Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 (by norm_num)
      calc ((P.N + 1 : ℕ) : ℝ) * P.h ^ (29 / 2 : ℝ)
          ≤ (2 * (P.L : ℝ)) * P.h ^ (29 / 2 : ℝ) := mul_le_mul_of_nonneg_right hN1_le (Real.rpow_nonneg P.hh.le _)
        _ ≤ (2 * P.h ^ (-(1 / 2 : ℝ))) * P.h ^ (29 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P.hL_h12 (by norm_num)) (Real.rpow_nonneg P.hh.le _)
        _ = (2 * P.h ^ (1 / 2 : ℝ)) * P.h ^ (27 / 2 : ℝ) := by rw [mul_assoc, hpow]; ring
        _ ≤ 1 * P.h ^ 4 := mul_le_mul P.h2h_le1 h27 (Real.rpow_nonneg P.hh.le _) zero_le_one
        _ = P.h ^ 4 := one_mul _
    calc ((P.N + 1 : ℕ) : ℝ) * (P.C_comp * P.h ^ (29 / 2 : ℝ))
        = P.C_comp * (((P.N + 1 : ℕ) : ℝ) * P.h ^ (29 / 2 : ℝ)) := by ring
      _ ≤ P.C_comp * P.h ^ 4 := mul_le_mul_of_nonneg_left hN_h4 P.hCcomp_nn
  -- Step 2: Split fullSum into k = 0 and 1 ≤ k ≤ N
  have hsplit_full : fullSum - corr0 P.h p₀ P.T =
      (((chiFlight P.o P.N P.b_star P.ρ 0 P.T : ℝ) : ℂ) - 1) * corr0 P.h p₀ P.T +
      ∑ k ∈ (Finset.range (P.N + 1)).erase 0, ((chiFlight P.o P.N P.b_star P.ρ k P.T : ℝ) : ℂ) * (P.fl k).θ *
        ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          ∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
            freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x := by
    dsimp only [fullSum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos P.N))]
    have hk0_eq : ((chiFlight P.o P.N P.b_star P.ρ 0 P.T : ℝ) : ℂ) * (P.fl 0).θ *
        (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          ∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
            freeWave P.h (P.fl 0).y (P.fl 0).p (P.fl 0).tRef ((P.fl 0).F j) P.T x) =
        ((chiFlight P.o P.N P.b_star P.ρ 0 P.T : ℝ) : ℂ) * corr0 P.h p₀ P.T := by
      have hsum0 : (∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            ∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
              freeWave P.h (P.fl 0).y (P.fl 0).p (P.fl 0).tRef ((P.fl 0).F j) P.T x) = corr0 P.h p₀ P.T := by
        rw [Finset.sum_eq_single (0 : Fin (P.K + 1))]
        · simp only [Fin.val_zero, pow_zero, one_mul]
          have hy0 : (P.fl 0).y = P.z.1 := rfl
          have hp0 : (P.fl 0).p = p₀ := by dsimp only [PacketRun.fl, p₀]; simp [flightRec, P.hreg.2.2.2.2.1]
          have ht0 : (P.fl 0).tRef = 0 := rfl
          have hF0 : (P.fl 0).F 0 = gaussSchwartz (d := n + 1) := by dsimp only [PacketRun.fl]; simp [flightRec]
          rw [hy0, hp0, ht0, hF0]
          exact inner_packet_freeWave_gauss P.hh P.z.1 p₀ P.T
        · intro j _ hj
          have hFj : (P.fl 0).F j = 0 := by dsimp only [PacketRun.fl]; simp [flightRec, hj]
          have hfw0 : ∀ x, freeWave P.h (P.fl 0).y (P.fl 0).p (P.fl 0).tRef ((P.fl 0).F j) P.T x = 0 := fun x => by
            rw [hFj]; unfold freeWave; simp
          simp [hfw0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hth0 : (P.fl 0).θ = 1 := rfl
      rw [hth0, mul_one, hsum0]
    rw [hk0_eq]; ring
  -- Step 2a: k = 0 cutoff mismatch bound ≤ C_ov * h^4
  have hk0_bd : ‖(((chiFlight P.o P.N P.b_star P.ρ 0 P.T : ℝ) : ℂ) - 1) * corr0 P.h p₀ P.T‖ ≤ P.C_ov * P.h ^ 4 := by
    by_cases hchi1 : chiFlight P.o P.N P.b_star P.ρ 0 P.T = 1
    · rw [hchi1, Complex.ofReal_one, sub_self, zero_mul, norm_zero]
      exact mul_nonneg P.hCov_nn (pow_nonneg P.hh.le 4)
    · have hcoeff : ‖((chiFlight P.o P.N P.b_star P.ρ 0 P.T : ℝ) : ℂ) - 1‖ ≤ 1 := by
        rw [show ((chiFlight P.o P.N P.b_star P.ρ 0 P.T : ℝ) : ℂ) - 1 =
          ((chiFlight P.o P.N P.b_star P.ρ 0 P.T - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [chiFlight_nonneg P.o P.N P.b_star P.ρ 0 P.T],
          by linarith [chiFlight_le_one P.o P.N P.b_star P.ρ 0 P.T]⟩
      -- If chiFlight 0 T ≠ 1, then 2 ρ T > o.t 1 + b_* > o.t 1 > L⁻¹
      have hs_gt : (P.L : ℝ)⁻¹ < 2 * P.ρ * P.T := by
        have hN_ne0 : (0 : ℕ) ≠ P.N := by
          intro h0; apply hchi1; unfold chiFlight; simp [h0]
        have hstep : chiFlight P.o P.N P.b_star P.ρ 0 P.T =
            stepDown (P.o.t 1 + P.b_star) (P.o.t 1 + 2 * P.b_star) (2 * P.ρ * P.T) := by
          unfold chiFlight; simp [hN_ne0]
        have hgt_b : P.o.t 1 + P.b_star < 2 * P.ρ * P.T := by
          by_contra hle; push Not at hle
          exact hchi1 (hstep.trans (stepDown_eq_one (by linarith [P.hb_pos]) hle))
        linarith only [hgt_b, P.hb_pos, (orbit_t0_t1_bounds P.hΩ P.hreg P.hsd_z).2]
      have hcorr_int := inner_packet_freeWave_gauss P.hh P.z.1 p₀ P.T
      have hov := freeWave_overlap_decay P.m_ov P.hh P.z.1 p₀ P.z.1 p₀ 0 (gaussSchwartz (d := n + 1)) P.T
      rw [hcorr_int] at hov
      have hx_norm : ‖P.z.1 - (P.z.1 + (2 * (P.T - 0)) • p₀)‖ = 2 * P.ρ * P.T := by
        have hsub : P.z.1 - (P.z.1 + (2 * (P.T - 0)) • p₀) = (-(2 * P.ρ * P.T)) • P.z.2.val := by
          dsimp only [p₀]; rw [smul_smul]; module
        rw [hsub, norm_smul, mem_sphere_zero_iff_norm.mp P.z.2.prop, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.hρ_pos.le) P.hT0)]
      have hden_pos : 0 < 1 + (‖P.z.1 - (P.z.1 + (2 * (P.T - 0)) • p₀)‖ + ‖p₀ - p₀‖) / P.δ := by
        rw [hx_norm, sub_self, norm_zero, add_zero]
        exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by linarith [P.hLinv_pos]) hδ.le)
      have hratio_T : (1 + 2 * |P.T - 0|) / (1 + (‖P.z.1 - (P.z.1 + (2 * (P.T - 0)) • p₀)‖ + ‖p₀ - p₀‖) / P.δ) ≤
          2 * P.h ^ (1 / 4 : ℝ) := by
        rw [hx_norm, sub_self, norm_zero, add_zero, sub_zero, abs_of_nonneg P.hT0]
        have h2ρT_pos : 0 < 2 * P.ρ * P.T := lt_trans P.hLinv_pos hs_gt
        have hT_le_s : P.T ≤ 2 * P.ρ * P.T := by nlinarith only [P.hρ.1, P.hT0]
        have h1 : (1 + 2 * P.T) / (1 + 2 * P.ρ * P.T / P.δ) ≤ (1 + 2 * (2 * P.ρ * P.T)) / (2 * P.ρ * P.T / P.δ) :=
          div_le_div₀ (by linarith) (by linarith) (div_pos h2ρT_pos hδ) (by linarith)
        have h2 : (1 + 2 * (2 * P.ρ * P.T)) / (2 * P.ρ * P.T / P.δ) = P.δ / (2 * P.ρ * P.T) + 2 * P.δ := by
          have hT_pos : 0 < P.T := by nlinarith only [h2ρT_pos, P.hρ_pos]
          field_simp [P.hρ_pos.ne', hT_pos.ne', hδ.ne']
        have h3 : P.δ / (2 * P.ρ * P.T) ≤ P.h ^ (1 / 4 : ℝ) :=
          (div_le_div_of_nonneg_left hδ.le P.hLinv_pos hs_gt.le).trans P.hR_ratio
        have h4 : 2 * P.δ ≤ P.h ^ (1 / 4 : ℝ) := by
          have hh14_le : P.h ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
            have h16 : (1 / 16 : ℝ) ^ (1 / 4 : ℝ) = 1 / 2 := by
              rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              norm_num
            exact (Real.rpow_le_rpow P.hh.le P.hh16 (by norm_num)).trans_eq h16
          have hsq : P.h ^ (1 / 4 : ℝ) * P.h ^ (1 / 4 : ℝ) = P.δ := by
            dsimp only [PacketRun.δ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add P.hh]; congr 1; norm_num
          nlinarith only [hh14_le, hsq, Real.rpow_nonneg P.hh.le (1 / 4 : ℝ)]
        linarith only [h1, h2, h3, h4]
      have hmov_40 : 40 ≤ P.m_ov := by
        have h1 : (40 : ℝ) < (P.m_ov : ℝ) := by
          have hsub : 0 < 1 / 2 - P.β := by linarith [P.hβ']
          have h40 : (40 : ℝ) < 20 / (1 / 2 - P.β) := by
            rw [lt_div_iff₀ hsub]; linarith [P.hβ]
          exact h40.trans P.hm_ov_ge
        exact_mod_cast h1.le
      have hh_mov : (P.h ^ (1 / 4 : ℝ)) ^ P.m_ov ≤ P.h ^ 4 := by
        rw [← Real.rpow_natCast (P.h ^ (1 / 4 : ℝ)), ← Real.rpow_mul P.hh.le, ← Real.rpow_natCast P.h 4]
        refine Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 ?_
        have : (40 : ℝ) ≤ (P.m_ov : ℝ) := by exact_mod_cast hmov_40
        linarith
      have hcorr_bd : ‖corr0 P.h p₀ P.T‖ ≤ P.C_ov * P.h ^ 4 := by
        refine hov.trans ?_
        have hrew : ((4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov /
              (1 + (‖P.z.1 - (P.z.1 + (2 * (P.T - 0)) • p₀)‖ + ‖p₀ - p₀‖) / P.δ) ^ P.m_ov) *
              schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) * (1 + 2 * |P.T - 0|) ^ P.m_ov *
              schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) =
            (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov *
              ((1 + 2 * |P.T - 0|) / (1 + (‖P.z.1 - (P.z.1 + (2 * (P.T - 0)) • p₀)‖ + ‖p₀ - p₀‖) / P.δ)) ^ P.m_ov *
              schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) * schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) := by
          rw [div_pow]; ring
        dsimp only [PacketRun.δ] at hrew ⊢
        rw [hrew]
        have hpow_r : ((1 + 2 * |P.T - 0|) / (1 + (‖P.z.1 - (P.z.1 + (2 * (P.T - 0)) • p₀)‖ + ‖p₀ - p₀‖) / P.δ)) ^ P.m_ov ≤
            (2 : ℝ) ^ P.m_ov * (P.h ^ (1 / 4 : ℝ)) ^ P.m_ov := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (div_nonneg (by linarith [abs_nonneg (P.T - 0)]) hden_pos.le) hratio_T P.m_ov
        have hbase_nn : 0 ≤ (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov :=
          pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)) _
        have h8pi : (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov * (2 : ℝ) ^ P.m_ov =
            (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov := by rw [← mul_pow]; congr 1; ring
        have h8_nn : 0 ≤ (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov :=
          pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)) _
        have hsc_nn := schwartzL2_nonneg P.m_ov (gaussSchwartz (d := n + 1))
        have hstep1 : (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov *
              ((1 + 2 * |P.T - 0|) / (1 + (‖P.z.1 - (P.z.1 + (2 * (P.T - 0)) • p₀)‖ + ‖p₀ - p₀‖) / P.δ)) ^ P.m_ov *
              schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) * schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) ≤
            (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov *
              schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) * schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) * P.h ^ 4 := by
          have ha := mul_le_mul_of_nonneg_left hpow_r hbase_nn
          have hb : (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov * ((2 : ℝ) ^ P.m_ov * (P.h ^ (1 / 4 : ℝ)) ^ P.m_ov) ≤
              (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov * P.h ^ 4 := by
            rw [← mul_assoc, h8pi]; exact mul_le_mul_of_nonneg_left hh_mov h8_nn
          have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha.trans hb) hsc_nn) hsc_nn
          exact hc.trans_eq (by ring)
        refine hstep1.trans ?_
        have hK1 : (1 : ℝ) ≤ (P.K + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.K]
        have hT1 : (1 : ℝ) ≤ P.T_fl ^ P.m_ov := one_le_pow₀ P.hTfl_ge1
        have hG1 : schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) ≤ P.G0 + schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) := by
          linarith only [P.hG0_nn]
        have hC_le : (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov *
              schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) * schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) ≤ P.C_ov := by
          rw [P.hCov_eq]
          have h1 := mul_le_mul_of_nonneg_left hG1 (mul_nonneg h8_nn hsc_nn)
          have h2 := le_mul_of_one_le_right (mul_nonneg (mul_nonneg h8_nn hsc_nn) (add_nonneg P.hG0_nn hsc_nn)) hT1
          have h3 := le_mul_of_one_le_left
            (mul_nonneg (mul_nonneg (mul_nonneg h8_nn hsc_nn) (add_nonneg P.hG0_nn hsc_nn))
              (pow_nonneg (by linarith [P.hTfl_ge1] : 0 ≤ P.T_fl) P.m_ov)) hK1
          exact (h1.trans (h2.trans h3)).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right hC_le (pow_nonneg P.hh.le 4)
      rw [norm_mul]
      exact (mul_le_mul hcoeff hcorr_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- Step 2b: Active non-return flights 1 ≤ k ≤ N overlap bound ≤ C_ov * h^4
  have hkpos_bd : ‖∑ k ∈ (Finset.range (P.N + 1)).erase 0, ((chiFlight P.o P.N P.b_star P.ρ k P.T : ℝ) : ℂ) * (P.fl k).θ *
        ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
          ∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
            freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x‖ ≤ P.C_ov * P.h ^ 4 := by
    refine (norm_sum_le _ _).trans ?_
    have h8_nn : 0 ≤ (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov :=
      pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)) _
    have hsc_nn := schwartzL2_nonneg P.m_ov (gaussSchwartz (d := n + 1))
    have hTfl_nn : 0 ≤ P.T_fl ^ P.m_ov := pow_nonneg (by linarith [P.hTfl_ge1]) _
    have htk : ∀ k ∈ (Finset.range (P.N + 1)).erase 0,
        ‖((chiFlight P.o P.N P.b_star P.ρ k P.T : ℝ) : ℂ) * (P.fl k).θ *
          ∑ j : Fin (P.K + 1), ((P.δ : ℂ) ^ j.1) *
            ∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
              freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x‖ ≤
        P.C_ov * P.h ^ (39 / 2 : ℝ) := fun k hk => by
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      have hkN : k ≤ P.N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
      by_cases hact : chiFlight P.o P.N P.b_star P.ρ k P.T = 0
      · rw [hact]; simp only [Complex.ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg P.hCov_nn (Real.rpow_nonneg P.hh.le _)
      · have hsep_ph := active_flight_phase_sep P.hΩ P.hreg P.hc0_pos P.hc0_20 P.hρ.1 P.hρ.2 P.hN_le P.hTz_ltL
          P.hN1_gt P.hsd_z P.hnoNear hk1 hkN P.hT0 P.hT_le hact
        have hmin_eq : min ((1 / 2 : ℝ) * P.h ^ P.β) ((1 / 2 : ℝ) * (P.L : ℝ)⁻¹) = (1 / 2 : ℝ) * P.h ^ P.β :=
          min_eq_left (mul_le_mul_of_nonneg_left P.hβ_le_Linv (by norm_num))
        rw [hmin_eq] at hsep_ph
        have hdt := chiFlight_active_dt_bound (h := P.h) P.hΩ P.hreg P.ch_at P.w P.K P.hb_pos P.hb_le1 P.hρ.1 P.hρ.2 P.hN1_gt hkN P.hT0 P.hT_le (Or.inl hact)
        have hcenter : (P.fl k).y + (2 * (P.T - (P.fl k).tRef)) • (P.fl k).p = P.o.atFlight k (2 * P.ρ * P.T) :=
          flightRec_center P.hreg P.ch_at P.w P.K P.h P.hρ_pos.ne' k P.T
        have hp_k : (P.fl k).p = P.ρ • P.o.u k := flightRec_p P.hreg P.ch_at P.w P.K P.h P.ρ k
        have hdt_pow : (1 + 2 * |P.T - (P.fl k).tRef|) ^ P.m_ov ≤ P.T_fl ^ P.m_ov := by
          change |P.T - (P.fl k).tRef| ≤ diam P.Ω + 2 at hdt
          exact pow_le_pow_left₀ (by linarith [abs_nonneg (P.T - (P.fl k).tRef)]) (by rw [P.hTfl_eq]; linarith) _
        have hinv_le : 1 / (1 + (‖P.z.1 - ((P.fl k).y + (2 * (P.T - (P.fl k).tRef)) • (P.fl k).p)‖ + ‖p₀ - (P.fl k).p‖) / P.δ) ≤
            2 * P.h ^ (1 / 2 - P.β) := by
          rw [hcenter, hp_k]
          have hpos_β : 0 < (1 / 2 : ℝ) * P.h ^ P.β / P.δ :=
            div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos P.hh P.β)) hδ
          have h1 : (1 / 2 : ℝ) * P.h ^ P.β / P.δ ≤ 1 + (‖P.z.1 - P.o.atFlight k (2 * P.ρ * P.T)‖ + ‖p₀ - P.ρ • P.o.u k‖) / P.δ := by
            linarith [div_le_div_of_nonneg_right hsep_ph hδ.le]
          have h2 : 1 / (1 + (‖P.z.1 - P.o.atFlight k (2 * P.ρ * P.T)‖ + ‖p₀ - P.ρ • P.o.u k‖) / P.δ) ≤
              1 / ((1 / 2 : ℝ) * P.h ^ P.β / P.δ) :=
            one_div_le_one_div_of_le hpos_β h1
          refine h2.trans_eq ?_
          dsimp only [PacketRun.δ]
          rw [Real.sqrt_eq_rpow, Real.rpow_sub P.hh]
          field_simp [(Real.rpow_pos_of_pos P.hh P.β).ne', (Real.rpow_pos_of_pos P.hh (1 / 2 : ℝ)).ne']
        have hpow_20 : (P.h ^ (1 / 2 - P.β)) ^ P.m_ov ≤ P.h ^ (20 : ℝ) := by
          rw [← Real.rpow_natCast (P.h ^ (1 / 2 - P.β)), ← Real.rpow_mul P.hh.le]
          refine Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 ?_
          have hsub : 0 < 1 / 2 - P.β := by linarith [P.hβ']
          have := (div_lt_iff₀ hsub).mp P.hm_ov_ge
          linarith
        have hpow_39 : P.h ^ (20 : ℝ) * P.h ^ (-(1 / 2 : ℝ)) = P.h ^ (39 / 2 : ℝ) := by
          rw [← Real.rpow_add P.hh]; congr 1; norm_num
        rw [norm_mul, norm_mul, P.hfl_theta k, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (chiFlight_nonneg _ _ _ _ _ _)]
        refine (mul_le_mul (chiFlight_le_one _ _ _ _ _ _) (norm_sum_le _ _) (norm_nonneg _) zero_le_one).trans ?_
        rw [one_mul]
        have hj_b : ∀ j : Fin (P.K + 1),
            ‖((P.δ : ℂ) ^ j.1) * ∫ x : V (n + 1), conj (packet P.h P.z.1 p₀ x) *
              freeWave P.h (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T x‖ ≤
            (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov *
              schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) * P.T_fl ^ P.m_ov * P.G0 * P.h ^ (39 / 2 : ℝ) := fun j => by
          rw [norm_mul]
          have hov := freeWave_overlap_decay P.m_ov P.hh P.z.1 p₀ (P.fl k).y (P.fl k).p (P.fl k).tRef ((P.fl k).F j) P.T
          have hsch : schwartzL2 P.m_ov ((P.fl k).F j) ≤ P.h ^ (-(1 / 2 : ℝ)) * P.G0 :=
            (schwartzL2_le_gradedNorm P.K P.m_tot _ _ j (le_trans P.hm_ov_le (Nat.le_add_right _ _))).trans
              ((P.hgrad_k k hkN).trans (mul_le_mul_of_nonneg_right P.hexp_sem P.hG0_nn))
          refine (mul_le_mul (hδj j) hov (norm_nonneg _) zero_le_one).trans ?_
          rw [one_mul]
          have hbase_nn : 0 ≤ (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov :=
            pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)) _
          have hden_nn : 0 ≤ 1 / (1 + (‖P.z.1 - ((P.fl k).y + (2 * (P.T - (P.fl k).tRef)) • (P.fl k).p)‖ + ‖p₀ - (P.fl k).p‖) / P.δ) :=
            div_nonneg zero_le_one (add_nonneg zero_le_one (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ.le))
          have hdiv_le : (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov /
                (1 + (‖P.z.1 - ((P.fl k).y + (2 * (P.T - (P.fl k).tRef)) • (P.fl k).p)‖ + ‖p₀ - (P.fl k).p‖) / P.δ) ^ P.m_ov ≤
              (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov * P.h ^ (20 : ℝ) := by
            have h1 : 1 / (1 + (‖P.z.1 - ((P.fl k).y + (2 * (P.T - (P.fl k).tRef)) • (P.fl k).p)‖ + ‖p₀ - (P.fl k).p‖) / P.δ) ^ P.m_ov ≤
                (2 : ℝ) ^ P.m_ov * (P.h ^ (1 / 2 - P.β)) ^ P.m_ov := by
              rw [← one_div_pow, ← mul_pow]; exact pow_le_pow_left₀ hden_nn hinv_le P.m_ov
            have h2 := mul_le_mul_of_nonneg_left h1 hbase_nn
            have h8pi : (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov * (2 : ℝ) ^ P.m_ov =
                (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov := by rw [← mul_pow]; congr 1; ring
            calc (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov /
                    (1 + (‖P.z.1 - ((P.fl k).y + (2 * (P.T - (P.fl k).tRef)) • (P.fl k).p)‖ + ‖p₀ - (P.fl k).p‖) / P.δ) ^ P.m_ov
                = (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov *
                    (1 / (1 + (‖P.z.1 - ((P.fl k).y + (2 * (P.T - (P.fl k).tRef)) • (P.fl k).p)‖ + ‖p₀ - (P.fl k).p‖) / P.δ) ^ P.m_ov) := by ring
              _ ≤ (4 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov * ((2 : ℝ) ^ P.m_ov * (P.h ^ (1 / 2 - P.β)) ^ P.m_ov) := h2
              _ = (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov * (P.h ^ (1 / 2 - P.β)) ^ P.m_ov := by rw [← mul_assoc, h8pi]
              _ ≤ (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov * P.h ^ (20 : ℝ) := mul_le_mul_of_nonneg_left hpow_20 h8_nn
          have hstep := mul_le_mul (mul_le_mul_of_nonneg_right hdiv_le hsc_nn)
            (mul_le_mul hdt_pow hsch (schwartzL2_nonneg _ _) hTfl_nn)
            (mul_nonneg (pow_nonneg (by linarith [abs_nonneg (P.T - (P.fl k).tRef)]) _) (schwartzL2_nonneg _ _))
            (mul_nonneg (mul_nonneg h8_nn (Real.rpow_nonneg P.hh.le _)) hsc_nn)
          dsimp only [PacketRun.δ] at hstep ⊢
          exact (le_of_eq (by ring)).trans (hstep.trans_eq (by rw [← hpow_39]; ring))
        refine (Finset.sum_le_sum fun j _ => hj_b j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hG_le : P.G0 ≤ P.G0 + schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) := by linarith only [hsc_nn]
        have hC_le : (P.K + 1 : ℝ) * ((8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ P.m_ov *
              schwartzL2 P.m_ov (gaussSchwartz (d := n + 1)) * P.T_fl ^ P.m_ov * P.G0) ≤ P.C_ov := by
          rw [P.hCov_eq]
          have h1 := mul_le_mul_of_nonneg_left hG_le
            (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P.K] : (0 : ℝ) ≤ (P.K + 1 : ℝ)) h8_nn) hsc_nn) hTfl_nn)
          exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
        exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg P.hh.le _))
    refine (Finset.sum_le_sum htk).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos P.N)),
      Finset.card_range, Nat.succ_sub_one, nsmul_eq_mul]
    have hN_h4 : (P.N : ℝ) * P.h ^ (39 / 2 : ℝ) ≤ P.h ^ 4 := by
      have hNL : (P.N : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast P.hN_le
      have hpow : P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (39 / 2 : ℝ) = P.h ^ (19 : ℝ) := by
        rw [← Real.rpow_add P.hh]; congr 1; norm_num
      have h19 : P.h ^ (19 : ℝ) ≤ P.h ^ 4 := by
        rw [← Real.rpow_natCast P.h 4]; exact Real.rpow_le_rpow_of_exponent_ge P.hh P.hh1 (by norm_num)
      calc (P.N : ℝ) * P.h ^ (39 / 2 : ℝ)
          ≤ P.h ^ (-(1 / 2 : ℝ)) * P.h ^ (39 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (hNL.trans P.hL_h12) (Real.rpow_nonneg P.hh.le _)
        _ = P.h ^ (19 : ℝ) := hpow
        _ ≤ P.h ^ 4 := h19
    calc (P.N : ℝ) * (P.C_ov * P.h ^ (39 / 2 : ℝ))
        = P.C_ov * ((P.N : ℝ) * P.h ^ (39 / 2 : ℝ)) := by ring
      _ ≤ P.C_ov * P.h ^ 4 := mul_le_mul_of_nonneg_left hN_h4 P.hCov_nn
  -- Combine Step 1 + Step 2a + Step 2b
  have htri : inner ℂ p_Lp vT_Lp - corr0 P.h p₀ P.T = (inner ℂ p_Lp vT_Lp - fullSum) + (fullSum - corr0 P.h p₀ P.T) := by ring
  rw [htri]
  refine (norm_add_le _ _).trans ?_
  rw [hsplit_full]
  have h2 := (norm_add_le _ _).trans (add_le_add hk0_bd hkpos_bd)
  linarith only [hcomp_bd, h2]

/-- Helper 6: Ehrenfest logarithmic threshold inequalities for `PacketRun`. -/
private theorem packet_ehrenfest_bounds {γ_sem c_0 β u : ℝ} {P_pair : ℕ}
    (hγ_nn : 0 ≤ γ_sem) (hc0_pos : 0 < c_0) (hc0_20 : c_0 ≤ 1 / 20)
    (hβ : 0 < β) (hu : 0 < u) :
    ∃ (a h₁ : ℝ) (m : ℕ), 0 < a ∧ 0 < h₁ ∧ h₁ ≤ 1 / 16 ∧ 1 ≤ m ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₁ → ∀ {L : ℕ}, m ≤ L → (L : ℝ) ≤ a * Real.log h⁻¹ →
        Real.exp (γ_sem * (L : ℝ)) ≤ h ^ (-(1 / 2 : ℝ)) ∧
        (L : ℝ) ^ P_pair ≤ h ^ (-(1 / 2 : ℝ)) ∧
        (L : ℝ) ^ 4 ≤ h ^ (-(1 / 2 : ℝ)) ∧
        Real.sqrt h / (c_0 * (L : ℝ)⁻¹ ^ 2) ≤ h ^ (1 / 4 : ℝ) ∧
        Real.sqrt h / (L : ℝ)⁻¹ ≤ h ^ (1 / 4 : ℝ) ∧
        h ^ β ≤ (L : ℝ)⁻¹ ∧
        4 * c_0 * (L : ℝ)⁻¹ ≤ u ∧
        4 * c_0 * (L : ℝ)⁻¹ ≤ 1 := by
  let a : ℝ := 1 / (2 * (γ_sem + 1))
  have ha_pos : 0 < a := div_pos one_pos (by linarith)
  let P_max : ℕ := max (max P_pair 4) 1
  have hPmax_pos : (0 : ℝ) < (P_max : ℝ) := by exact_mod_cast (show 0 < P_max by dsimp only [P_max]; omega)
  let r_exp : ℝ := min (min (1 / (2 * (P_max : ℝ))) (1 / 8)) β
  have hr_pos : 0 < r_exp := lt_min (lt_min (div_pos one_pos (by linarith)) (by norm_num)) hβ
  let κ : ℝ := min 1 (Real.sqrt c_0 * r_exp / (2 * a))
  have hκ_pos : 0 < κ := lt_min one_pos (div_pos (mul_pos (Real.sqrt_pos.mpr hc0_pos) hr_pos) (by linarith))
  let h₁ : ℝ := min (1 / 16) (κ ^ (2 / r_exp))
  have hh₁_pos : 0 < h₁ := lt_min (by norm_num) (Real.rpow_pos_of_pos hκ_pos _)
  let m : ℕ := max 1 (Nat.ceil (4 * c_0 / u))
  refine ⟨a, h₁, m, ha_pos, hh₁_pos, min_le_left (1 / 16) (κ ^ (2 / r_exp)), le_max_left 1 _,
    fun {h} hh hh1 {L} hmL hL_log => ?_⟩
  have hh16 : h ≤ 1 / 16 := hh1.trans (min_le_left (1 / 16) (κ ^ (2 / r_exp)))
  have hh_le1 : h ≤ 1 := hh16.trans (by norm_num)
  have hL1 : 1 ≤ L := le_trans (le_max_left 1 _) hmL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hLinv_pos : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL_pos
  have hLinv_le1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1
  have hsc0_le1 : Real.sqrt c_0 ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  -- Master bound: L ≤ √c_0 * h^(-r_exp)
  have hL_master : (L : ℝ) ≤ Real.sqrt c_0 * h ^ (-r_exp) := by
    have hlog := log_inv_le_rpow_div (half_pos hr_pos) hh
    have hh_r : h ^ (r_exp / 2) ≤ Real.sqrt c_0 * r_exp / (2 * a) := by
      have h1 : h ^ (r_exp / 2) ≤ (κ ^ (2 / r_exp)) ^ (r_exp / 2) :=
        Real.rpow_le_rpow hh.le (hh1.trans (min_le_right (1 / 16) (κ ^ (2 / r_exp)))) (half_pos hr_pos).le
      rw [← Real.rpow_mul hκ_pos.le, show (2 / r_exp) * (r_exp / 2) = 1 by field_simp [hr_pos.ne'],
        Real.rpow_one] at h1
      exact h1.trans (min_le_right 1 _)
    have h2 : a / (r_exp / 2) * h ^ (-(r_exp / 2)) ≤ Real.sqrt c_0 * h ^ (-r_exp) := by
      have hmul := mul_le_mul_of_nonneg_left hh_r (Real.rpow_nonneg hh.le (-r_exp))
      have hadd : h ^ (-r_exp) * h ^ (r_exp / 2) = h ^ (-(r_exp / 2)) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      rw [hadd] at hmul
      have h3 := (mul_le_mul_of_nonneg_left hmul (div_pos (by linarith : 0 < 2 * a) hr_pos).le)
      have hl : (2 * a / r_exp) * h ^ (-(r_exp / 2)) = a / (r_exp / 2) * h ^ (-(r_exp / 2)) := by
        field_simp [hr_pos.ne']
      have hr : (2 * a / r_exp) * (h ^ (-r_exp) * (Real.sqrt c_0 * r_exp / (2 * a))) = Real.sqrt c_0 * h ^ (-r_exp) := by
        field_simp [hr_pos.ne', ha_pos.ne']
      linarith only [h3, hl, hr]
    calc (L : ℝ) ≤ a * Real.log h⁻¹ := hL_log
      _ ≤ a * (h ^ (-(r_exp / 2)) / (r_exp / 2)) := mul_le_mul_of_nonneg_left hlog ha_pos.le
      _ = a / (r_exp / 2) * h ^ (-(r_exp / 2)) := by ring
      _ ≤ Real.sqrt c_0 * h ^ (-r_exp) := h2
  have hL_pow_Pmax : (L : ℝ) ^ P_max ≤ h ^ (-(1 / 2 : ℝ)) := by
    have h1 : (L : ℝ) ≤ h ^ (-(1 / (2 * (P_max : ℝ)))) := by
      have hr1 : r_exp ≤ 1 / (2 * (P_max : ℝ)) := (min_le_left _ _).trans (min_le_left _ _)
      have hle : h ^ (-r_exp) ≤ h ^ (-(1 / (2 * (P_max : ℝ)))) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh_le1 (by linarith)
      exact hL_master.trans ((mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) hsc0_le1).trans hle)
    have h2 : (L : ℝ) ^ P_max ≤ (h ^ (-(1 / (2 * (P_max : ℝ))))) ^ P_max :=
      pow_le_pow_left₀ hL_pos.le h1 P_max
    refine h2.trans_eq ?_
    rw [← Real.rpow_natCast (h ^ _), ← Real.rpow_mul hh.le]
    congr 1; field_simp [hPmax_pos.ne']
  have hL2_c0 : (L : ℝ) ^ 2 ≤ c_0 * h ^ (-(1 / 4 : ℝ)) := by
    have hr8 : r_exp ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have h1 : (L : ℝ) ≤ Real.sqrt c_0 * h ^ (-(1 / 8 : ℝ)) :=
      hL_master.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh_le1 (by linarith)) (Real.sqrt_nonneg _))
    have h2 := pow_le_pow_left₀ hL_pos.le h1 2
    refine h2.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hc0_pos.le, ← Real.rpow_natCast (h ^ _), ← Real.rpow_mul hh.le]
    congr 2; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- exp(γ_sem * L) ≤ h^(-1/2)
    have hγa : γ_sem * a ≤ 1 / 2 := by
      dsimp only [a]; rw [mul_one_div, div_le_iff₀ (by linarith : 0 < 2 * (γ_sem + 1))]; linarith
    have hlog_nn : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh_le1)
    have h1 : γ_sem * (L : ℝ) ≤ (1 / 2 : ℝ) * Real.log h⁻¹ :=
      (mul_le_mul_of_nonneg_left hL_log hγ_nn).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hγa hlog_nn))
    calc Real.exp (γ_sem * (L : ℝ)) ≤ Real.exp ((1 / 2 : ℝ) * Real.log h⁻¹) := Real.exp_le_exp.mpr h1
      _ = (h⁻¹) ^ (1 / 2 : ℝ) := by rw [Real.rpow_def_of_pos (inv_pos.mpr hh), mul_comm]
      _ = h ^ (-(1 / 2 : ℝ)) := by rw [Real.inv_rpow hh.le, Real.rpow_neg hh.le]
  · exact (pow_le_pow_right₀ hL_ge1 (le_trans (le_max_left P_pair 4) (le_max_left _ 1))).trans hL_pow_Pmax
  · exact (pow_le_pow_right₀ hL_ge1 (le_trans (le_max_right P_pair 4) (le_max_left _ 1))).trans hL_pow_Pmax
  · -- √h / (c_0 * L⁻¹²) ≤ h^(1/4)
    have h1 : Real.sqrt h / (c_0 * (L : ℝ)⁻¹ ^ 2) = ((L : ℝ) ^ 2 / c_0) * h ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; field_simp [hc0_pos.ne', hL_pos.ne']
    rw [h1]
    have h2 : (L : ℝ) ^ 2 / c_0 ≤ h ^ (-(1 / 4 : ℝ)) := (div_le_iff₀ hc0_pos).mpr (by linarith only [hL2_c0])
    calc ((L : ℝ) ^ 2 / c_0) * h ^ (1 / 2 : ℝ) ≤ h ^ (-(1 / 4 : ℝ)) * h ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hh.le _)
      _ = h ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hh]; congr 1; norm_num
  · -- √h / L⁻¹ ≤ h^(1/4)
    have h1 : Real.sqrt h / (L : ℝ)⁻¹ = (L : ℝ) * h ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm]
    rw [h1]
    have hL_le : (L : ℝ) ≤ h ^ (-(1 / 4 : ℝ)) := by
      have hsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hL_pos.le hL_ge1
      have hc01 : c_0 * h ^ (-(1 / 4 : ℝ)) ≤ h ^ (-(1 / 4 : ℝ)) :=
        mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) (by linarith)
      exact hsq.trans (hL2_c0.trans hc01)
    calc (L : ℝ) * h ^ (1 / 2 : ℝ) ≤ h ^ (-(1 / 4 : ℝ)) * h ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hL_le (Real.rpow_nonneg hh.le _)
      _ = h ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hh]; congr 1; norm_num
  · -- h^β ≤ L⁻¹
    have hL_β : (L : ℝ) ≤ h ^ (-β) :=
      hL_master.trans ((mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) hsc0_le1).trans
        (Real.rpow_le_rpow_of_exponent_ge hh hh_le1 (by linarith [min_le_right (min (1 / (2 * (P_max : ℝ))) (1 / 8)) β])))
    rw [Real.rpow_neg hh.le] at hL_β
    have hinv := inv_anti₀ hL_pos hL_β
    rwa [inv_inv] at hinv
  · -- 4 * c_0 * L⁻¹ ≤ u
    have hceil : 4 * c_0 / u ≤ (L : ℝ) :=
      (Nat.le_ceil (4 * c_0 / u)).trans (by exact_mod_cast le_trans (le_max_right 1 _) hmL)
    have hmul := (div_le_iff₀ hu).mp hceil
    have hinv := mul_le_mul_of_nonneg_right hmul hLinv_pos.le
    have hinv2 : (L : ℝ) * u * (L : ℝ)⁻¹ = u := by field_simp [hL_pos.ne']
    linarith only [hinv, hinv2]
  · nlinarith only [hc0_20, hLinv_le1, hc0_pos]

/-- Helper 7: Combined positive-time packet bound for a `PacketRun`. -/
private theorem packet_run_bound (P : PacketRun n) :
    ‖corr P.h P.hS (packetLp P.hΩ P.h P.z.1 (P.ρ • P.z.2.val)) P.T - corr0 P.h (P.ρ • P.z.2.val) P.T‖ ≤
      (2 * P.C_duh + P.C_comp + 2 * P.C_ov) * P.h ^ 4 := by
  have h1 := packet_duhamel_corr_bound P
  have h2 := packet_inner_corr0_bound P
  let vT_Lp : Space P.Ω := (bounded_memLp P.hΩ.2.2.1 P.hΩ.2.2.2.1
    (vGlued_contDiff P.fl P.o P.N P.b_star P.ρ P.h P.T).continuous).toLp _
  have htri : corr P.h P.hS (packetLp P.hΩ P.h P.z.1 (P.ρ • P.z.2.val)) P.T - corr0 P.h (P.ρ • P.z.2.val) P.T =
      (corr P.h P.hS (packetLp P.hΩ P.h P.z.1 (P.ρ • P.z.2.val)) P.T - inner ℂ (packetLp P.hΩ P.h P.z.1 (P.ρ • P.z.2.val)) vT_Lp) +
      (inner ℂ (packetLp P.hΩ P.h P.z.1 (P.ρ • P.z.2.val)) vT_Lp - corr0 P.h (P.ρ • P.z.2.val) P.T) := by ring
  rw [htri]
  refine (norm_add_le _ _).trans ?_
  linarith only [h1, h2]

/-- Helper 8: Existence of small geometric constant `c_0 > 0`. -/
private theorem exists_packet_c0 {r_c r₀ c_sp C_col B2 : ℝ}
    (hr_c : 0 < r_c) (hr₀ : 0 < r₀) (hc_sp : 0 < c_sp) (hCcol : 1 ≤ C_col) (hB2 : 0 ≤ B2) :
    ∃ c_0 : ℝ, 0 < c_0 ∧ c_0 ≤ 1 / 20 ∧ 8 * c_0 ≤ r_c ∧ 16 * c_0 ≤ r₀ ∧
      40 * c_0 ≤ c_sp ∧ 16 * C_col * c_0 ≤ 1 ∧ 2000 * (B2 + 1) * c_0 ≤ 1 := by
  let c_0 : ℝ := min (1 / 20) (min (r_c / 8) (min (r₀ / 16) (min (c_sp / 40)
    (min (1 / (16 * C_col)) (1 / (2000 * (B2 + 1)))))))
  refine ⟨c_0,
    lt_min (by norm_num) (lt_min (div_pos hr_c (by norm_num)) (lt_min (div_pos hr₀ (by norm_num))
      (lt_min (div_pos hc_sp (by norm_num)) (lt_min (div_pos one_pos (by linarith))
        (div_pos one_pos (by linarith)))))),
    min_le_left _ _,
    by have : c_0 ≤ r_c / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith,
    by have : c_0 ≤ r₀ / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith,
    by have : c_0 ≤ c_sp / 40 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith,
    by
      have h1 : c_0 ≤ 1 / (16 * C_col) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 := (le_div_iff₀ (by linarith : 0 < 16 * C_col)).mp h1; linarith,
    by
      have h1 : c_0 ≤ 1 / (2000 * (B2 + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have h2 := (le_div_iff₀ (by linarith : 0 < 2000 * (B2 + 1))).mp h1; linarith⟩

/-- Main unconditional semiclassical packet comparison in dimension `d = n + 1 ≥ 2`. -/
theorem packetComparison_succ {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {w : Wall} {S : Spectrum (n + 1)}
    (hS : BasisFor Ω (w.D Ω) 0 S) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    PacketComparison hΩ hS β := by
  intro u hu
  -- Domain-uniform atlas, collar, liftWall, spacing, and unitStep bounds
  obtain ⟨r₀, B, hr₀, hB_nn, hatlas⟩ := exists_uniform_boundary_atlas hΩ
  choose ch_at hch_r hch_B using hatlas
  obtain ⟨r_c, C_col, hr_c, hCcol, hcol2⟩ := exists_two_sided_collar_bounds hΩ
  have hcol1 : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω :=
    fun x hx => ⟨(hcol2 x hx).1, (hcol2 x hx).2.1⟩
  obtain ⟨C_lift, hClift, hlift_bd⟩ := exists_liftWall_C2_bound hΩ hr_c hcol1
  obtain ⟨r_b, C_b, M_b, hb_col⟩ := Collar.uniform hΩ
  obtain ⟨c_sp, hc_sp, _, hsp⟩ := Charge.spacing hΩ hb_col
  obtain ⟨C_st, hCst1, hCst⟩ := exists_unitStep_deriv_bound
  obtain ⟨c_0, hc0_pos, hc0_20, hc0_rc, hc0_r0, hc0_sp, hc0_col, hc0_B2⟩ :=
    exists_packet_c0 hr_c hr₀ hc_sp hCcol (hB_nn 2)
  -- Fixed asymptotic orders
  let K : ℕ := n + 41
  let m_dec : ℕ := 2 * (n + 30)
  let m_ov : ℕ := Nat.floor (20 / (1 / 2 - β)) + 1
  have hm_ov_ge : 20 / (1 / 2 - β) < (m_ov : ℝ) := by dsimp only [m_ov]; push_cast; exact Nat.lt_floor_add_one _
  obtain ⟨C_pair, P_pair, m_pair, hCpair, hpair⟩ := exists_wallTraceVal_freeWave_pair_C1t_C2u_bound (n := n) B hB_nn w K
  obtain ⟨C_sep, hCsep, hsep⟩ := exists_wallTraceVal_freeWave_chart_C2u_of_dist hΩ B hB_nn m_dec
  obtain ⟨C_sepL, hCsepL, hsepL⟩ := exists_wallTraceVal_mul_lap_freeWave_chart_C2u_of_dist hΩ B hB_nn m_dec
  let m_tot : ℕ := max m_pair (max (m_dec + n + 6) m_ov)
  obtain ⟨C_step, γ_sem, hCstep, hγ_nn, hgrad_all⟩ := exists_flightRec_gradedNorm_exp_bound hΩ B hB_nn w K m_tot
  obtain ⟨G0, hG0_eq, hG0_nn⟩ : ∃ G0 : ℝ,
      G0 = schwartzL2 (m_tot + K * stepLoss (n := n) w K) (gaussSchwartz (d := n + 1)) ∧ 0 ≤ G0 :=
    ⟨_, rfl, schwartzL2_nonneg _ _⟩
  -- Opaque aggregate constants (introduced via ∃ so the kernel never unfolds nested lets)
  obtain ⟨T_fl, hTfl_eq, hTfl_ge1⟩ : ∃ T_fl : ℝ, T_fl = 1 + 2 * (diam Ω + 2) ∧ 1 ≤ T_fl :=
    ⟨_, rfl, by linarith [Metric.diam_nonneg (s := Ω)]⟩
  obtain ⟨C_bd_core, hCbd_core_eq, hCbd_core_nn⟩ : ∃ C_bd_core : ℝ,
      C_bd_core = C_pair * C_step * G0 ∧ 0 ≤ C_bd_core :=
    ⟨_, rfl, mul_nonneg (mul_nonneg (by linarith) (by linarith)) hG0_nn⟩
  obtain ⟨C_bd_sep, hCbd_sep_eq, hCbd_sep_nn⟩ : ∃ C_bd_sep : ℝ,
      C_bd_sep = (K + 1 : ℝ) * (C_sep + C_sepL) * (1 + 6 * C_st / (4 * c_0)) * T_fl ^ (m_dec + n + 4) * G0 ∧ 0 ≤ C_bd_sep :=
    ⟨_, rfl, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by linarith))
      (add_nonneg zero_le_one (div_nonneg (by linarith) (by linarith)))) (pow_nonneg (by linarith) _)) hG0_nn⟩
  obtain ⟨C_bd, hCbd_eq, hCbd_nn⟩ : ∃ C_bd : ℝ, C_bd = C_bd_core + 4 * C_bd_sep ∧ 0 ≤ C_bd :=
    ⟨_, rfl, add_nonneg hCbd_core_nn (mul_nonneg (by norm_num) hCbd_sep_nn)⟩
  obtain ⟨C_int, hCint_eq, hCint_nn⟩ : ∃ C_int : ℝ,
      C_int = (K + 1 : ℝ) * (6 * C_st / (4 * c_0)) * (1 + ((n + 1 : ℕ) : ℝ)) ^ m_dec *
        Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) * T_fl ^ (m_dec + (n + 1)) * G0 ∧ 0 ≤ C_int :=
    ⟨_, rfl, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
      (div_nonneg (by linarith) (by linarith))) (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]) _))
      (Real.rpow_nonneg Real.pi_pos.le _)) (pow_nonneg (by linarith) _)) hG0_nn⟩
  obtain ⟨C_duh, hCduh_eq, hCduh_nn⟩ : ∃ C_duh : ℝ,
      C_duh = Real.sqrt (vol Ω) * (C_int + 2 * C_lift * C_bd) + 2 * Real.sqrt (vol Ω) * C_lift * C_bd ∧ 0 ≤ C_duh :=
    ⟨_, rfl, add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hCint_nn (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hCbd_nn)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)) hCbd_nn)⟩
  obtain ⟨C_comp, hCcomp_eq, hCcomp_nn⟩ : ∃ C_comp : ℝ,
      C_comp = (K + 1 : ℝ) * ((1 + ((n + 1 : ℕ) : ℝ)) ^ m_dec * schwartzL2 m_dec (gaussSchwartz (d := n + 1))) * G0 ∧ 0 ≤ C_comp :=
    ⟨_, rfl, mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
      (mul_nonneg (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]) _) (schwartzL2_nonneg _ _))) hG0_nn⟩
  obtain ⟨C_ov, hCov_eq, hCov_nn⟩ : ∃ C_ov : ℝ,
      C_ov = (K + 1 : ℝ) * (8 * Real.pi * (1 + ((n + 1 : ℕ) : ℝ)) ^ 2) ^ m_ov *
        schwartzL2 m_ov (gaussSchwartz (d := n + 1)) * T_fl ^ m_ov * (G0 + schwartzL2 m_ov (gaussSchwartz (d := n + 1))) ∧ 0 ≤ C_ov :=
    ⟨_, rfl, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
      (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)) _))
      (schwartzL2_nonneg _ _)) (pow_nonneg (by linarith) _)) (add_nonneg hG0_nn (schwartzL2_nonneg _ _))⟩
  obtain ⟨a, h₁, m, ha_pos, hh₁_pos, hh₁_16, hm1, hehr⟩ :=
    packet_ehrenfest_bounds (P_pair := P_pair) hγ_nn hc0_pos hc0_20 hβ hu
  refine ⟨a, 2 * C_duh + C_comp + 2 * C_ov, h₁, m, ha_pos,
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCduh_nn) hCcomp_nn) (mul_nonneg (by norm_num) hCov_nn), hh₁_pos,
    fun h hh hh1 L hmL hL_log z hz ρ hρ t ht => ?_⟩
  have hh16 : h ≤ 1 / 16 := hh1.trans hh₁_16
  have hh_le1 : h ≤ 1 := hh16.trans (by norm_num)
  have hL1 : 1 ≤ L := le_trans hm1 hmL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  obtain ⟨hexp_sem, hL_Ppair, hL_pow4, hD_ratio, hR_ratio, hβ_le_Linv, hb_le_u, hb_le1⟩ := hehr hh hh1 hmL hL_log
  obtain ⟨o, N, hreg, hTz_ge, hTz_ltL, hN_le, hN_t, hN1_gt, hamt, hsd_z, hnoNear, hnoThin⟩ :=
    exists_hit_count_horizon hΩ hu hz
  have hTz_pos : 0 < Budget.duration Ω L (h ^ β) z := hu.trans_le hTz_ge
  have halpha : ∀ j : ℕ, 1 ≤ j → j ≤ N → (L : ℝ)⁻¹ < Charge.alpha Ω o j := fun j hj1 hjN =>
    hit_alpha_gt_inv_L hΩ (add_nonneg (by norm_num) (Metric.diam_nonneg (s := Ω))) hreg hnoThin hj1
      (le_trans (hreg.mono.monotone (by exact_mod_cast hjN : (j : ℤ) ≤ (N : ℤ))) (by linarith only [hN_t, hTz_ltL, hTz_pos]))
  have hgap : ∀ k : ℕ, 1 ≤ k → k ≤ N → o.t k + 5 * (4 * c_0 * (L : ℝ)⁻¹) < o.t (k + 1) := fun k hk1 hkN => by
    have hsp_k := hsp z o hreg (k : ℤ)
    have hα_k := halpha k hk1 hkN
    have h1 : 5 * (4 * c_0 * (L : ℝ)⁻¹) < c_sp * Charge.alpha Ω o k := by
      have ha : 20 * c_0 < c_sp := by linarith only [hc0_sp, hc0_pos]
      have hb : 20 * c_0 * (L : ℝ)⁻¹ < c_sp * Charge.alpha Ω o k :=
        mul_lt_mul' ha.le hα_k (inv_pos.mpr hL_pos).le hc_sp
      linarith only [hb]
    linarith only [hsp_k, h1]
  have hgrad := hgrad_all ch_at hch_B hreg hh hρ.1 hρ.2 hamt
  have hδ_pow_core : (Real.sqrt h) ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 10) * (Real.sqrt h) ^ (K + 1) ≤ h ^ 10 := by
    have hδ := Real.sqrt_pos.mpr hh
    rw [← Real.rpow_natCast (Real.sqrt h), ← Real.rpow_add hδ, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le, ← Real.rpow_natCast h 10]
    refine Real.rpow_le_rpow_of_exponent_ge hh hh_le1 ?_
    dsimp only [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_pow_sep : (Real.sqrt h) ^ (-(((n + 1 : ℕ) : ℝ) / 2) - 8) * (h ^ (1 / 4 : ℝ)) ^ m_dec ≤ h ^ 10 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le, ← Real.rpow_natCast (h ^ (1 / 4 : ℝ)), ← Real.rpow_mul hh.le,
      ← Real.rpow_add hh, ← Real.rpow_natCast h 10]
    refine Real.rpow_le_rpow_of_exponent_ge hh hh_le1 ?_
    dsimp only [m_dec]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  -- Nonnegative-time reduction via conjugate symmetry of corr and corr0
  have hpos_time : ∀ T : ℝ, 0 ≤ T → T ≤ Budget.duration Ω L (h ^ β) z →
      ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) T - corr0 h (ρ • z.2.val) T‖ ≤
        (2 * C_duh + C_comp + 2 * C_ov) * h ^ 4 := fun T hT0 hT_le =>
    packet_run_bound
      { Ω := Ω, hΩ := hΩ, w := w, S := S, hS := hS, β := β, hβ := hβ, hβ' := hβ', u := u, hu := hu,
        r₀ := r₀, B := B, hr₀ := hr₀, hB_nn := hB_nn, ch_at := ch_at, hch_r := hch_r, hch_B := hch_B,
        r_c := r_c, C_col := C_col, hr_c := hr_c, hCcol := hCcol, hcol2 := hcol2,
        C_lift := C_lift, hClift := hClift, hlift_bd := hlift_bd,
        c_sp := c_sp, hc_sp := hc_sp, C_st := C_st, hCst1 := hCst1, hCst := hCst,
        c_0 := c_0, hc0_pos := hc0_pos, hc0_20 := hc0_20, hc0_rc := hc0_rc, hc0_r0 := hc0_r0,
        hc0_sp := hc0_sp, hc0_col := hc0_col, hc0_B2 := hc0_B2,
        K := K, m_dec := m_dec, m_ov := m_ov, hm_dec_ge := le_rfl, hm_ov_ge := hm_ov_ge,
        C_pair := C_pair, P_pair := P_pair, m_pair := m_pair, hCpair := hCpair,
        hpair := fun {_} hr' {_} ch h1 h2 {_} ch' h3 h4 h5 {_ _} h6 h7 h8 h9 {_} h10 h11 {_ _ _} h12 h13 h14 h15 F_in =>
          hpair hr' ch h1 h2 ch' h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 F_in,
        C_sep := C_sep, hCsep := hCsep, hsep := hsep, C_sepL := C_sepL, hCsepL := hCsepL, hsepL := hsepL,
        m_tot := m_tot, hm_pair_le := le_max_left _ _, hm_dec_le := le_trans (le_max_left _ _) (le_max_right _ _),
        hm_ov_le := le_trans (le_max_right _ _) (le_max_right _ _),
        C_step := C_step, γ_sem := γ_sem, hCstep := hCstep, hγ_nn := hγ_nn, G0 := G0, hG0_nn := hG0_nn,
        T_fl := T_fl, hTfl_eq := hTfl_eq, hTfl_ge1 := hTfl_ge1,
        C_bd_core := C_bd_core, hCbd_core_eq := hCbd_core_eq, hCbd_core_nn := hCbd_core_nn,
        C_bd_sep := C_bd_sep, hCbd_sep_eq := hCbd_sep_eq, hCbd_sep_nn := hCbd_sep_nn,
        C_bd := C_bd, hCbd_eq := hCbd_eq, hCbd_nn := hCbd_nn,
        C_int := C_int, hCint_eq := hCint_eq, hCint_nn := hCint_nn,
        C_duh := C_duh, hCduh_eq := hCduh_eq, hCduh_nn := hCduh_nn,
        C_comp := C_comp, hCcomp_eq := hCcomp_eq, hCcomp_nn := hCcomp_nn,
        C_ov := C_ov, hCov_eq := hCov_eq, hCov_nn := hCov_nn,
        h := h, hh := hh, hh16 := hh16, hh1 := hh_le1,
        L := L, hL1 := hL1, hL_pos := hL_pos, hL_ge1 := hL_ge1,
        hLinv_pos := inv_pos.mpr hL_pos, hLinv_le1 := inv_le_one_of_one_le₀ hL_ge1,
        z := z, o := o, N := N, hreg := hreg,
        Tz := Budget.duration Ω L (h ^ β) z, hTz_eq := rfl, hTz_pos := hTz_pos,
        hTz_ge := hTz_ge, hTz_ltL := hTz_ltL, hN_le := hN_le, hN1_gt := hN1_gt,
        hsd_z := hsd_z, hnoNear := hnoNear, hnoThin := hnoThin,
        ρ := ρ, hρ := hρ, hρ_pos := by linarith [hρ.1], T := T, hT0 := hT0, hT_le := hT_le,
        hexp_sem := hexp_sem, hL_Ppair := hL_Ppair, hL_pow4 := hL_pow4,
        hD_ratio := hD_ratio, hR_ratio := hR_ratio, hβ_le_Linv := hβ_le_Linv,
        hb_le_u := hb_le_u, hb_le1 := hb_le1, halpha := halpha, hgap := hgap,
        hgrad_k := fun k hk => hG0_eq.symm ▸ hgrad.1 k hk,
        hgrad_loc := fun k hk => hG0_eq.symm ▸ hgrad.2 k hk,
        hδ_pow_core := hδ_pow_core, hδ_pow_sep := hδ_pow_sep }
  by_cases ht0 : 0 ≤ t
  · exact hpos_time t ht0 ((le_abs_self t).trans ht)
  · have hnt : 0 ≤ -t := by linarith
    have hnt_le : -t ≤ Budget.duration Ω L (h ^ β) z := (neg_le_abs t).trans ht
    have hneg : corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t =
        conj (corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) (-t) - corr0 h (ρ • z.2.val) (-t)) := by
      rw [map_sub, ← corr_neg, ← corr0_neg, neg_neg]
    rw [hneg, RCLike.norm_conj]
    exact hpos_time (-t) hnt hnt_le

/-- Unconditional semiclassical packet comparison `PacketComparison hΩ hS β` for EVERY smooth domain `Ω`
in dimension `d ≥ 2`, EVERY pure wall `w ∈ {dirichlet, neumann}`, and EVERY `0 < β < 1/2`! -/
theorem packetComparison_all {Ω : Set (V d)} (hΩ : Domain Ω) {w : Wall} {S : Spectrum d}
    (hS : BasisFor Ω (w.D Ω) 0 S) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    PacketComparison hΩ hS β := by
  cases d with
  | zero => exact absurd hΩ.1 (by omega)
  | succ n => exact packetComparison_succ hΩ hS hβ hβ'

end Weyl.Dyn
