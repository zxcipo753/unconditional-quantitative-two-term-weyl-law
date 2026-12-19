module

public import TwoTermWeylLawLean.SystemDerivations.ModeSplitting
public import TwoTermWeylLawLean.SystemDerivations.FormCoordinates
public import TwoTermWeylLawLean.SystemScaling
public import TwoTermWeylLawLean.Maxwell

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics Module
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate BigOperators Classical

namespace Weyl.SystemDerivations
open Weyl.ShortTime Weyl.Systems Weyl.Windows Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω : Set (V d)}

/-! ## Section 1: Quantitative System `Theorem C` Target Predicates (`main.tex:304–307`) -/

/-- Exact counting function for `modeDims` at cutoff `c` and speed `speed`. -/
def positiveCount {F : Type} (mode : ℝ → F → Prop) (ip : F → F → ℂ)
    (c : Cut) (speed t : ℝ) : ℝ :=
  (sSup (modeDims mode ip c ((t / speed) ^ 2)) : ℕ)

/-- Exact counting function for `dimensions` at cutoff `c` and order `m`. -/
def variationalCount {F : Type} [AddCommGroup F] [Module ℂ F]
    (P : F → Prop) (M Q : F → ℝ) (c : Cut) (m : ℕ) (t : ℝ) : ℝ :=
  (sSup (dimensions P M Q c (t ^ (2 * m))) : ℕ)

/-- **Quantitative `Theorem C` for Hodge forms (`main.tex:304`, eq. `eq:hodge`)**:
For every `0 < β < 1/2`, every `p ≤ d`, every wall `w`, and both cutoffs `c`, both full and
co-closed Hodge remainders satisfy `InfimumBound d _ (dynamicCost Ω β)` (with bounded `modeDims`). -/
def FormsC (Ω : Set (V d)) : Prop :=
  ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (p : ℕ), p ≤ d → ∀ (w : Wall) (c : Cut),
    ((∀ E, BddAbove (modeDims (hodgeMode (p := p) Ω w false) (formPair Ω) c E)) ∧
      InfimumBound d (remainder Ω (positiveCount (hodgeMode (p := p) Ω w false) (formPair Ω) c 1)
        (Nat.choose d p * a d) (w.sign * diffChoose (d - 1) p * b d)) (dynamicCost Ω β)) ∧
    ((∀ E, BddAbove (modeDims (hodgeMode (p := p) Ω w true) (formPair Ω) c E)) ∧
      InfimumBound d (remainder Ω (positiveCount (hodgeMode (p := p) Ω w true) (formPair Ω) c 1)
        (Nat.choose (d - 1) p * a d) (w.sign * diffChoose (d - 2) p * b d)) (dynamicCost Ω β))

/-- **Quantitative `Theorem C` for 3D Maxwell cavities (`main.tex:305`, eq. `eq:maxwell`)**. -/
def MaxwellC : Prop :=
  ∀ (Ω : Set (V 3)), Domain Ω → ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (s : ℝ), 0 < s → ∀ (c : Cut),
    (∀ E, BddAbove (modeDims (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c E)) ∧
    InfimumBound 3 (remainder Ω
      (positiveCount (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c s)
      (1 / (3 * Real.pi ^ 2 * s ^ 3)) 0) (dynamicCost Ω β)

/-- **Quantitative `Theorem C` for mixed isotropic elasticity (`main.tex:305`, eq. `eq:lame`)**. -/
def ElasticC (Ω : Set (V d)) : Prop :=
  ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (w : Wall) (l μ : ℝ), 0 < μ → 0 < d * l + 2 * μ →
    let cs := Real.sqrt μ
    let cp := Real.sqrt (l + 2 * μ)
    ∀ (c : Cut),
      (∀ E, BddAbove (dimensions (mixed Ω w) (velocityMass Ω)
        (fun u => 2 * μ * strain Ω u + l * mass Ω (div u)) c E)) ∧
      InfimumBound d (remainder Ω
        (variationalCount (mixed Ω w) (velocityMass Ω)
          (fun u => 2 * μ * strain Ω u + l * mass Ω (div u)) c 1)
        (a d * (((d : ℝ) - 1) * speedFactor d cs + speedFactor d cp))
        (w.sign * b d * (((d : ℝ) - 3) * speedFactor (d - 1) cs + speedFactor (d - 1) cp)))
        (dynamicCost Ω β)

/-- **Quantitative `Theorem C` for Navier-slip Stokes (`main.tex:305`, eq. `eq:stokes`)**. -/
def StokesC (Ω : Set (V d)) : Prop :=
  ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (μ : ℝ), 0 < μ → ∀ (K : Friction d),
    HermitianTangential Ω K → ∀ (c : Cut),
      (∀ E, BddAbove (dimensions (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
        (velocityMass Ω) (slipEnergy Ω μ K) c E)) ∧
      InfimumBound d (remainder Ω
        (variationalCount (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
          (velocityMass Ω) (slipEnergy Ω μ K) c 1)
        (((d : ℝ) - 1) * a d * speedFactor d (Real.sqrt μ))
        (((d : ℝ) - 3) * b d * speedFactor (d - 1) (Real.sqrt μ)))
        (dynamicCost Ω β)

/-! ## Section 2: Full Hodge conclusion and system comparison interfaces (`main.tex §§5–7`) -/

def FullHodgeDynamicBound (Ω : Set (V d)) : Prop :=
  ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (p : ℕ), p ≤ d → ∀ (w : Wall) (c : Cut),
    (∀ E, BddAbove (modeDims (hodgeMode (p := p) Ω w false) (formPair Ω) c E)) ∧
    InfimumBound d (remainder Ω (positiveCount (hodgeMode (p := p) Ω w false) (formPair Ω) c 1)
      (Nat.choose d p * a d) (w.sign * diffChoose (d - 1) p * b d)) (dynamicCost Ω β)

theorem fullHodge_of_scalar_windows (domain : Domain Ω) (waves : ScalarCollarWaves Ω) :
    FullHodgeDynamicBound Ω :=
  fun _ hβ upper => hodgeCount_of_collar domain waves hβ upper

/-- **Exact Hodge Positive-Eigenspace Orthogonal Splitting (`eq:split`, `main.tex:1056–1082`)**:
Purely exact finite-dimensional eigenspace identity `H_p^ε = C_p^ε + C_{p-1}^ε` (`u = s⁻¹ dδu + s⁻¹ δdu`),
with ZERO asymptotics, ZERO Weyl constants, and ZERO `o(t^(d-1))`! -/
def HodgeExactSplitting (Ω : Set (V d)) : Prop :=
  ∀ (p : ℕ), 0 < p → p < d → ∀ (w : Wall) (c : Cut) (t : ℝ), 0 < t →
    positiveCount (hodgeMode (p := p) Ω w false) (formPair Ω) c 1 t =
    positiveCount (hodgeMode (p := p) Ω w true) (formPair Ω) c 1 t +
    positiveCount (hodgeMode (p := p - 1) Ω w true) (formPair Ω) c 1 t

theorem HodgePairs.splitting (pairs : HodgePairs Ω) : HodgeExactSplitting Ω := by
  intro degree positive inside wall cut freq _
  cases degree with
  | zero => omega
  | succ previous =>
    have identity := pairs.dimensions (degree := previous) inside wall cut (freq ^ 2)
    simpa only [positiveCount, div_one, Nat.add_sub_cancel, Nat.cast_add] using
      congrArg (Nat.cast : ℕ → ℝ) identity

/-- **Hilbert-Space Boundary-Form Realization for Mixed Isotropic Elasticity (`eq:curvature`,
`main.tex:1323–1377`)**:
For each wall `w` and unit-shear Lamé parameter `l` (`0 < d*l + 2`), the split Hodge reference
form `q₀(u) = ‖du‖² + (l+2)‖δu‖²` and physical elastic form `q_el(u) = 2‖e(u)‖² + l‖div u‖²`
have Hilbert-space spectral decompositions on their common `H¹` form domain differing ONLY by
a bounded Hermitian boundary form `|b[x]| ≤ N ‖Q x‖²`, where the trace `Q` satisfies the
multiplicative trace inequality and density bound `SmoothedBoundaryTrace`, and the reference
closed count differs from `branches Ω w l` by the finite harmonic dimension `h₀ : ℕ`.
ZERO asymptotics, ZERO Weyl constants, ZERO `o(t^(d-1))`! -/
structure ElasticBoundaryPerturbation (Ω : Set (V d)) (w : Wall) (l : ℝ) where
  H : Type
  X : Type
  Y : Type
  [instH1 : NormedAddCommGroup H]
  [instH2 : InnerProductSpace ℂ H]
  [instX1 : NormedAddCommGroup X]
  [instX2 : InnerProductSpace ℂ X]
  [instX3 : CompleteSpace X]
  [instY1 : NormedAddCommGroup Y]
  [instY2 : InnerProductSpace ℂ Y]
  [instY3 : CompleteSpace Y]
  J : H →L[ℂ] X
  Q : H →L[ℂ] Y
  A : H →L[ℂ] H
  s : ℕ → ℝ
  r_μ : ℕ → ℝ
  u : ℕ → H
  v : ℕ → H
  C_tr : ℝ
  N_curv : ℝ
  a_sh : ℝ
  h₀ : ℕ
  hCtr : 0 ≤ C_tr
  hNcurv : 0 ≤ N_curv
  hs_top : Tendsto s atTop atTop
  hr_top : Tendsto r_μ atTop atTop
  hDecomp0 : Decomposition J (ContinuousLinearMap.id ℂ H) (fun i => s i + 1) u
  hDecomp1 : Decomposition J A (fun i => r_μ i + a_sh) v
  hA_pos : ∀ x : H, 0 ≤ ⟪x, A x⟫.re
  hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫
  htr : ∀ x : H, ‖Q x‖ ^ 2 ≤ C_tr * ‖x‖ * ‖J x‖
  hen : ∀ x : H, ‖J x‖ = 1 → |⟪x, A x⟫.re - ‖x‖ ^ 2 - (a_sh - 1)| ≤ N_curv * ‖Q x‖ ^ 2
  smoothed : SmoothedBoundaryTrace d s Q u
  reference : ElasticReference Ω w l J h₀
  physical : FormCoordinates (mixed Ω w) (velocityMass Ω)
    (fun field => 2 * strain Ω field + l * mass Ω (div field)) J A a_sh

/-- **Hilbert-Space Boundary-Form Realization for Constant-Friction Navier-Slip Stokes
(`eq:curvature`, `main.tex:1402–1413`)**:
For each constant friction `r : ℝ`, the restricted absolute Hodge form `q_{H,1}^+` on
`slipSpace Ω` (`div u = 0, u_ν = 0`) and `Slip.constantEnergy Ω 1 r` differ by the bounded
Hermitian boundary form `(r I - 2 W)`, with multiplicative trace bound, `SmoothedBoundaryTrace`,
and finite harmonic dimension `h₀`. ZERO asymptotics, ZERO Weyl constants, ZERO `o(t^(d-1))`! -/
structure SlipBoundaryPerturbation (Ω : Set (V d)) (r : ℝ) where
  H : Type
  X : Type
  Y : Type
  [instH1 : NormedAddCommGroup H]
  [instH2 : InnerProductSpace ℂ H]
  [instX1 : NormedAddCommGroup X]
  [instX2 : InnerProductSpace ℂ X]
  [instX3 : CompleteSpace X]
  [instY1 : NormedAddCommGroup Y]
  [instY2 : InnerProductSpace ℂ Y]
  [instY3 : CompleteSpace Y]
  J : H →L[ℂ] X
  Q : H →L[ℂ] Y
  A : H →L[ℂ] H
  s : ℕ → ℝ
  r_μ : ℕ → ℝ
  u : ℕ → H
  v : ℕ → H
  C_tr : ℝ
  N_curv : ℝ
  a_sh : ℝ
  h₀ : ℕ
  hCtr : 0 ≤ C_tr
  hNcurv : 0 ≤ N_curv
  hs_top : Tendsto s atTop atTop
  hr_top : Tendsto r_μ atTop atTop
  hDecomp0 : Decomposition J (ContinuousLinearMap.id ℂ H) (fun i => s i + 1) u
  hDecomp1 : Decomposition J A (fun i => r_μ i + a_sh) v
  hA_pos : ∀ x : H, 0 ≤ ⟪x, A x⟫.re
  hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫
  htr : ∀ x : H, ‖Q x‖ ^ 2 ≤ C_tr * ‖x‖ * ‖J x‖
  hen : ∀ x : H, ‖J x‖ = 1 → |⟪x, A x⟫.re - ‖x‖ ^ 2 - (a_sh - 1)| ≤ N_curv * ‖Q x‖ ^ 2
  smoothed : SmoothedBoundaryTrace d s Q u
  reference : SlipReference Ω J h₀
  physical : FormCoordinates (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω 1 r) J A a_sh

/-- Combined non-asymptotic boundary-form & splitting structure for all systems on `Ω`. -/
def SystemFormPerturbations (Ω : Set (V d)) : Prop :=
  HodgePairs Ω ∧
  (∀ (w : Wall) (l : ℝ), 0 < d * l + 2 → Nonempty (ElasticBoundaryPerturbation Ω w l)) ∧
  (∀ (r : ℝ), Nonempty (SlipBoundaryPerturbation Ω r))

/-! ## Section 3: Internal Derivation of `FormsC` & `FormsB` via Pascal Induction -/

private lemma diffChoose_pascal {d p : ℕ} (hd : 2 ≤ d) (hp0 : 0 < p) (hpd : p < d) :
    diffChoose (d - 1) p - diffChoose (d - 2) (p - 1) = diffChoose (d - 2) p := by
  have hd_eq : d - 1 = (d - 2) + 1 := by omega
  rcases p with _ | k
  · omega
  rcases k with _ | m
  · -- `p = 1`
    unfold diffChoose
    simp only [zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self,
      Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one]
    have h1 : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hd_eq
    linarith
  · -- `p = m + 2`
    unfold diffChoose
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hc1 : Nat.choose (d - 1) (m + 2) = Nat.choose (d - 2) (m + 1) + Nat.choose (d - 2) (m + 2) := by
      rw [hd_eq, Nat.choose_succ_succ]
    have hc2 : Nat.choose (d - 1) (m + 1) = Nat.choose (d - 2) m + Nat.choose (d - 2) (m + 1) := by
      rw [hd_eq, Nat.choose_succ_succ]
    have h1 : (Nat.choose (d - 1) (m + 2) : ℝ) =
        (Nat.choose (d - 2) (m + 1) : ℝ) + (Nat.choose (d - 2) (m + 2) : ℝ) := by exact_mod_cast hc1
    have h2 : (Nat.choose (d - 1) (m + 1) : ℝ) =
        (Nat.choose (d - 2) m : ℝ) + (Nat.choose (d - 2) (m + 1) : ℝ) := by exact_mod_cast hc2
    linarith

private lemma choose_pascal {d p : ℕ} (hd : 1 ≤ d) (hp0 : 0 < p) :
    (Nat.choose d p : ℝ) - (Nat.choose (d - 1) (p - 1) : ℝ) = (Nat.choose (d - 1) p : ℝ) := by
  have hd_eq : d = (d - 1) + 1 := by omega
  rcases p with _ | k
  · omega
  have hc : Nat.choose d (k + 1) = Nat.choose (d - 1) k + Nat.choose (d - 1) (k + 1) := by
    conv_lhs => rw [hd_eq, Nat.choose_succ_succ]
  have h1 : (Nat.choose d (k + 1) : ℝ) = (Nat.choose (d - 1) k : ℝ) + (Nat.choose (d - 1) (k + 1) : ℝ) := by
    exact_mod_cast hc
  simp only [Nat.add_sub_cancel]; linarith

/-- **Internal Derivation of `FormsC Ω` (`main.tex:1076–1098, 304`)**:
Derives quantitative `Theorem C` for ALL degrees `p ≤ d`, BOTH full & co-closed Hodge Laplacians,
BOTH walls `w`, BOTH cutoffs `c`, and ALL `0 < β < 1/2` by strong induction on `p` from
`FullHodgeDynamicBound Ω` + `HodgeExactSplitting Ω` (ZERO `TheoremA`!). -/
theorem formsC_of_full_and_splitting (hΩ : Domain Ω)
    (hfull : FullHodgeDynamicBound Ω) (hsplit : HodgeExactSplitting Ω) :
    FormsC Ω := by
  intro β hβ hβ' p hp w c
  have finite (energy : ℝ) :
      BddAbove (modeDims (hodgeMode (p := p) Ω w true) (formPair Ω) c energy) := by
    refine BddAbove.mono ?_ ((hfull β hβ hβ' p hp w c).1 energy)
    rintro size ⟨forms, values, modes, orth⟩
    refine ⟨forms, values, fun index => ?_, orth⟩
    obtain ⟨positive, inside, smooth, equation, wall⟩ := modes index
    exact ⟨positive, inside, smooth, fun pos member =>
      ⟨(equation pos member).1, fun impossible => by cases impossible⟩, wall⟩
  refine ⟨hfull β hβ hβ' p hp w c, finite, ?_⟩
  rcases hp.eq_or_lt with rfl | hp_lt
  · -- Top degree `p = d`: co-closed count is identically `0` (`TopForms.top_dim`)!
    have hd1 : 1 ≤ p := le_trans (by decide) hΩ.1
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    have hzero_cnt : ∀ t : ℝ, positiveCount (hodgeMode (p := n + 1) Ω w true) (formPair Ω) c 1 t = 0 := fun t => by
      unfold positiveCount
      rw [div_one, Hodge.top_dim hΩ.2.2.1 w c (t ^ 2)]
      simp
    have hchoose0 : Nat.choose (n + 1 - 1) (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hdiff0 : diffChoose (n + 1 - 2) (n + 1) = 0 := by
      unfold diffChoose
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hn1 : 1 ≤ n := by have := hΩ.1; omega
      have h1 : n + 1 - 2 = n - 1 := by omega
      rw [h1, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1),
        Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
      simp
    refine infimumBound_of_bigO_inv_log ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
    have hrem0 : remainder Ω (positiveCount (hodgeMode (p := n + 1) Ω w true) (formPair Ω) c 1)
        (Nat.choose (n + 1 - 1) (n + 1) * a (n + 1)) (w.sign * diffChoose (n + 1 - 2) (n + 1) * b (n + 1)) t = 0 := by
      unfold remainder; rw [hzero_cnt t, hchoose0, hdiff0]; simp
    rw [hrem0, abs_zero]
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
    have hlog_pos : 0 < Real.log t := by
      have := Real.log_le_log (Real.exp_pos 1) ht; rw [Real.log_exp] at this; linarith
    positivity
  · -- Induction on `p < d` using `C_0 = H_0` and `C_p = H_p - C_{p-1}` (`eq:split`)!
    clear finite
    induction p with
    | zero =>
      have h0 := (hfull β hβ hβ' 0 (Nat.zero_le _) w c).2
      have hmode_eq : hodgeMode (p := 0) Ω w true = hodgeMode (p := 0) Ω w false := by
        funext s u; simp [hodgeMode, coclosedAt]
      have hrem_eq : remainder Ω (positiveCount (hodgeMode (p := 0) Ω w true) (formPair Ω) c 1)
          (Nat.choose (d - 1) 0 * a d) (w.sign * diffChoose (d - 2) 0 * b d) =
          remainder Ω (positiveCount (hodgeMode (p := 0) Ω w false) (formPair Ω) c 1)
          (Nat.choose d 0 * a d) (w.sign * diffChoose (d - 1) 0 * b d) := by
        funext t
        simp only [remainder, positiveCount, hmode_eq, Nat.choose_zero_right, diffChoose, ↓reduceIte]
      rwa [hrem_eq]
    | succ k ih =>
      have hk_lt : k < d := by omega
      have hprev := ih (Nat.le_of_lt hk_lt) hk_lt
      have hcurr := (hfull β hβ hβ' (k + 1) (Nat.le_of_lt hp_lt) w c).2
      have hdiff := infimumBound_sub hcurr hprev
      refine infimumBound_of_eventually_eq hdiff ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsp := hsplit (k + 1) (Nat.succ_pos k) hp_lt w c t ht
      have hch := choose_pascal (le_trans (by decide) hΩ.1) (show 0 < k + 1 by omega)
      have hdc := diffChoose_pascal hΩ.1 (show 0 < k + 1 by omega) hp_lt
      rw [Nat.add_sub_cancel] at hsp hch hdc
      unfold remainder
      have hcnt : positiveCount (hodgeMode (p := k + 1) Ω w true) (formPair Ω) c 1 t =
          positiveCount (hodgeMode (p := k + 1) Ω w false) (formPair Ω) c 1 t -
          positiveCount (hodgeMode (p := k) Ω w true) (formPair Ω) c 1 t := by linarith
      rw [hcnt, ← hch, ← hdc]
      ring

/-- **Internal Derivation of `FormsB Ω`** from `TheoremA` + `FormsC Ω` (NO `FormCopies`!). -/
theorem formsB_of_A_and_formsC (hA : TheoremA) (hΩ : Domain Ω) (hC : FormsC Ω) :
    FormsB Ω := by
  intro p hp w
  constructor
  · intro c
    obtain ⟨hb, hIB⟩ := (hC (1 / 4) (by norm_num) (by norm_num) p hp w c).1
    exact ⟨hb, law_of_A_and_infimumBound hA hΩ hIB⟩
  · intro c
    obtain ⟨hb, hIB⟩ := (hC (1 / 4) (by norm_num) (by norm_num) p hp w c).2
    exact ⟨hb, law_of_A_and_infimumBound hA hΩ hIB⟩

/-! ## Section 4: Internal Derivation of `MaxwellC` & `MaxwellB` from `FormsC` -/

/-- **Internal Derivation of `MaxwellC`** directly from `FormsC` + `Electric.mode_dimensions`
+ `infimumBound_rescale_law` + `maxwell_coefficients` (ZERO extra inputs, ZERO `TheoremA`!). -/
theorem maxwellC_of_formsC (hF : ∀ (Ω : Set (V 3)), Domain Ω → FormsC Ω) :
    MaxwellC := by
  intro Ω hΩ β hβ hβ' s hs c
  have h1 := hF Ω hΩ
  have hbdd : ∀ E, BddAbove (modeDims (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c E) := fun E => by
    have hip : (fun u v : Electrical => ∑ i, pair Ω (u i) (v i)) = Electric.ip Ω := rfl
    rw [hip, Electric.mode_dimensions]
    exact (h1 (1 / 4) (by norm_num) (by norm_num) 1 (by decide) .dirichlet c).2.1 E
  refine ⟨hbdd, ?_⟩
  have hres := infimumBound_rescale_law hΩ hs
    (fun β' h1' h2' => (h1 β' h1' h2' 1 (by decide) .dirichlet c).2.2) hβ hβ'
  refine infimumBound_of_eventually_eq hres (Eventually.of_forall fun t => ?_)
  have hip : (fun u v : Electrical => ∑ i, pair Ω (u i) (v i)) = Electric.ip Ω := rfl
  have hcnt : positiveCount (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c s t =
      positiveCount (hodgeMode (p := 1) Ω .dirichlet true) (formPair Ω) c 1 (t / s) := by
    unfold positiveCount
    rw [div_one, hip, Electric.mode_dimensions]
  have hm1 := (maxwell_coefficients s hs).1
  have hm2 := (maxwell_coefficients s hs).2
  unfold remainder speedFactor
  rw [hcnt, show ↑(Nat.choose (3 - 1) 1) * a 3 * (1 / s ^ 3) = ↑(Nat.choose (3 - 1) 1) * a 3 / s ^ 3 by ring,
    hm1, hm2, zero_mul]
  ring

/-- **Internal Derivation of `MaxwellB`** directly from `FormsB` (via `Maxwell.maxwell_from_forms`). -/
theorem maxwellB_of_A_and_formsC (hA : TheoremA) (hF : ∀ (Ω : Set (V 3)), Domain Ω → FormsC Ω) :
    MaxwellB :=
  maxwell_from_forms fun Ω hΩ => formsB_of_A_and_formsC hA hΩ (hF Ω hΩ)

/-! ## Section 5: Internal Derivation of `ElasticC` & `ElasticB` via Lemma `thm:perturb` -/

/-- Quantitative `Theorem C` for the split Hodge reference `branches Ω w l` (`main.tex:1334`). -/
theorem branches_infimumBound (hΩ : Domain Ω) (hF : FormsC Ω) (w : Wall) {l : ℝ}
    (hl : 0 < d * l + 2) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    InfimumBound d (remainder Ω (branches Ω w l)
      (a d * (((d : ℝ) - 1) + speedFactor d (Real.sqrt (l + 2))))
      (w.sign * b d * (((d : ℝ) - 3) + speedFactor (d - 1) (Real.sqrt (l + 2)))))
      (dynamicCost Ω β) := by
  have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hΩ.1
  have hc : 0 < Real.sqrt (l + 2) := Real.sqrt_pos.mpr (by nlinarith)
  have htr : InfimumBound d (remainder Ω (transverse Ω w) (((d : ℝ) - 1) * a d)
      (w.sign * ((d : ℝ) - 3) * b d)) (dynamicCost Ω β) := by
    have h := (hF β hβ hβ' 1 (by have := hΩ.1; omega) w .closed).2.2
    refine infimumBound_of_eventually_eq h (Eventually.of_forall fun t => ?_)
    have hch : (Nat.choose (d - 1) 1 : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.choose_one_right, Nat.cast_sub (by have := hΩ.1; omega), Nat.cast_one]
    have hdc : diffChoose (d - 2) 1 = (d : ℝ) - 3 := by
      unfold diffChoose
      simp only [one_ne_zero, ↓reduceIte, Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
      have h2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hΩ.1]; norm_num
      linarith
    unfold remainder transverse formCount positiveCount
    rw [div_one, hch, hdc]
  have hlo : InfimumBound d (remainder Ω (fun t => longitudinal Ω w (t / Real.sqrt (l + 2)))
      (a d * speedFactor d (Real.sqrt (l + 2)))
      (w.sign * b d * speedFactor (d - 1) (Real.sqrt (l + 2)))) (dynamicCost Ω β) := by
    refine infimumBound_rescale_law hΩ hc (fun β' h1' h2' => ?_) hβ hβ'
    have h := (hF β' h1' h2' 0 (Nat.zero_le _) w .closed).1.2
    refine infimumBound_of_eventually_eq h (Eventually.of_forall fun t => ?_)
    unfold remainder longitudinal formCount positiveCount
    simp only [div_one, Nat.choose_zero_right, Nat.cast_one, one_mul, diffChoose, ↓reduceIte]
    ring
  have hsum := infimumBound_add htr hlo
  refine infimumBound_of_eventually_eq hsum (Eventually.of_forall fun t => ?_)
  unfold remainder branches
  ring

/-- **Internal Derivation of `ElasticC Ω` (`main.tex:1310–1378, 305`)**:
Derives quantitative `Theorem C` for ALL walls `w`, ALL `μ > 0`, ALL `d*l + 2*μ > 0`, BOTH
cutoffs `c`, and ALL `0 < β < 1/2` via `abstract_boundary_bracket` + `infimumBound_of_bracket`
+ `SystemScaling.dimensions_scale` + `infimumBound_rescale_law` (ZERO `ElasticCopies`, ZERO `TheoremA`!). -/
theorem elasticC_of_formsC_and_perturb (hΩ : Domain Ω) (hF : FormsC Ω)
    (hEl : ∀ (w : Wall) (l : ℝ), 0 < d * l + 2 → Nonempty (ElasticBoundaryPerturbation Ω w l)) :
    ElasticC Ω := by
  -- First prove the unit-shear (`μ = 1`) quantitative bound for every `w`, `l`, `c`, `β`
  have hunit : ∀ (w : Wall) (l : ℝ), 0 < d * l + 2 → ∀ (c : Cut) (β : ℝ), 0 < β → β < 1 / 2 →
      InfimumBound d (remainder Ω
        (variationalCount (mixed Ω w) (velocityMass Ω)
          (fun u => 2 * strain Ω u + l * mass Ω (div u)) c 1)
        (a d * (((d : ℝ) - 1) + speedFactor d (Real.sqrt (l + 2))))
        (w.sign * b d * (((d : ℝ) - 3) + speedFactor (d - 1) (Real.sqrt (l + 2)))))
        (dynamicCost Ω β) := fun w l hl c β hβ hβ' => by
    obtain ⟨E⟩ := hEl w l hl
    let _ := E.instH1; let _ := E.instH2
    let _ := E.instX1; let _ := E.instX2; let _ := E.instX3
    let _ := E.instY1; let _ := E.instY2; let _ := E.instY3
    obtain ⟨B, hB0, hbr⟩ := abstract_boundary_bracket E.hCtr E.hNcurv E.hs_top E.hr_top
      E.hDecomp0 E.hDecomp1 E.hA_pos E.hA_symm E.htr E.hen E.smoothed.unit
    have hbr_c : ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 →
        r * t * (count E.r_μ c 1 r - count E.s .closed 1 (r + t)) ≤ B * r ^ (d - 1) ∧
        r * t * (count E.s .closed 1 (r - t) - count E.r_μ c 1 r) ≤ B * r ^ (d - 1) :=
      hbr.mono fun r hr t ht ht1 => hr t ht ht1 c
    have hRef_IB : ∀ β' : ℝ, 0 < β' → β' < 1 / 2 →
        InfimumBound d (remainder Ω (count E.s .closed 1)
          (a d * (((d : ℝ) - 1) + speedFactor d (Real.sqrt (l + 2))))
          (w.sign * b d * (((d : ℝ) - 3) + speedFactor (d - 1) (Real.sqrt (l + 2)))))
          (dynamicCost Ω β') := fun β' h1' h2' => by
      have hbr_ib := branches_infimumBound hΩ hF w hl h1' h2'
      have hconst_ib : InfimumBound d (fun _ => (E.h₀ : ℝ)) (dynamicCost Ω β') := by
        refine infimumBound_of_bigO_inv_log ⟨(E.h₀ : ℝ) + 1, by positivity, ?_⟩
        filter_upwards [eventually_ge_atTop (Real.exp 2)] with r hr
        have hr1 : 1 ≤ r := le_trans (Real.one_le_exp (by norm_num)) hr
        have hlog_le_r : Real.log r ≤ r := by
          have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (Real.exp_pos 2) hr); linarith
        have hlogp : 0 < Real.log r := by
          have := Real.log_le_log (Real.exp_pos 2) hr; rw [Real.log_exp] at this; linarith
        have hr_le_pow : r ≤ r ^ (d - 1) := by
          have hd1 : 1 ≤ d - 1 := by have := hΩ.1; omega
          exact le_self_pow₀ hr1 (by omega)
        rw [abs_of_nonneg (Nat.cast_nonneg E.h₀), le_div_iff₀ hlogp]
        have h1 : (E.h₀ : ℝ) * Real.log r ≤ ((E.h₀ : ℝ) + 1) * r := by
          have : (E.h₀ : ℝ) ≤ (E.h₀ : ℝ) + 1 := by linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) E.h₀]
        exact h1.trans (mul_le_mul_of_nonneg_left hr_le_pow (by positivity))
      have hsum := infimumBound_add hbr_ib hconst_ib
      refine infimumBound_of_eventually_eq hsum ?_
      refine Eventually.of_forall fun r => ?_
      have hd : (2 : ℝ) ≤ d := by exact_mod_cast hΩ.1
      have positive : 0 < l + 2 := by nlinarith
      unfold remainder
      rw [E.reference.count_eq E.hs_top E.hDecomp0 positive r]
      ring
    have hR_IB := infimumBound_of_bracket hΩ hB0 hbr_c hRef_IB hβ hβ'
    refine infimumBound_of_eventually_eq hR_IB ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [remainder, E.physical.count_eq E.hr_top E.hDecomp1 E.hA_pos E.hA_symm c r,
      FullSpec.variationalCount, variationalCount]
  -- Rescale from `μ = 1` to arbitrary `μ > 0` via `SystemScaling.dimensions_scale`!
  intro β hβ hβ' w l μ hμ hl
  dsimp only
  intro c
  have hbdd : ∀ E, BddAbove (dimensions (mixed Ω w) (velocityMass Ω)
      (fun u => 2 * μ * strain Ω u + l * mass Ω (div u)) c E) :=
    (Strain.elasticity hΩ w hμ hl).1 c
  refine ⟨hbdd, ?_⟩
  have hlt : 0 < d * (l / μ) + 2 := by
    have hh := div_pos hl hμ
    rw [add_div, mul_div_cancel_right₀ _ hμ.ne', mul_div_assoc] at hh
    exact hh
  have hres := infimumBound_rescale_law hΩ (Real.sqrt_pos.mpr hμ)
    (fun β' h1' h2' => hunit w (l / μ) hlt c β' h1' h2') hβ hβ'
  refine infimumBound_of_eventually_eq hres (Eventually.of_forall fun t => ?_)
  have he : ∀ u : VectorField d, 2 * μ * strain Ω u + l * mass Ω (div u) =
      μ * (2 * strain Ω u + l / μ * mass Ω (div u)) := fun u => by field_simp
  have hcnt : variationalCount (mixed Ω w) (velocityMass Ω)
      (fun u => 2 * μ * strain Ω u + l * mass Ω (div u)) c 1 t =
      variationalCount (mixed Ω w) (velocityMass Ω)
        (fun u => 2 * strain Ω u + l / μ * mass Ω (div u)) c 1 (t / Real.sqrt μ) := by
    unfold variationalCount
    rw [Systems.dimensions_scale hμ he, mul_one, div_pow, Real.sq_sqrt hμ.le]
  have hf1 := Systems.elastic_factor (l := l) hμ d (a d) ((d : ℝ) - 1)
  have hf2 := Systems.elastic_factor (l := l) hμ (d - 1) (w.sign * b d) ((d : ℝ) - 3)
  unfold remainder
  rw [hcnt]
  simp only [speedFactor] at hf1 hf2 ⊢
  rw [show a d * ((↑d - 1) + 1 / √(l / μ + 2) ^ d) * (1 / √μ ^ d) =
        a d * ((↑d - 1) + 1 / √(l / μ + 2) ^ d) / √μ ^ d by ring, hf1,
    show w.sign * b d * ((↑d - 3) + 1 / √(l / μ + 2) ^ (d - 1)) * (1 / √μ ^ (d - 1)) =
        w.sign * b d * ((↑d - 3) + 1 / √(l / μ + 2) ^ (d - 1)) / √μ ^ (d - 1) by ring, hf2]

/-- **Internal Derivation of `ElasticB Ω`** from `TheoremA` + `ElasticC Ω` (NO `ElasticCopies`!). -/
theorem elasticB_of_A_and_elasticC (hA : TheoremA) (hΩ : Domain Ω) (hE : ElasticC Ω) :
    ElasticB Ω := by
  intro w l μ hμ hl
  dsimp only
  intro c
  obtain ⟨hb, hIB⟩ := hE (1 / 4) (by norm_num) (by norm_num) w l μ hμ hl c
  exact ⟨hb, law_of_A_and_infimumBound hA hΩ hIB⟩

/-! ## Section 6: Internal Derivation of `StokesC` & `StokesB` via Lemma `thm:perturb` & Sandwich -/

/-- **Internal Derivation of `StokesC Ω` (`main.tex:1382–1413, 305`)**:
Derives quantitative `Theorem C` for ALL `μ > 0`, ALL `HermitianTangential Ω K`, BOTH cutoffs `c`,
and ALL `0 < β < 1/2` via `abstract_boundary_bracket` + `infimumBound_of_bracket` +
`FrictionBounds.slip_bounds` + `infimumBound_of_sandwich` + `infimumBound_rescale_law`
(ZERO `SlipCopies`, ZERO `TheoremA`!). -/
theorem stokesC_of_formsC_and_perturb (hΩ : Domain Ω) (hF : FormsC Ω)
    (hSl : ∀ r : ℝ, Nonempty (SlipBoundaryPerturbation Ω r)) :
    StokesC Ω := by
  -- First prove unit-viscosity (`μ = 1`) constant-friction quantitative bound for every `r`, `c`, `β`
  have hconst_unit : ∀ (r : ℝ) (c : Cut) (β : ℝ), 0 < β → β < 1 / 2 →
      InfimumBound d (remainder Ω
        (variationalCount (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω 1 r) c 1)
        (((d : ℝ) - 1) * a d) (((d : ℝ) - 3) * b d)) (dynamicCost Ω β) := fun r c β hβ hβ' => by
    obtain ⟨S⟩ := hSl r
    let _ := S.instH1; let _ := S.instH2
    let _ := S.instX1; let _ := S.instX2; let _ := S.instX3
    let _ := S.instY1; let _ := S.instY2; let _ := S.instY3
    obtain ⟨B, hB0, hbr⟩ := abstract_boundary_bracket S.hCtr S.hNcurv S.hs_top S.hr_top
      S.hDecomp0 S.hDecomp1 S.hA_pos S.hA_symm S.htr S.hen S.smoothed.unit
    have hbr_c : ∀ᶠ ρ : ℝ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ρ * t * (count S.r_μ c 1 ρ - count S.s .closed 1 (ρ + t)) ≤ B * ρ ^ (d - 1) ∧
        ρ * t * (count S.s .closed 1 (ρ - t) - count S.r_μ c 1 ρ) ≤ B * ρ ^ (d - 1) :=
      hbr.mono fun ρ hρ t ht ht1 => hρ t ht ht1 c
    have hRef_IB : ∀ β' : ℝ, 0 < β' → β' < 1 / 2 →
        InfimumBound d (remainder Ω (count S.s .closed 1)
          (((d : ℝ) - 1) * a d) (((d : ℝ) - 3) * b d)) (dynamicCost Ω β') := fun β' h1' h2' => by
      have htr : InfimumBound d (remainder Ω (transverse Ω .neumann)
          (((d : ℝ) - 1) * a d) (((d : ℝ) - 3) * b d)) (dynamicCost Ω β') := by
        have h := (hF β' h1' h2' 1 (by have := hΩ.1; omega) .neumann .closed).2.2
        refine infimumBound_of_eventually_eq h (Eventually.of_forall fun t => ?_)
        have hch : (Nat.choose (d - 1) 1 : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.choose_one_right, Nat.cast_sub (by have := hΩ.1; omega), Nat.cast_one]
        have hdc : diffChoose (d - 2) 1 = (d : ℝ) - 3 := by
          unfold diffChoose
          simp only [one_ne_zero, ↓reduceIte, Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
          have h2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hΩ.1]; norm_num
          linarith
        unfold remainder transverse formCount positiveCount
        simp only [div_one, Wall.sign, one_mul, hch, hdc]
      have hconst_ib : InfimumBound d (fun _ => (S.h₀ : ℝ)) (dynamicCost Ω β') := by
        refine infimumBound_of_bigO_inv_log ⟨(S.h₀ : ℝ) + 1, by positivity, ?_⟩
        filter_upwards [eventually_ge_atTop (Real.exp 2)] with ρ hρ
        have hρ1 : 1 ≤ ρ := le_trans (Real.one_le_exp (by norm_num)) hρ
        have hlog_le : Real.log ρ ≤ ρ := by
          have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (Real.exp_pos 2) hρ); linarith
        have hlogp : 0 < Real.log ρ := by
          have := Real.log_le_log (Real.exp_pos 2) hρ; rw [Real.log_exp] at this; linarith
        have hρ_le_pow : ρ ≤ ρ ^ (d - 1) := by
          have hd1 : 1 ≤ d - 1 := by have := hΩ.1; omega
          exact le_self_pow₀ hρ1 (by omega)
        rw [abs_of_nonneg (Nat.cast_nonneg S.h₀), le_div_iff₀ hlogp]
        have h1 : (S.h₀ : ℝ) * Real.log ρ ≤ ((S.h₀ : ℝ) + 1) * ρ := by
          have : (S.h₀ : ℝ) ≤ (S.h₀ : ℝ) + 1 := by linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) S.h₀]
        exact h1.trans (mul_le_mul_of_nonneg_left hρ_le_pow (by positivity))
      have hsum := infimumBound_add htr hconst_ib
      refine infimumBound_of_eventually_eq hsum ?_
      refine Eventually.of_forall fun ρ => ?_
      unfold remainder
      rw [S.reference.count_eq S.hs_top S.hDecomp0 ρ]
      ring
    have hR_IB := infimumBound_of_bracket hΩ hB0 hbr_c hRef_IB hβ hβ'
    refine infimumBound_of_eventually_eq hR_IB ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    simp only [remainder, S.physical.count_eq S.hr_top S.hDecomp1 S.hA_pos S.hA_symm c ρ,
      FullSpec.variationalCount, variationalCount]
  -- Now rescale to general `μ > 0` and sandwich arbitrary `HermitianTangential Ω K` between `-C` and `+C`!
  intro β hβ hβ' μ hμ K hK c
  obtain ⟨C, _, hc⟩ := Slip.slip_bounds hK μ
  have hconst_μ : ∀ (r : ℝ),
      (∀ E, BddAbove (dimensions (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω μ r) c E)) ∧
      InfimumBound d (remainder Ω
        (variationalCount (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω μ r) c 1)
        (((d : ℝ) - 1) * a d * speedFactor d (Real.sqrt μ))
        (((d : ℝ) - 3) * b d * speedFactor (d - 1) (Real.sqrt μ))) (dynamicCost Ω β) := fun r => by
    refine ⟨(Strain.slip hΩ hμ r).1 c, ?_⟩
    have hres := infimumBound_rescale_law hΩ (Real.sqrt_pos.mpr hμ)
      (fun β' h1' h2' => hconst_unit (r / μ) c β' h1' h2') hβ hβ'
    refine infimumBound_of_eventually_eq hres (Eventually.of_forall fun t => ?_)
    have hq : ∀ u : VectorField d, Slip.constantEnergy Ω μ r u = μ * Slip.constantEnergy Ω 1 (r / μ) u := fun u => by
      unfold Slip.constantEnergy; field_simp
    have hcnt : variationalCount (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω μ r) c 1 t =
        variationalCount (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω 1 (r / μ)) c 1 (t / Real.sqrt μ) := by
      unfold variationalCount
      rw [Systems.dimensions_scale hμ hq, mul_one, div_pow, Real.sq_sqrt hμ.le]
    unfold remainder; rw [hcnt]
  have hlo := hconst_μ C
  have hhi := hconst_μ (-C)
  have hsub_lo : ∀ E, dimensions (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω μ C) c E ⊆
      dimensions (slipSpace Ω) (velocityMass Ω) (slipEnergy Ω μ K) c E := fun E =>
    dimensions_antitone (fun u hu => (hc u hu.1).2) c E
  have hsub_hi : ∀ E, dimensions (slipSpace Ω) (velocityMass Ω) (slipEnergy Ω μ K) c E ⊆
      dimensions (slipSpace Ω) (velocityMass Ω) (Slip.constantEnergy Ω μ (-C)) c E := fun E =>
    dimensions_antitone (fun u hu => (hc u hu.1).1) c E
  have hbdd_K : ∀ E, BddAbove (dimensions (slipSpace Ω) (velocityMass Ω) (slipEnergy Ω μ K) c E) :=
    fun E => (hhi.1 E).mono (hsub_hi E)
  refine ⟨hbdd_K, infimumBound_of_sandwich hlo.2 hhi.2 (Eventually.of_forall fun t => ?_)⟩
  exact ⟨Nat.cast_le.mpr (csSup_le_csSup' (hbdd_K _) (hsub_lo _)),
    Nat.cast_le.mpr (csSup_le_csSup' (hhi.1 _) (hsub_hi _))⟩

/-- **Internal Derivation of `StokesB Ω`** from `TheoremA` + `StokesC Ω` (NO `SlipCopies`!). -/
theorem stokesB_of_A_and_stokesC (hA : TheoremA) (hΩ : Domain Ω) (hSt : StokesC Ω) :
    StokesB Ω := by
  intro μ hμ K hK c
  obtain ⟨hb, hIB⟩ := hSt (1 / 4) (by norm_num) (by norm_num) μ hμ K hK c
  exact ⟨hb, law_of_A_and_infimumBound hA hΩ hIB⟩

end Weyl.SystemDerivations
