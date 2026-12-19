module

public import TwoTermWeylLawLean.Upgrade58.AlgebraicWalls
public import TwoTermWeylLawLean.Eikonal
public import TwoTermWeylLawLean.ContactGerm
public import TwoTermWeylLawLean.JetCalculus

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace Weyl.Upgrade58

variable {d q : ℕ} {H ε : ℝ} {Ω : Set (V d)} {z : State d}

def wallValue (G : MvPolynomial (Fin d) ℝ) (y : V d) :=
  MvPolynomial.eval (fun i => y i) G

/-- A polynomial vanishing on the boundary has a normal gradient at every
boundary point. Singular points are included with multiplier zero. -/
theorem wall_normal {G : MvPolynomial (Fin d) ℝ} (hΩ : Domain Ω)
    (hw : ∀ y ∈ frontier Ω, wallValue G y = 0) {y : V d} (hy : y ∈ frontier Ω) :
    ∃ r : ℝ, gradient (wallValue G) y = r • normal Ω y := by
  have hg : Jet.poly G.totalDegree (wallValue G) := ⟨G,le_rfl,fun _ => rfl⟩
  have hmin : IsLocalExtrOn (wallValue G) {x | sd Ω x = sd Ω y} y := by
    left
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h' : x ∈ frontier Ω := Jet.frontier_of_sd hΩ (Eq.trans hx (sd_boundary hy))
    exact le_of_eq ((hw y hy).trans (hw x h').symm)
  obtain ⟨a,b,hab,he⟩ := hmin.exists_multipliers_of_hasStrictFDerivAt_1d
    ((hΩ.2.2.2.2 y hy).hasStrictFDerivAt_fderiv (by simp))
    (hg.smooth.contDiffAt.hasStrictFDerivAt_fderiv (by simp))
  have h (v : V d) : b * ⟪gradient (wallValue G) y,v⟫ = a * ⟪normal Ω y,v⟫ := by
    rw [normal,inner_neg_left,inner_gradient_left,inner_gradient_left]
    have h' := DFunLike.congr_fun he v
    change a * fderiv ℝ (sd Ω) y v + b * fderiv ℝ (wallValue G) y v = 0 at h'
    linarith
  have hb : b ≠ 0 := by
    intro hb
    have h' := h (normal Ω y)
    rw [hb,zero_mul,normal_self hΩ hy,mul_one] at h'
    exact hab (Prod.ext h'.symm hb)
  refine ⟨a / b,ext_inner_right ℝ fun v => ?_⟩
  rw [real_inner_smul_left,div_mul_eq_mul_div,eq_div_iff hb,mul_comm,h]

/-- The equations in §15.7 in state space, before removing a direction
coordinate. Only the first q+1 flights occur in the test. -/
def pathBox (G : MvPolynomial (Fin d) ℝ) (q : ℕ) (H ε : ℝ) (oriented : Bool) :
    Set (State d) :=
  {z | ∃ (P u : ℕ → V d) (t : ℕ → ℝ), P 0 = z.1 ∧ u 0 = z.2.val ∧
    (∀ i ≤ q, P (i+1) = P i + t i • u i ∧ ‖u i‖ = 1 ∧ t i ∈ Icc H⁻¹ H) ∧
    (∀ i ≤ q+1, ∀ j, |P i j| ≤ H) ∧
    (∀ i < q, let y := P (i+1)
              let N := gradient (wallValue G) y
              wallValue G y = 0 ∧ H⁻¹ ≤ |⟪u i,N⟫| ∧
                ‖N‖^2 • (u (i+1) - u i) = (-2 * ⟪u i,N⟫) • N) ∧
    ‖P (q+1) - P 0‖^2 + (if oriented then ‖u q - u 0‖^2 else 0) ≤ ε^2}

theorem exact_path_action {G : MvPolynomial (Fin d) ℝ} (hH : 0 < H)
    (hz : z ∈ pathBox G q H 0 true) :
    ∃ (P u : ℕ → V d), P 0 = z.1 ∧ u 0 = z.2.val ∧
      P (q+1) = P 0 ∧ u q = u 0 ∧
      0 < ∑ i ∈ Finset.range q, ⟪u i - u (i+1), P (i+1)⟫ := by
  obtain ⟨P,u,t,hp,hu,hf,_,_,he⟩ := hz
  simp only [ite_true, zero_pow (by decide : 2 ≠ 0)] at he
  have hx : P (q+1) = P 0 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u q - u 0‖]))
  have hv : u q = u 0 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P (q+1) - P 0‖]))
  exact ⟨P,u,hp,hu,hx,hv,positive_action (t := t) (fun i hi => (hf i hi).1)
    (fun i hi => (hf i hi).2.1) (fun i hi => (inv_pos.mpr hH).trans_le (hf i hi).2.2.1) hx hv⟩

/-- Only the normal line matters in the cleared reflection equation.
The multiplier may have either sign. -/
theorem scaled_reflection {n v : V d} (hn : ‖n‖ = 1) (r : ℝ) :
    ‖r • n‖^2 • (reflect n v - v) = (-2 * ⟪v,r • n⟫) • (r • n) := by
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right, reflect]
  module

def segmentTime (o : Orbit d) (q : ℕ) (s : ℝ) (i : ℕ) :=
  (if i = q then s else o.t (i+1)) - (if i = 0 then 0 else o.t i)

def vertex (o : Orbit d) (z : State d) (q : ℕ) (s : ℝ) (i : ℕ) :=
  if i = 0 then z.1 else if i = q+1 then o.atFlight q s else o.y i

theorem orbit_in_box_for (oriented : Bool) {G : MvPolynomial (Fin d) ℝ} {o : Orbit d} {s : ℝ}
    (hΩ : Domain Ω) (ho : Regular Ω z o) (hq : 1 ≤ q) (he : ‖o.atFlight q s - z.1‖ +
      (if oriented then ‖o.u q - z.2.val‖ else 0) ≤ ε)
    (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (ht : ∀ i ≤ q, segmentTime o q s i ∈ Icc H⁻¹ H)
    (hp : ∀ i ≤ q+1, ∀ j, |vertex o z q s i j| ≤ H)
    (hn : ∀ i : ℕ, i < q →
      H⁻¹ ≤ |⟪o.u i,gradient (wallValue G) (o.y (i+1))⟫|) :
    z ∈ pathBox G q H ε oriented := by
  have hi (i : ℕ) (h : i < q) : vertex o z q s (i+1) = o.y (i+1) := by
    simp [vertex,show i ≠ q by omega]
  refine ⟨vertex o z q s,fun i => o.u i,segmentTime o q s,by simp [vertex],
    by simpa using ho.2.2.2.2.1,fun i h => ⟨?_,ho.speed _,ht i h⟩,hp,?_,?_⟩
  · by_cases h0 : i = 0
    · subst i
      rw [hi 0 hq, ← ho.endpt, Int.natCast_zero, ho.initialLine]
      simp [vertex,segmentTime,Ne.symm (Nat.ne_of_gt hq),ho.2.2.2.2.1]
    rcases h.eq_or_lt with rfl|hlt
    · simp [vertex,segmentTime,h0,Orbit.atFlight]
    · rw [hi i hlt, ← ho.endpt]
      simp [vertex,segmentTime,h0,hlt.ne,show i ≠ q+1 by omega,Orbit.atFlight]
  · intro i h
    dsimp only
    rw [hi i h]
    obtain ⟨r,hr⟩ := wall_normal hΩ hw (ho.hit (i+1))
    refine ⟨hw _ (ho.hit (i+1)),hn i h,?_⟩
    rw [Nat.cast_succ,ho.step,hr]
    exact scaled_reflection (normal_norm hΩ (ho.hit _)) r
  · simp only [vertex,Nat.succ_ne_zero,ite_false,ite_true,Nat.cast_zero,ho.2.2.2.2.1]
    cases oriented <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he ⊢
    · nlinarith [norm_nonneg (o.atFlight q s - z.1)]
    nlinarith [norm_nonneg (o.atFlight q s - z.1),norm_nonneg (o.u q - z.2.val)]

theorem orbit_in_box {G : MvPolynomial (Fin d) ℝ} {o : Orbit d} {s : ℝ}
    (hΩ : Domain Ω) (ho : Regular Ω z o) (hq : 1 ≤ q) (he : gap o z q s ≤ ε)
    (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (ht : ∀ i ≤ q, segmentTime o q s i ∈ Icc H⁻¹ H)
    (hp : ∀ i ≤ q+1, ∀ j, |vertex o z q s i j| ≤ H)
    (hn : ∀ i : ℕ, i < q →
      H⁻¹ ≤ |⟪o.u i,gradient (wallValue G) (o.y (i+1))⟫|) :
    z ∈ pathBox G q H ε true := by
  exact orbit_in_box_for true hΩ ho hq he hw ht hp hn

/-- The remaining estimates in state space. The box exponent k allows for
singular points of the polynomial. Bad states are discarded once for all
periods through L. -/
def PathEstimates (Ω : Set (V d)) (G : MvPolynomial (Fin d) ℝ) (β : ℝ) : Prop :=
  ∃ (B A : ℝ) (k n : ℕ), 1 ≤ B ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
    let H := (L : ℝ)^k
    let ε := t ^ (-β)
    ∃ E : Set (State d), (liouville Ω).real E ≤ A / L ∧ ∀ q ∈ Icc 1 L,
      (liouville Ω).real (pathBox G q H ε true) ≤
        A * (B ^ q * (L : ℝ)^n * ε ^ ((B ^ q)⁻¹ : ℝ)) ∧
      ∀ (z : State d), z ∉ E → ∀ o, Regular Ω z o → ∀ s : ℝ,
        0 < s → s ≤ L → s ∈ Ico (o.t q) (o.t (q+1)) → gap o z q s ≤ ε →
        (∀ i ≤ q, segmentTime o q s i ∈ Icc H⁻¹ H) ∧
        (∀ i ≤ q+1, ∀ j, |vertex o z q s i j| ≤ H) ∧
        (∀ i : ℕ, i < q → H⁻¹ ≤ |⟪o.u i,gradient (wallValue G) (o.y (i+1))⟫|)

theorem tubes_of_paths {G : MvPolynomial (Fin d) ℝ} {β : ℝ} (hΩ : Domain Ω)
    (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hg : PathEstimates Ω G β) : AlgebraicTubes Ω β := by
  obtain ⟨B,A,k,n,hB,hA,h⟩ := hg
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  refine ⟨B,A,n,hB,hA,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t ht hp
  intro L hL
  obtain ⟨E,hE,hq⟩ := ht L hL
  refine ⟨E,hE,fun q hq' => ?_⟩
  obtain ⟨hvol,hbox⟩ := hq q hq'
  have heq : (t ^ (-β)) ^ ((B ^ q)⁻¹ : ℝ) = Real.exp (-β * Real.log t / B ^ q) := by
    rw [← Real.rpow_mul hp.le, Real.rpow_def_of_pos hp]
    congr 1
    ring
  rw [heq] at hvol
  apply le_trans _ hvol
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro z ⟨⟨o,ho,s,hs,hsL,hi,he⟩,hz⟩
  obtain ⟨ht',hv,hn⟩ := hbox z hz o ho s hs hsL hi he
  exact orbit_in_box hΩ ho hq'.1 he hw ht' hv hn

theorem rate_of_paths {G : MvPolynomial (Fin d) ℝ} {β : ℝ} (hΩ : Domain Ω)
    (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hg : PathEstimates Ω G β) (hC : TheoremC) (hb : 0 < β) (hb' : β < 1/2)
    (w : Wall) : Spectral Ω (w.D Ω) 0 fun S => ∀ c,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
        |err Ω w S c t| ≤ C * t ^ (d-1) / doubleLog t := by
  obtain ⟨hs,hr⟩ := (hC d Ω hΩ).2 w β hb hb'
  exact ⟨hs,fun S hS c => algebraic_rate hΩ hb (tubes_of_paths hΩ hw hg) (hr S hS c)⟩

end Weyl.Upgrade58
