module

public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ChartOrder
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Obstacle Realization of Prescribed Local Boundary Graphs Along a Cyclic Orbit

Constructs a smooth bounded connected billiard domain `Ω : Set (E d)` (`Domain ∞ Ω`, `d ≥ 2`)
realizing prescribed local `C^∞` boundary graphs `z = h_r(X)` at finitely many distinct bounce
vertices `v_r` with inward unit normals `(F r).n`, such that a prescribed reflective cyclic
polygonal trajectory is an interior billiard orbit of `Ω`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

namespace Ivrii.AppendixA

/-! ## 1. Path-connectedness of a ball minus finitely many isolated obstacles -/

section Connectedness

private lemma one_lt_rank_E {d : ℕ} (hd : 2 ≤ d) : (1 : Cardinal) < Module.rank ℝ (E d) := by
  rw [← Module.finrank_eq_rank]
  have hfr : Module.finrank ℝ (E d) = d := by simp [E]
  rw [hfr]
  exact_mod_cast (by omega : 1 < d)

private theorem isPathConnected_ball_sdiff_finset_balls {d m : ℕ} (hd : 2 ≤ d)
    (M : ℝ) (hM : 0 < M) (v : Fin m → E d) (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hball_sub : ∀ r, closedBall (v r) ρ₂ ⊆ ball 0 M)
    (hdisj : ∀ r s, r ≠ s → Disjoint (closedBall (v r) ρ₂) (closedBall (v s) ρ₂))
    (S : Finset (Fin m)) :
    IsPathConnected (ball (0 : E d) M \ ⋃ r ∈ S, ball (v r) ρ₁) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty]
    exact (convex_ball (0 : E d) M).isPathConnected (nonempty_ball.mpr hM)
  | insert r S hr ih =>
    let U : Set (E d) := ball (0 : E d) M \ ⋃ s ∈ S, ball (v s) ρ₁
    let U' : Set (E d) := ball (0 : E d) M \ ⋃ s ∈ insert r S, ball (v s) ρ₁
    have hU'_eq : U' = U \ ball (v r) ρ₁ := by
      ext x
      simp only [U, U', Set.mem_sdiff, mem_iUnion, Finset.mem_insert, exists_prop, not_exists, not_and]
      constructor
      · rintro ⟨hxM, hnot⟩
        exact ⟨⟨hxM, fun s hs => hnot s (Or.inr hs)⟩, hnot r (Or.inl rfl)⟩
      · rintro ⟨⟨hxM, hnotS⟩, hnotr⟩
        refine ⟨hxM, fun s hs => ?_⟩
        rcases hs with rfl | hsS
        · exact hnotr
        · exact hnotS s hsS
    have hsphere_sub : sphere (v r) ρ₁ ⊆ U' := by
      intro x hx
      rw [hU'_eq]
      refine ⟨⟨hball_sub r (by rw [mem_closedBall]; linarith [mem_sphere.mp hx]), ?_⟩, ?_⟩
      · simp only [mem_iUnion, exists_prop, not_exists, not_and]
        intro s hs hxs
        have hne : r ≠ s := fun h => hr (h ▸ hs)
        have h1 : x ∈ closedBall (v r) ρ₂ := by
          rw [mem_closedBall]; linarith [mem_sphere.mp hx]
        have h2 : x ∈ closedBall (v s) ρ₂ := by
          rw [mem_closedBall]; linarith [mem_ball.mp hxs]
        exact Set.disjoint_left.mp (hdisj r s hne) h1 h2
      · rw [mem_ball, mem_sphere.mp hx]; exact lt_irrefl _
    have hsphere_pc : IsPathConnected (sphere (v r) ρ₁) :=
      isPathConnected_sphere (one_lt_rank_E hd) (v r) hρ₁.le
    rcases hsphere_pc.nonempty with ⟨p₀, hp₀⟩
    have hp₀_U : p₀ ∈ U := by
      have := hsphere_sub hp₀; rw [hU'_eq] at this; exact this.1
    refine ⟨p₀, hsphere_sub hp₀, ?_⟩
    intro b hb
    change b ∈ U' at hb
    rw [hU'_eq] at hb
    change JoinedIn U' p₀ b
    rcases ih.joinedIn p₀ hp₀_U b hb.1 with ⟨γ, hγ⟩
    let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (γ.extend t) (v r) ≤ ρ₁}
    have hcont_dist : Continuous (fun t : ℝ => dist (γ.extend t) (v r)) :=
      γ.continuous_extend.dist continuous_const
    have hT_closed : IsClosed T :=
      isClosed_Icc.inter (isClosed_le hcont_dist continuous_const)
    have hT_compact : IsCompact T :=
      isCompact_Icc.of_isClosed_subset hT_closed (fun _ h => h.1)
    have h0_mem : (0 : ℝ) ∈ T := by
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [γ.extend_zero]; exact (mem_sphere.mp hp₀).le
    have hT_ne : T.Nonempty := ⟨0, h0_mem⟩
    let t₂ : ℝ := sSup T
    have ht₂_mem : t₂ ∈ T := hT_compact.sSup_mem hT_ne
    have ht₂_sphere : γ.extend t₂ ∈ sphere (v r) ρ₁ := by
      rw [mem_sphere]
      apply le_antisymm ht₂_mem.2
      by_contra hlt
      push Not at hlt
      have ht₂_lt1 : t₂ < 1 := by
        rcases eq_or_lt_of_le ht₂_mem.1.2 with h1 | hlt1
        · exfalso
          rw [h1, γ.extend_one] at hlt
          exact hb.2 (mem_ball.mpr hlt)
        · exact hlt1
      have hev : ∀ᶠ t in 𝓝 t₂, dist (γ.extend t) (v r) < ρ₁ :=
        hcont_dist.continuousAt.eventually (Iio_mem_nhds hlt)
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, hball⟩
      let t' : ℝ := min 1 (t₂ + δ / 2)
      have ht₂_lt : t₂ < t' := lt_min ht₂_lt1 (by linarith)
      have ht'_Icc : t' ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht₂_mem.1.1 ht₂_lt.le, min_le_left _ _⟩
      have ht'_dist : dist t' t₂ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_lt)]
        have : t' ≤ t₂ + δ / 2 := min_le_right _ _
        linarith
      have ht'_mem : t' ∈ T := ⟨ht'_Icc, (hball ht'_dist).le⟩
      have hle : t' ≤ t₂ := le_csSup hT_compact.bddAbove ht'_mem
      linarith
    have hjoin1 : JoinedIn U' p₀ (γ.extend t₂) :=
      (hsphere_pc.joinedIn p₀ hp₀ (γ.extend t₂) ht₂_sphere).mono hsphere_sub
    have hjoin2 : JoinedIn U' (γ.extend t₂) b := by
      let φ : unitInterval → E d := fun s => γ.extend (t₂ + (s : ℝ) * (1 - t₂))
      have hφ_cont : Continuous φ :=
        γ.continuous_extend.comp (continuous_const.add (continuous_subtypeVal.mul continuous_const))
      refine ⟨⟨⟨φ, hφ_cont⟩, by simp [φ], by simp [φ]⟩, ?_⟩
      intro s
      have hs_Icc : t₂ + (s : ℝ) * (1 - t₂) ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [s.2.1, ht₂_mem.1.1, ht₂_mem.1.2],
         by nlinarith [s.2.2, ht₂_mem.1.1, ht₂_mem.1.2]⟩
      rw [hU'_eq]
      refine ⟨?_, ?_⟩
      · have := hγ ⟨t₂ + (s : ℝ) * (1 - t₂), hs_Icc⟩
        change γ.extend (t₂ + (s : ℝ) * (1 - t₂)) ∈ U
        have hext : γ.extend (t₂ + (s : ℝ) * (1 - t₂)) = γ ⟨t₂ + (s : ℝ) * (1 - t₂), hs_Icc⟩ := by
          simp [Path.extend, Set.IccExtend_of_mem zero_le_one γ hs_Icc]
        rwa [hext]
      · rcases eq_or_lt_of_le (show t₂ ≤ t₂ + (s : ℝ) * (1 - t₂) by nlinarith [s.2.1, ht₂_mem.1.2]) with heq | hlt
        · change ¬ dist (γ.extend (t₂ + (s : ℝ) * (1 - t₂))) (v r) < ρ₁
          rw [← heq, mem_sphere.mp ht₂_sphere]; exact lt_irrefl _
        · intro hmem
          have : t₂ + (s : ℝ) * (1 - t₂) ∈ T := ⟨hs_Icc, (mem_ball.mp hmem).le⟩
          have := le_csSup hT_compact.bddAbove this
          linarith
    exact hjoin1.trans hjoin2

theorem isPathConnected_ball_sdiff_obstacles {d m : ℕ} (hd : 2 ≤ d)
    (M : ℝ) (hM : 0 < M) (v : Fin m → E d) (K : Fin m → Set (E d))
    (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hK_sub : ∀ r, K r ⊆ ball (v r) ρ₁)
    (hball_sub : ∀ r, closedBall (v r) ρ₂ ⊆ ball 0 M)
    (hdisj : ∀ r s, r ≠ s → Disjoint (closedBall (v r) ρ₂) (closedBall (v s) ρ₂))
    (hpush : ∀ r, ∀ x ∈ ball (v r) ρ₁ \ K r,
      ∃ y ∈ sphere (v r) ρ₁, JoinedIn (closedBall (v r) ρ₁ \ K r) x y) :
    IsPathConnected (ball (0 : E d) M \ ⋃ r, K r) := by
  let W : Set (E d) := ball (0 : E d) M \ ⋃ r ∈ (Finset.univ : Finset (Fin m)), ball (v r) ρ₁
  have hW_pc : IsPathConnected W :=
    isPathConnected_ball_sdiff_finset_balls hd M hM v ρ₁ ρ₂ hρ₁ hρ₁₂ hball_sub hdisj Finset.univ
  let Ω : Set (E d) := ball (0 : E d) M \ ⋃ r, K r
  have hW_sub : W ⊆ Ω := by
    intro x ⟨hxM, hxB⟩
    refine ⟨hxM, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro r hxr
    apply hxB
    exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨Finset.mem_univ r, hK_sub r hxr⟩⟩
  rcases hW_pc.nonempty with ⟨p₀, hp₀⟩
  have hjoin_base : ∀ x ∈ Ω, JoinedIn Ω x p₀ := by
    intro x ⟨hxM, hxK⟩
    by_cases hball : ∃ r : Fin m, x ∈ ball (v r) ρ₁
    · rcases hball with ⟨r, hxr⟩
      have hxr_notK : x ∉ K r := fun h => hxK (mem_iUnion.mpr ⟨r, h⟩)
      rcases hpush r x ⟨hxr, hxr_notK⟩ with ⟨y, hysph, hxy⟩
      have hsub_r : closedBall (v r) ρ₁ \ K r ⊆ Ω := by
        intro w ⟨hwcb, hwnotK⟩
        refine ⟨hball_sub r (closedBall_subset_closedBall hρ₁₂.le hwcb), ?_⟩
        simp only [mem_iUnion, not_exists]
        intro s hws
        by_cases hsr : s = r
        · exact hwnotK (hsr ▸ hws)
        · have hw1 : w ∈ closedBall (v r) ρ₂ := closedBall_subset_closedBall hρ₁₂.le hwcb
          have hw2 : w ∈ closedBall (v s) ρ₂ :=
            closedBall_subset_closedBall hρ₁₂.le (ball_subset_closedBall (hK_sub s hws))
          exact Set.disjoint_left.mp (hdisj r s (Ne.symm hsr)) hw1 hw2
      have hyW : y ∈ W := by
        refine ⟨hball_sub r (by rw [mem_closedBall]; linarith [mem_sphere.mp hysph]), ?_⟩
        simp only [mem_iUnion, Finset.mem_univ, iUnion_true, not_exists]
        intro s hys
        by_cases hsr : s = r
        · subst hsr; rw [mem_ball, mem_sphere.mp hysph] at hys; exact lt_irrefl _ hys
        · have hy1 : y ∈ closedBall (v r) ρ₂ := by
            rw [mem_closedBall]; linarith [mem_sphere.mp hysph]
          have hy2 : y ∈ closedBall (v s) ρ₂ := by
            rw [mem_closedBall]; linarith [mem_ball.mp hys]
          exact Set.disjoint_left.mp (hdisj r s (Ne.symm hsr)) hy1 hy2
      exact (hxy.mono hsub_r).trans ((hW_pc.joinedIn y hyW p₀ hp₀).mono hW_sub)
    · push Not at hball
      have hxW : x ∈ W := by
        refine ⟨hxM, ?_⟩
        simp only [mem_iUnion, Finset.mem_univ, iUnion_true, not_exists]
        exact hball
      exact (hW_pc.joinedIn x hxW p₀ hp₀).mono hW_sub
  exact ⟨p₀, hW_sub hp₀, fun y hy => (hjoin_base y hy).symm⟩

end Connectedness

/-! ## 2. Single deformed tangent-ball obstacle -/

section SingleObstacle

/-- Upper hemisphere height `s_R(X) = -R + √(R² - ‖X‖²)` of the tangent ball `‖X‖² + (z + R)² ≤ R²`. -/
def hemiHeight {m : ℕ} (R : ℝ) (X : E m) : ℝ :=
  -R + Real.sqrt (R ^ 2 - ‖X‖ ^ 2)

lemma hemiHeight_zero {m : ℕ} {R : ℝ} (hR : 0 < R) : hemiHeight R (0 : E m) = 0 := by
  simp [hemiHeight, Real.sqrt_sq hR.le]

lemma hemiHeight_nonpos {m : ℕ} {R : ℝ} (hR : 0 < R) (X : E m) : hemiHeight R X ≤ 0 := by
  unfold hemiHeight
  have hle : Real.sqrt (R ^ 2 - ‖X‖ ^ 2) ≤ Real.sqrt (R ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖X‖])
  rw [Real.sqrt_sq hR.le] at hle
  linarith

lemma neg_hemiHeight_le {m : ℕ} {R : ℝ} (hR : 0 < R) {X : E m} (hX : ‖X‖ ≤ R) :
    -hemiHeight R X ≤ ‖X‖ ^ 2 / R := by
  unfold hemiHeight
  have hsq_nn : 0 ≤ R ^ 2 - ‖X‖ ^ 2 := by nlinarith [norm_nonneg X]
  have hs_nn : 0 ≤ Real.sqrt (R ^ 2 - ‖X‖ ^ 2) := Real.sqrt_nonneg _
  have hprod : (R - Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) * (R + Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) = ‖X‖ ^ 2 := by
    have hsq : Real.sqrt (R ^ 2 - ‖X‖ ^ 2) ^ 2 = R ^ 2 - ‖X‖ ^ 2 := Real.sq_sqrt hsq_nn
    nlinarith
  have hden : R ≤ R + Real.sqrt (R ^ 2 - ‖X‖ ^ 2) := by linarith
  have hden_pos : 0 < R + Real.sqrt (R ^ 2 - ‖X‖ ^ 2) := by linarith
  have h1 : R - Real.sqrt (R ^ 2 - ‖X‖ ^ 2) = ‖X‖ ^ 2 / (R + Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) := by
    rw [eq_div_iff hden_pos.ne']; exact hprod
  have h2 : ‖X‖ ^ 2 / (R + Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ≤ ‖X‖ ^ 2 / R :=
    div_le_div_of_nonneg_left (sq_nonneg _) hR hden
  linarith

lemma contDiffOn_hemiHeight {m : ℕ} {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (hemiHeight (m := m) R) (ball (0 : E m) R) := by
  intro X hX
  have hpos : 0 < R ^ 2 - ‖X‖ ^ 2 := by
    have hlt : ‖X‖ < R := by simpa [mem_ball_zero_iff] using hX
    nlinarith [norm_nonneg X]
  have hnorm_sq : ContDiff ℝ (∞ : ℕ∞ω) (fun Y : E m => ‖Y‖ ^ 2) := by
    have : (fun Y : E m => ‖Y‖ ^ 2) = fun Y => ⟪Y, Y⟫ :=
      funext fun Y => (real_inner_self_eq_norm_sq Y).symm
    rw [this]; exact contDiff_id.inner ℝ contDiff_id
  have hinner : ContDiffAt ℝ (∞ : ℕ∞ω) (fun Y : E m => R ^ 2 - ‖Y‖ ^ 2) X :=
    (contDiff_const.sub hnorm_sq).contDiffAt
  have hsqrt : ContDiffAt ℝ (∞ : ℕ∞ω) Real.sqrt (R ^ 2 - ‖X‖ ^ 2) :=
    ContDiffAt.sqrt contDiffAt_id hpos.ne'
  exact (contDiffAt_const.add (hsqrt.comp X hinner)).contDiffWithinAt

/-- Bump-blended shear offset `w(X) = ψ(X) * (h(X) - s_R(X))`, globally `C^∞` when `ψ.rOut < R`. -/
def shearOffset {m : ℕ} (R : ℝ) (ψ : ContDiffBump (0 : E m)) (h : E m → ℝ) (X : E m) : ℝ :=
  ψ X * (h X - hemiHeight R X)

lemma contDiff_shearOffset {m : ℕ} {R : ℝ} (hR : 0 < R) (ψ : ContDiffBump (0 : E m))
    (hψR : ψ.rOut < R) {h : E m → ℝ} (hh : ContDiff ℝ (∞ : ℕ∞ω) h) :
    ContDiff ℝ (∞ : ℕ∞ω) (shearOffset R ψ h) := by
  rw [contDiff_iff_contDiffAt]
  intro X
  by_cases hlt : ‖X‖ < R
  · have hs : ContDiffAt ℝ (∞ : ℕ∞ω) (hemiHeight (m := m) R) X :=
      (contDiffOn_hemiHeight hR).contDiffAt
        (isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hlt))
    exact (ψ.contDiff.contDiffAt).mul (hh.contDiffAt.sub hs)
  · push Not at hlt
    have hgt : ψ.rOut < ‖X‖ := lt_of_lt_of_le hψR hlt
    have hev : ∀ᶠ Y in 𝓝 X, ψ.rOut < ‖Y‖ :=
      continuous_norm.continuousAt.eventually (Ioi_mem_nhds hgt)
    have hzero : shearOffset R ψ h =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
      filter_upwards [hev] with Y hY
      have hψ0 : ψ Y = 0 := ψ.zero_of_le_dist (by simpa [dist_zero_right] using hY.le)
      simp [shearOffset, hψ0]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- Global `C^∞` defining function for the deformed tangent-ball obstacle at `v` with frame `F`. -/
def obstaclePhi {d : ℕ} (v : E d) (F : OrthoFrame d) (R : ℝ)
    (ψ : ContDiffBump (0 : E (d - 1))) (h : E (d - 1) → ℝ) (x : E d) : ℝ :=
  let X := F.proj (x - v)
  let z := ⟪F.n, x - v⟫
  ‖X‖ ^ 2 + (z - shearOffset R ψ h X + R) ^ 2 - R ^ 2

lemma contDiff_obstaclePhi {d : ℕ} (v : E d) (F : OrthoFrame d) {R : ℝ} (hR : 0 < R)
    (ψ : ContDiffBump (0 : E (d - 1))) (hψR : ψ.rOut < R)
    {h : E (d - 1) → ℝ} (hh : ContDiff ℝ (∞ : ℕ∞ω) h) :
    ContDiff ℝ (∞ : ℕ∞ω) (obstaclePhi v F R ψ h) := by
  have hX : ContDiff ℝ (∞ : ℕ∞ω) (fun x : E d => F.proj (x - v)) :=
    F.proj.contDiff.comp (contDiff_id.sub contDiff_const)
  have hz : ContDiff ℝ (∞ : ℕ∞ω) (fun x : E d => ⟪F.n, x - v⟫) :=
    contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have hXsq : ContDiff ℝ (∞ : ℕ∞ω) (fun x : E d => ‖F.proj (x - v)‖ ^ 2) := by
    have : (fun x : E d => ‖F.proj (x - v)‖ ^ 2) = fun x => ⟪F.proj (x - v), F.proj (x - v)⟫ :=
      funext fun x => (real_inner_self_eq_norm_sq _).symm
    rw [this]; exact hX.inner ℝ hX
  have hw : ContDiff ℝ (∞ : ℕ∞ω) (fun x : E d => shearOffset R ψ h (F.proj (x - v))) :=
    (contDiff_shearOffset hR ψ hψR hh).comp hX
  exact (hXsq.add (((hz.sub hw).add contDiff_const).pow 2)).sub contDiff_const

lemma obstaclePhi_gradient_ne_zero {d : ℕ} (v : E d) (F : OrthoFrame d) {R : ℝ} (hR : 0 < R)
    (ψ : ContDiffBump (0 : E (d - 1))) (hψR : ψ.rOut < R)
    {h : E (d - 1) → ℝ} (hh : ContDiff ℝ (∞ : ℕ∞ω) h)
    {x : E d} (hzero : obstaclePhi v F R ψ h x = 0) :
    gradient (obstaclePhi v F R ψ h) x ≠ 0 := by
  have hcd := (contDiff_obstaclePhi v F hR ψ hψR hh).contDiffAt (x := x)
  have hdiff : DifferentiableAt ℝ (obstaclePhi v F R ψ h) x := hcd.differentiableAt (by simp)
  intro hgrad0
  have hfd0 : fderiv ℝ (obstaclePhi v F R ψ h) x = 0 := by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
    rw [hgrad0, map_zero] at h1
    exact h1.fderiv
  let X := F.proj (x - v)
  let z := ⟪F.n, x - v⟫
  let ζ := z - shearOffset R ψ h X
  by_cases hζ : ζ + R ≠ 0
  · let γ : ℝ → E d := fun t => x + t • F.n
    have hγ_deriv : HasDerivAt γ F.n 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const F.n).const_add x
      simpa [γ] using this
    have hγ0 : γ 0 = x := by simp [γ]
    have hcomp := (hγ0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_deriv
    have hval : (obstaclePhi v F R ψ h ∘ γ) = fun t => ‖X‖ ^ 2 + (ζ + t + R) ^ 2 - R ^ 2 := by
      funext t
      have hsub : γ t - v = (x - v) + t • F.n := by simp [γ]; abel
      have hX_eq : F.proj (γ t - v) = X := by
        rw [hsub, map_add, map_smul, F.proj_n, smul_zero, add_zero]
      have hz_eq : ⟪F.n, γ t - v⟫ = z + t := by
        rw [hsub, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, F.norm_n]
        simp [z]
      simp only [Function.comp_apply, obstaclePhi, hX_eq, hz_eq, ζ]
      ring
    have hderiv_poly :
        HasDerivAt (fun t : ℝ => ‖X‖ ^ 2 + (ζ + t + R) ^ 2 - R ^ 2) (2 * (ζ + R)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => ζ + t + R) 1 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).const_add ζ).add_const R
        simpa using this
      have h2 := h1.pow 2
      have h3 := (h2.const_add (‖X‖ ^ 2)).sub_const (R ^ 2)
      convert h3 using 1; ring
    rw [hval] at hcomp
    have heq := hcomp.unique hderiv_poly
    rw [hγ0, hfd0, zero_apply] at heq
    exact hζ (by linarith)
  · push Not at hζ
    have hX_norm : ‖X‖ = R := by
      have h0 : ‖X‖ ^ 2 + (ζ + R) ^ 2 - R ^ 2 = 0 := hzero
      rw [hζ] at h0
      have hsq : ‖X‖ ^ 2 = R ^ 2 := by linarith
      nlinarith [norm_nonneg X, hR]
    have hX_gt : ψ.rOut < ‖X‖ := hX_norm ▸ hψR
    let γ : ℝ → E d := fun t => x + t • F.hor X
    have hγ_deriv : HasDerivAt γ (F.hor X) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (F.hor X)).const_add x
      simpa [γ] using this
    have hγ0 : γ 0 = x := by simp [γ]
    have hcomp := (hγ0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_deriv
    have hval_ev : (obstaclePhi v F R ψ h ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
        fun t => (1 + t) ^ 2 * ‖X‖ ^ 2 + (z + R) ^ 2 - R ^ 2 := by
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ψ.rOut < |1 + t| * ‖X‖ := by
        have hcont : ContinuousAt (fun t : ℝ => |1 + t| * ‖X‖) 0 := by fun_prop
        exact hcont.eventually (Ioi_mem_nhds (by simpa using hX_gt))
      filter_upwards [hev] with t ht
      have hsub : γ t - v = (x - v) + t • F.hor X := by simp [γ]; abel
      have hX_eq : F.proj (γ t - v) = (1 + t) • X := by
        rw [hsub, map_add, map_smul, F.proj_hor, add_smul, one_smul]
      have hz_eq : ⟪F.n, γ t - v⟫ = z := by
        rw [hsub, inner_add_right, inner_smul_right, F.orth, mul_zero, add_zero]
      have hnorm_t : ‖(1 + t) • X‖ = |1 + t| * ‖X‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have hψ0 : ψ ((1 + t) • X) = 0 :=
        ψ.zero_of_le_dist (by rw [dist_zero_right, hnorm_t]; exact ht.le)
      simp only [Function.comp_apply, obstaclePhi, hX_eq, hz_eq, shearOffset, hψ0, zero_mul,
        sub_zero, hnorm_t, mul_pow, sq_abs]
    have hderiv_poly : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * ‖X‖ ^ 2 + (z + R) ^ 2 - R ^ 2)
        (2 * ‖X‖ ^ 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      have h2 := ((h1.pow 2).mul_const (‖X‖ ^ 2)).add_const ((z + R) ^ 2) |>.sub_const (R ^ 2)
      convert h2 using 1; ring
    have hcomp' := hcomp.congr_of_eventuallyEq hval_ev.symm
    have heq := hcomp'.unique hderiv_poly
    rw [hγ0, hfd0, zero_apply, hX_norm] at heq
    nlinarith

/-- Shear homeomorphism `T(x) = x - w(F.proj(x - v)) • F.n` straightening `obstaclePhi ≤ 0`
to `closedBall (v - R • F.n) R`. -/
def shearHomeo {d : ℕ} (v : E d) (F : OrthoFrame d) (R : ℝ)
    (ψ : ContDiffBump (0 : E (d - 1))) (h : E (d - 1) → ℝ) (hh : Continuous h) : E d ≃ₜ E d where
  toFun x := x - shearOffset R ψ h (F.proj (x - v)) • F.n
  invFun y := y + shearOffset R ψ h (F.proj (y - v)) • F.n
  left_inv x := by
    dsimp only
    have hp : F.proj ((x - shearOffset R ψ h (F.proj (x - v)) • F.n) - v) = F.proj (x - v) := by
      have : (x - shearOffset R ψ h (F.proj (x - v)) • F.n) - v =
          (x - v) - shearOffset R ψ h (F.proj (x - v)) • F.n := by abel
      rw [this, map_sub, map_smul, F.proj_n, smul_zero, sub_zero]
    rw [hp, sub_add_cancel]
  right_inv y := by
    dsimp only
    have hp : F.proj ((y + shearOffset R ψ h (F.proj (y - v)) • F.n) - v) = F.proj (y - v) := by
      have : (y + shearOffset R ψ h (F.proj (y - v)) • F.n) - v =
          (y - v) + shearOffset R ψ h (F.proj (y - v)) • F.n := by abel
      rw [this, map_add, map_smul, F.proj_n, smul_zero, add_zero]
    rw [hp, add_sub_cancel_right]
  continuous_toFun := by
    have hcont_w : Continuous (fun x : E d => shearOffset R ψ h (F.proj (x - v))) := by
      have h1 : Continuous (fun X : E (d - 1) => hemiHeight R X) := by
        unfold hemiHeight; fun_prop
      have h2 : Continuous (shearOffset R ψ h) := by
        unfold shearOffset; exact ψ.continuous.mul (hh.sub h1)
      exact h2.comp (F.proj.continuous.comp (continuous_id.sub continuous_const))
    exact continuous_id.sub (hcont_w.smul continuous_const)
  continuous_invFun := by
    have hcont_w : Continuous (fun x : E d => shearOffset R ψ h (F.proj (x - v))) := by
      have h1 : Continuous (fun X : E (d - 1) => hemiHeight R X) := by
        unfold hemiHeight; fun_prop
      have h2 : Continuous (shearOffset R ψ h) := by
        unfold shearOffset; exact ψ.continuous.mul (hh.sub h1)
      exact h2.comp (F.proj.continuous.comp (continuous_id.sub continuous_const))
    exact continuous_id.add (hcont_w.smul continuous_const)

lemma norm_shearHomeo_sub_center_sq {d : ℕ} (v : E d) (F : OrthoFrame d) (R : ℝ)
    (ψ : ContDiffBump (0 : E (d - 1))) (h : E (d - 1) → ℝ) (hh : Continuous h) (x : E d) :
    ‖shearHomeo v F R ψ h hh x - (v - R • F.n)‖ ^ 2 = obstaclePhi v F R ψ h x + R ^ 2 := by
  have hsub : shearHomeo v F R ψ h hh x - (v - R • F.n) =
      (x - v) + (R - shearOffset R ψ h (F.proj (x - v))) • F.n := by
    change (x - shearOffset R ψ h (F.proj (x - v)) • F.n) - (v - R • F.n) = _
    rw [sub_smul]
    abel
  have hproj : F.proj (shearHomeo v F R ψ h hh x - (v - R • F.n)) = F.proj (x - v) := by
    rw [hsub, map_add, map_smul, F.proj_n, smul_zero, add_zero]
  have hinner : ⟪F.n, shearHomeo v F R ψ h hh x - (v - R • F.n)⟫ =
      ⟪F.n, x - v⟫ - shearOffset R ψ h (F.proj (x - v)) + R := by
    rw [hsub, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, F.norm_n]
    simp; ring
  rw [F.norm_sq_eq (shearHomeo v F R ψ h hh x - (v - R • F.n)), hproj, hinner]
  unfold obstaclePhi
  ring

lemma obstacle_push_to_sphere {d : ℕ} (v : E d) (F : OrthoFrame d) {R : ℝ} (hR : 0 < R)
    (ψ : ContDiffBump (0 : E (d - 1))) (h : E (d - 1) → ℝ) (hh : Continuous h)
    (hw_bound : ∀ X : E (d - 1), |shearOffset R ψ h X| ≤ R / 4)
    {x : E d} (hx_ball : x ∈ ball v (3 * R)) (hx_pos : 0 < obstaclePhi v F R ψ h x) :
    ∃ y ∈ sphere v (3 * R),
      JoinedIn (closedBall v (3 * R) \ {w | obstaclePhi v F R ψ h w ≤ 0}) x y := by
  let T := shearHomeo v F R ψ h hh
  let c : E d := v - R • F.n
  let K : Set (E d) := {w | obstaclePhi v F R ψ h w ≤ 0}
  have hTx_gt : R < ‖T x - c‖ := by
    have hsq := norm_shearHomeo_sub_center_sq v F R ψ h hh x
    nlinarith [norm_nonneg (T x - c)]
  let γ : ℝ → E d := fun s => T.symm (c + s • (T x - c))
  have hγ_cont : Continuous γ :=
    T.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hγ1 : γ 1 = x := by simp [γ, T]
  have hγ_notK : ∀ s : ℝ, 1 ≤ s → γ s ∉ K := by
    intro s hs hmem
    have hsq := norm_shearHomeo_sub_center_sq v F R ψ h hh (γ s)
    have hTγ : T (γ s) = c + s • (T x - c) := T.apply_symm_apply _
    have hnorm : ‖T (γ s) - c‖ = s * ‖T x - c‖ := by
      rw [hTγ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hgt : R < ‖T (γ s) - c‖ := by
      rw [hnorm]; nlinarith [norm_nonneg (T x - c)]
    have hphi_le : obstaclePhi v F R ψ h (γ s) ≤ 0 := hmem
    nlinarith [sq_nonneg (‖T (γ s) - c‖ - R)]
  have hγ6_dist : 3 * R < dist (γ 6) v := by
    have hshift : ∀ y : E d, ‖T.symm y - y‖ ≤ R / 4 := by
      intro y
      have : T.symm y - y = shearOffset R ψ h (F.proj (y - v)) • F.n := by
        simp [T, shearHomeo]
      rw [this, norm_smul, F.norm_n, mul_one, Real.norm_eq_abs]
      exact hw_bound _
    let y6 : E d := c + (6 : ℝ) • (T x - c)
    have h1 : ‖y6 - c‖ = 6 * ‖T x - c‖ := by
      simp [y6, norm_smul]
    have h2 : ‖c - v‖ = R := by
      have : c - v = (-R) • F.n := by simp [c]
      rw [this, norm_smul, F.norm_n, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hR]
    have h3 : ‖y6 - v‖ ≥ ‖y6 - c‖ - ‖c - v‖ := by
      have := norm_sub_le (y6 - v) (c - v)
      have heq : (y6 - v) - (c - v) = y6 - c := by abel
      rw [heq] at this
      linarith
    have h4 : ‖γ 6 - v‖ ≥ ‖y6 - v‖ - ‖γ 6 - y6‖ := by
      have := norm_sub_le (γ 6 - v) (γ 6 - y6)
      have heq : (γ 6 - v) - (γ 6 - y6) = y6 - v := by abel
      rw [heq] at this
      linarith
    have h5 : ‖γ 6 - y6‖ ≤ R / 4 := hshift y6
    rw [dist_eq_norm]
    linarith
  let S : Set ℝ := {s ∈ Icc (1 : ℝ) 6 | 3 * R ≤ dist (γ s) v}
  have hcont_dist : Continuous (fun s : ℝ => dist (γ s) v) := hγ_cont.dist continuous_const
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hcont_dist)
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h => h.1)
  have hS_ne : S.Nonempty := ⟨6, ⟨by norm_num, by norm_num⟩, hγ6_dist.le⟩
  let s₀ : ℝ := sInf S
  have hs₀_mem : s₀ ∈ S := hS_compact.sInf_mem hS_ne
  have hs₀_gt1 : 1 < s₀ := by
    rcases eq_or_lt_of_le hs₀_mem.1.1 with h1 | hgt
    · exfalso
      have h1' : s₀ = 1 := h1.symm
      have := hs₀_mem.2
      rw [h1', hγ1] at this
      linarith [mem_ball.mp hx_ball]
    · exact hgt
  have hs₀_sphere : γ s₀ ∈ sphere v (3 * R) := by
    rw [mem_sphere]
    apply le_antisymm _ hs₀_mem.2
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ s in 𝓝 s₀, 3 * R < dist (γ s) v :=
      hcont_dist.continuousAt.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    let s' : ℝ := max 1 (s₀ - δ / 2)
    have hs'_lt : s' < s₀ := max_lt hs₀_gt1 (by linarith)
    have hs'_Icc : s' ∈ Icc (1 : ℝ) 6 := ⟨le_max_left _ _, le_trans hs'_lt.le hs₀_mem.1.2⟩
    have hs'_dist : dist s' s₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
      have : s₀ - δ / 2 ≤ s' := le_max_right _ _
      linarith
    have hs'_mem : s' ∈ S := ⟨hs'_Icc, (hball hs'_dist).le⟩
    have := csInf_le hS_compact.bddBelow hs'_mem
    linarith
  refine ⟨γ s₀, hs₀_sphere, ?_⟩
  let φ : unitInterval → E d := fun t => γ (1 + (t : ℝ) * (s₀ - 1))
  have hφ_cont : Continuous φ :=
    hγ_cont.comp (continuous_const.add (continuous_subtypeVal.mul continuous_const))
  refine ⟨⟨⟨φ, hφ_cont⟩, by simp [φ, hγ1], by simp [φ]⟩, ?_⟩
  intro t
  have hs_ge1 : 1 ≤ 1 + (t : ℝ) * (s₀ - 1) := by nlinarith [t.2.1, hs₀_gt1]
  have hs_le : 1 + (t : ℝ) * (s₀ - 1) ≤ s₀ := by nlinarith [t.2.2, hs₀_gt1]
  refine ⟨?_, hγ_notK _ hs_ge1⟩
  rw [mem_closedBall]
  rcases eq_or_lt_of_le hs_le with heq | hlt
  · change dist (γ (1 + (t : ℝ) * (s₀ - 1))) v ≤ 3 * R; rw [heq]; exact (mem_sphere.mp hs₀_sphere).le
  · by_contra hgt
    push Not at hgt
    have hmemS : 1 + (t : ℝ) * (s₀ - 1) ∈ S :=
      ⟨⟨hs_ge1, le_trans hlt.le hs₀_mem.1.2⟩, hgt.le⟩
    have := csInf_le hS_compact.bddBelow hmemS
    linarith

end SingleObstacle

/-! ## 3. Normalization & `First` helpers -/

lemma defines_of_unnormalized {d : ℕ} {Ω : Set (E d)} {x : E d} {f : E d → ℝ}
    (hf_cd : ContDiff ℝ (∞ : ℕ∞ω) f) (hf0 : f x = 0) (hgrad : gradient f x ≠ 0)
    (hev : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ 0 < f y) :
    ∃ g, Defines Ω x g ∧ ∃ U ∈ 𝓝 x, ContDiffOn ℝ (∞ : ℕ∞ω) g U := by
  let c : ℝ := (‖gradient f x‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hgrad)
  let g : E d → ℝ := fun y => c * f y
  have hdiff : DifferentiableAt ℝ f x := hf_cd.contDiffAt.differentiableAt (by simp)
  have hgrad_g : HasGradientAt g (c • gradient f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).const_mul c
    convert h1 using 1
    ext v
    simp
  refine ⟨g, ⟨by simp [g, hf0], ?_, ?_⟩, univ, Filter.univ_mem, (contDiff_const.mul hf_cd).contDiffOn⟩
  · rw [hgrad_g.gradient, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hgrad).ne'
  · filter_upwards [hev] with y hy
    rw [hy]
    simp only [g]
    exact (mul_pos_iff_of_pos_left hc_pos).symm

lemma flight_and_first_of_witness {d : ℕ} {Ω : Set (E d)} (hΩ_open : IsOpen Ω)
    {z : State d} {t : ℝ} (ht_pos : 0 < t) (ht_fr : ray z t ∈ frontier Ω)
    (ht_open : ∀ s ∈ Ioo 0 t, ray z s ∈ Ω) :
    flight Ω z = t ∧ First Ω z := by
  have hbdd : BddBelow (hitTimes Ω z) := ⟨0, fun s hs => hs.1.le⟩
  have hmem : t ∈ hitTimes Ω z := ⟨ht_pos, ht_fr⟩
  have hfl : flight Ω z = t := by
    apply le_antisymm
    · exact csInf_le hbdd hmem
    · apply le_csInf ⟨t, hmem⟩
      intro s hs
      by_contra hlt
      push Not at hlt
      have hopen : ray z s ∈ Ω := ht_open s ⟨hs.1, hlt⟩
      have hnot : ray z s ∉ Ω := by
        have := hs.2.2
        rwa [hΩ_open.interior_eq] at this
      exact hnot hopen
  exact ⟨hfl, by rwa [hfl], fun s hs => ht_open s (hfl ▸ hs)⟩

/-! ## 4. Main Realization Structure and Theorem -/

/-- Geometric data for a cyclic polygonal billiard orbit together with prescribed `C^∞` local
boundary graphs `z = h r X` at finitely many distinct bounce vertices `v r`. -/
structure RealizationData (d m q : ℕ) where
  hd : 2 ≤ d
  hm : 0 < m
  hq : 2 ≤ q
  v : Fin m → E d
  hv_inj : Function.Injective v
  F : Fin m → OrthoFrame d
  h : Fin m → E (d - 1) → ℝ
  hh_smooth : ∀ r, ContDiff ℝ (∞ : ℕ∞ω) (h r)
  hh_zero : ∀ r, h r 0 = 0
  hh_fderiv : ∀ r, fderiv ℝ (h r) 0 = 0
  idx : Fin q → Fin m
  hidx_ne : ∀ k : Fin q, idx k ≠ idx ⟨(k.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
  hinward : ∀ k : Fin q,
    let nxt : Fin q := ⟨(k.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
    let u : E d := ‖v (idx nxt) - v (idx k)‖⁻¹ • (v (idx nxt) - v (idx k))
    0 < ⟪(F (idx k)).n, u⟫ ∧ 0 < ⟪(F (idx nxt)).n, -u⟫
  hrefl : ∀ k : Fin q,
    let nxt : Fin q := ⟨(k.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
    let nxt2 : Fin q := ⟨(nxt.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
    let u : E d := ‖v (idx nxt) - v (idx k)‖⁻¹ • (v (idx nxt) - v (idx k))
    let u' : E d := ‖v (idx nxt2) - v (idx nxt)‖⁻¹ • (v (idx nxt2) - v (idx nxt))
    reflect (F (idx nxt)).n u = u'
  havoid : ∀ (k : Fin q) (r : Fin m) (t : ℝ),
    let nxt : Fin q := ⟨(k.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
    let L : ℝ := ‖v (idx nxt) - v (idx k)‖
    let u : E d := L⁻¹ • (v (idx nxt) - v (idx k))
    0 < t → t < L → v (idx k) + t • u ≠ v r

namespace RealizationData

variable {d m q : ℕ} (D : RealizationData d m q)

def nxt (k : Fin q) : Fin q :=
  ⟨(k.1 + 1) % q, Nat.mod_lt _ (by have := D.hq; omega)⟩

def segLen (k : Fin q) : ℝ :=
  ‖D.v (D.idx (D.nxt k)) - D.v (D.idx k)‖

def segDir (k : Fin q) : E d :=
  (D.segLen k)⁻¹ • (D.v (D.idx (D.nxt k)) - D.v (D.idx k))

def orbitState (k : Fin q) : State d :=
  state (D.v (D.idx k)) (D.segDir k)

lemma segLen_pos (k : Fin q) : 0 < D.segLen k := by
  unfold segLen
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  exact D.hidx_ne k (D.hv_inj h.symm)

lemma norm_segDir (k : Fin q) : ‖D.segDir k‖ = 1 := by
  unfold segDir
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (D.segLen_pos k))]
  exact inv_mul_cancel₀ (D.segLen_pos k).ne'

lemma seg_end (k : Fin q) :
    D.v (D.idx k) + D.segLen k • D.segDir k = D.v (D.idx (D.nxt k)) := by
  unfold segDir
  rw [smul_smul, mul_inv_cancel₀ (D.segLen_pos k).ne', one_smul]
  abel

private lemma exists_sep_radius :
    ∃ d_sep : ℝ, 0 < d_sep ∧ d_sep ≤ 1 ∧
      (∀ r s : Fin m, r ≠ s → d_sep ≤ ‖D.v r - D.v s‖) ∧
      (∀ (k : Fin q) (r : Fin m), r ≠ D.idx k → r ≠ D.idx (D.nxt k) →
        ∀ t ∈ Icc (0 : ℝ) (D.segLen k), d_sep ≤ ‖(D.v (D.idx k) + t • D.segDir k) - D.v r‖) := by
  classical
  have hv_pair : ∀ p : Fin m × Fin m, ∃ ε : ℝ, 0 < ε ∧ (p.1 ≠ p.2 → ε ≤ ‖D.v p.1 - D.v p.2‖) := by
    rintro ⟨r, s⟩
    by_cases h : r = s
    · exact ⟨1, one_pos, fun hne => (hne h).elim⟩
    · refine ⟨‖D.v r - D.v s‖, norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq => h (D.hv_inj heq))),
        fun _ => le_rfl⟩
  choose εv hεv_pos hεv_le using hv_pair
  have hseg_pair : ∀ p : Fin q × Fin m,
      ∃ ε : ℝ, 0 < ε ∧
        (p.2 ≠ D.idx p.1 → p.2 ≠ D.idx (D.nxt p.1) →
          ∀ t ∈ Icc (0 : ℝ) (D.segLen p.1), ε ≤ ‖(D.v (D.idx p.1) + t • D.segDir p.1) - D.v p.2‖) := by
    rintro ⟨k, r⟩
    by_cases hkr : r = D.idx k ∨ r = D.idx (D.nxt k)
    · refine ⟨1, one_pos, fun h1 h2 => ?_⟩
      rcases hkr with rfl | rfl
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
    · push Not at hkr
      let f : ℝ → ℝ := fun t => ‖(D.v (D.idx k) + t • D.segDir k) - D.v r‖
      have hf_cont : Continuous f := by
        unfold f; fun_prop
      have hne : (Icc (0 : ℝ) (D.segLen k)).Nonempty := ⟨0, left_mem_Icc.mpr (D.segLen_pos k).le⟩
      rcases isCompact_Icc.exists_isMinOn hne hf_cont.continuousOn with ⟨t₀, ht₀_mem, ht₀_min⟩
      have hf_pos : 0 < f t₀ := by
        unfold f
        rw [norm_pos_iff, sub_ne_zero]
        rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
        · rw [← h0, zero_smul, add_zero]
          exact fun heq => hkr.1 (D.hv_inj heq).symm
        · rcases eq_or_lt_of_le ht₀_mem.2 with hL | hlt
          · rw [hL, D.seg_end k]
            exact fun heq => hkr.2 (D.hv_inj heq).symm
          · exact D.havoid k r t₀ hpos hlt
      exact ⟨f t₀, hf_pos, fun _ _ t ht => ht₀_min ht⟩
  choose εs hεs_pos hεs_le using hseg_pair
  have hfin_m : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, D.hm⟩, ⟨0, D.hm⟩), Finset.mem_univ _⟩
  have hfin_qm : (Finset.univ : Finset (Fin q × Fin m)).Nonempty :=
    ⟨(⟨0, by have := D.hq; omega⟩, ⟨0, D.hm⟩), Finset.mem_univ _⟩
  let d1 : ℝ := Finset.univ.inf' hfin_m εv
  let d2 : ℝ := Finset.univ.inf' hfin_qm εs
  have hd1_pos : 0 < d1 := by
    rw [Finset.lt_inf'_iff]; intro p _; exact hεv_pos p
  have hd2_pos : 0 < d2 := by
    rw [Finset.lt_inf'_iff]; intro p _; exact hεs_pos p
  refine ⟨min 1 (min d1 d2), lt_min one_pos (lt_min hd1_pos hd2_pos), min_le_left _ _, ?_, ?_⟩
  · intro r s hrs
    calc min 1 (min d1 d2) ≤ d1 := le_trans (min_le_right _ _) (min_le_left _ _)
      _ ≤ εv (r, s) := Finset.inf'_le εv (Finset.mem_univ (r, s))
      _ ≤ ‖D.v r - D.v s‖ := hεv_le (r, s) hrs
  · intro k r hr1 hr2 t ht
    calc min 1 (min d1 d2) ≤ d2 := le_trans (min_le_right _ _) (min_le_right _ _)
      _ ≤ εs (k, r) := Finset.inf'_le εs (Finset.mem_univ (k, r))
      _ ≤ ‖(D.v (D.idx k) + t • D.segDir k) - D.v r‖ := hεs_le (k, r) hr1 hr2 t ht

private lemma exists_inward_min :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ k : Fin q, c ≤ ⟪(D.F (D.idx k)).n, D.segDir k⟫ ∧ c ≤ ⟪(D.F (D.idx (D.nxt k))).n, -D.segDir k⟫ := by
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by have := D.hq; omega⟩, Finset.mem_univ _⟩
  let g : Fin q → ℝ := fun k => min ⟪(D.F (D.idx k)).n, D.segDir k⟫ ⟪(D.F (D.idx (D.nxt k))).n, -D.segDir k⟫
  let c₀ : ℝ := Finset.univ.inf' hne g
  have hc₀_pos : 0 < c₀ := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact lt_min (D.hinward k).1 (D.hinward k).2
  refine ⟨min 1 c₀, lt_min one_pos hc₀_pos, min_le_left _ _, fun k => ?_⟩
  have hk : min 1 c₀ ≤ g k := le_trans (min_le_right _ _) (Finset.inf'_le g (Finset.mem_univ k))
  exact ⟨le_trans hk (min_le_left _ _), le_trans hk (min_le_right _ _)⟩

private lemma exists_small_delta {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ R ∧ δ ≤ c * R / 8 ∧
      ∀ (r : Fin m) (X : E (d - 1)), ‖X‖ < 2 * δ → |D.h r X| ≤ (c / 4) * ‖X‖ := by
  have hper : ∀ r : Fin m, ∃ δr : ℝ, 0 < δr ∧
      ∀ X : E (d - 1), ‖X‖ < δr → |D.h r X| ≤ (c / 4) * ‖X‖ := by
    intro r
    have hdiff : DifferentiableAt ℝ (D.h r) 0 := (D.hh_smooth r).contDiffAt.differentiableAt (by simp)
    have hfd : HasFDerivAt (D.h r) (0 : E (d - 1) →L[ℝ] ℝ) 0 := by
      rw [← D.hh_fderiv r]; exact hdiff.hasFDerivAt
    have ho := hfd.isLittleO
    have hev := ho.def (by positivity : (0 : ℝ) < c / 4)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δr, hδr, hball⟩
    refine ⟨δr, hδr, fun X hX => ?_⟩
    have h1 := hball (by simpa [dist_zero_right] using hX)
    simpa [D.hh_zero r, Real.norm_eq_abs] using h1
  choose δr hδr_pos hδr_le using hper
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, D.hm⟩, Finset.mem_univ _⟩
  let δ₀ : ℝ := Finset.univ.inf' hne δr
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]; intro r _; exact hδr_pos r
  let δ : ℝ := min (R / 4) (min (c * R / 8) (δ₀ / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, ?_, ?_, ?_⟩
  · have : δ ≤ R / 4 := min_le_left _ _; linarith
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · intro r X hX
    have hδ_le_r : 2 * δ ≤ δr r := by
      have h1 : δ ≤ δ₀ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : δ₀ ≤ δr r := Finset.inf'_le δr (Finset.mem_univ r)
      linarith
    exact hδr_le r X (lt_of_lt_of_le hX hδ_le_r)

/-- **Main Smooth Realization Theorem**: produces a bounded connected `C^∞` domain `Ω` realizing
the prescribed local boundary graphs `D.h r` at each vertex `D.v r` with inward normal `(D.F r).n`,
and having the prescribed reflective cyclic polygonal trajectory as a regular `q`-periodic billiard
orbit in `fixed Ω q`. -/
theorem realize :
    ∃ Ω : Set (E d),
      Domain (∞ : ℕ∞ω) Ω ∧
      (∀ r : Fin m, D.v r ∈ frontier Ω) ∧
      (∀ r : Fin m, Defines Ω (D.v r)
        (fun x => ⟪(D.F r).n, x - D.v r⟫ - D.h r ((D.F r).proj (x - D.v r)))) ∧
      (∀ r : Fin m, normal Ω (D.v r) = (D.F r).n) ∧
      (∀ r : Fin m, ∃ ε > 0, ∀ x : E d,
        ‖(D.F r).proj (x - D.v r)‖ < ε → |⟪(D.F r).n, x - D.v r⟫| < ε →
        (x ∈ Ω ↔ D.h r ((D.F r).proj (x - D.v r)) < ⟪(D.F r).n, x - D.v r⟫) ∧
        (x ∈ frontier Ω ↔ ⟪(D.F r).n, x - D.v r⟫ = D.h r ((D.F r).proj (x - D.v r)))) ∧
      (∀ k : Fin q, D.orbitState k ∈ sectionSpace Ω ∧
        flight Ω (D.orbitState k) = D.segLen k ∧
        First Ω (D.orbitState k) ∧
        Transverse Ω (D.orbitState k) ∧
        B Ω (D.orbitState k) = D.orbitState (D.nxt k)) ∧
      (∀ n : ℕ, (B Ω)^[n] (D.orbitState ⟨0, by have := D.hq; omega⟩) =
        D.orbitState ⟨n % q, Nat.mod_lt _ (by have := D.hq; omega)⟩) ∧
      D.orbitState ⟨0, by have := D.hq; omega⟩ ∈ fixed Ω q := by
  rcases D.exists_sep_radius with ⟨d_sep, hd_sep_pos, hd_sep_le1, hv_sep, hseg_sep⟩
  rcases D.exists_inward_min with ⟨c, hc_pos, hc_le1, hc_inw⟩
  let R : ℝ := d_sep / 10
  have hR_pos : 0 < R := by positivity
  rcases D.exists_small_delta hR_pos hc_pos with ⟨δ, hδ_pos, h4δR, hδcR, hh_bound⟩
  let ψ : ContDiffBump (0 : E (d - 1)) :=
    { rIn := δ
      rOut := 2 * δ
      rIn_pos := hδ_pos
      rIn_lt_rOut := by linarith }
  have hψR : ψ.rOut < R := by change 2 * δ < R; linarith
  -- Global bounds on shearOffset
  have hw_lin : ∀ (r : Fin m) (X : E (d - 1)), |shearOffset R ψ (D.h r) X| ≤ (c / 2) * ‖X‖ := by
    intro r X
    by_cases hX : ‖X‖ < 2 * δ
    · have hX_leR : ‖X‖ ≤ R := by linarith
      have hψ_nn : 0 ≤ ψ X := ψ.nonneg
      have hψ_le1 : ψ X ≤ 1 := ψ.le_one
      have hh_le : |D.h r X| ≤ (c / 4) * ‖X‖ := hh_bound r X hX
      have hs_nn : 0 ≤ -hemiHeight R X := neg_nonneg.mpr (hemiHeight_nonpos hR_pos X)
      have hs_le : -hemiHeight R X ≤ (c / 4) * ‖X‖ := by
        have h1 := neg_hemiHeight_le hR_pos hX_leR
        have h2 : ‖X‖ ^ 2 / R = (‖X‖ / R) * ‖X‖ := by ring
        have h3 : ‖X‖ / R ≤ c / 4 := by
          rw [div_le_iff₀ hR_pos]; linarith
        calc -hemiHeight R X ≤ (‖X‖ / R) * ‖X‖ := by rwa [← h2]
          _ ≤ (c / 4) * ‖X‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg X)
      unfold shearOffset
      rw [abs_mul, abs_of_nonneg hψ_nn]
      have habs : |D.h r X - hemiHeight R X| ≤ (c / 2) * ‖X‖ := by
        calc |D.h r X - hemiHeight R X| = |D.h r X + (-hemiHeight R X)| := by ring_nf
          _ ≤ |D.h r X| + |-hemiHeight R X| := abs_add_le _ _
          _ = |D.h r X| + (-hemiHeight R X) := by rw [abs_of_nonneg hs_nn]
          _ ≤ (c / 4) * ‖X‖ + (c / 4) * ‖X‖ := add_le_add hh_le hs_le
          _ = (c / 2) * ‖X‖ := by ring
      calc ψ X * |D.h r X - hemiHeight R X| ≤ 1 * ((c / 2) * ‖X‖) :=
            mul_le_mul hψ_le1 habs (abs_nonneg _) zero_le_one
        _ = (c / 2) * ‖X‖ := one_mul _
    · push Not at hX
      have hψ0 : ψ X = 0 := ψ.zero_of_le_dist (by simpa [ψ, dist_zero_right] using hX)
      simp only [shearOffset, hψ0, zero_mul, abs_zero]
      positivity
  have hw_quarter : ∀ (r : Fin m) (X : E (d - 1)), |shearOffset R ψ (D.h r) X| ≤ R / 4 := by
    intro r X
    by_cases hX : ‖X‖ < 2 * δ
    · calc |shearOffset R ψ (D.h r) X| ≤ (c / 2) * ‖X‖ := hw_lin r X
        _ ≤ (1 / 2) * (2 * δ) := by nlinarith [norm_nonneg X]
        _ = δ := by ring
        _ ≤ R / 4 := by linarith
    · push Not at hX
      have hψ0 : ψ X = 0 := ψ.zero_of_le_dist (by simpa [ψ, dist_zero_right] using hX)
      simp only [shearOffset, hψ0, zero_mul, abs_zero]; positivity
  -- Outer ball radius M
  have hfin_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, D.hm⟩, Finset.mem_univ _⟩
  let M : ℝ := 2 + 2 * (Finset.univ.sup' hfin_m (fun r => ‖D.v r‖))
  have hM_ge2 : 2 ≤ M := by
    have : 0 ≤ Finset.univ.sup' hfin_m (fun r => ‖D.v r‖) :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun r => ‖D.v r‖) (Finset.mem_univ ⟨0, D.hm⟩))
    linarith
  have hM_pos : 0 < M := by linarith
  have hv_norm_le : ∀ r : Fin m, ‖D.v r‖ ≤ M / 2 - 1 := by
    intro r
    have hle : ‖D.v r‖ ≤ Finset.univ.sup' hfin_m (fun s => ‖D.v s‖) :=
      Finset.le_sup' (fun s => ‖D.v s‖) (Finset.mem_univ r)
    linarith
  -- Obstacles K r and domain Ω
  let φ : Fin m → E d → ℝ := fun r => obstaclePhi (D.v r) (D.F r) R ψ (D.h r)
  let K : Fin m → Set (E d) := fun r => {x | φ r x ≤ 0}
  let Ω : Set (E d) := ball (0 : E d) M \ ⋃ r, K r
  have hφ_cd : ∀ r, ContDiff ℝ (∞ : ℕ∞ω) (φ r) := fun r =>
    contDiff_obstaclePhi (D.v r) (D.F r) hR_pos ψ hψR (D.hh_smooth r)
  have hK_closed : ∀ r, IsClosed (K r) := fun r =>
    isClosed_le (hφ_cd r).continuous continuous_const
  have hK_sub_ball : ∀ r, K r ⊆ ball (D.v r) (3 * R) := by
    intro r x hx
    rw [mem_ball, dist_eq_norm]
    let X := (D.F r).proj (x - D.v r)
    let z := ⟪(D.F r).n, x - D.v r⟫
    let w := shearOffset R ψ (D.h r) X
    have hphi : ‖X‖ ^ 2 + (z - w + R) ^ 2 - R ^ 2 ≤ 0 := hx
    have hXsq : ‖X‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (z - w + R)]
    have hζsq : (z - w + R) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖X‖]
    have hζ_abs : |z - w + R| ≤ R := by
      rw [abs_le]; constructor <;> nlinarith
    have hw_abs : |w| ≤ R / 4 := hw_quarter r X
    have hz_abs : |z| ≤ 9 * R / 4 := by
      have h1 := abs_le.mp hζ_abs
      have h2 := abs_le.mp hw_abs
      rw [abs_le]; constructor <;> linarith
    have hzsq : z ^ 2 ≤ (9 * R / 4) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg z) hz_abs
      simpa [sq, sq_abs] using this
    have hnsq : ‖x - D.v r‖ ^ 2 = ‖X‖ ^ 2 + z ^ 2 := (D.F r).norm_sq_eq (x - D.v r)
    have hlt_sq : ‖x - D.v r‖ ^ 2 < (3 * R) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (x - D.v r)]
  have hball4_sub_half : ∀ r, closedBall (D.v r) (4 * R) ⊆ ball (0 : E d) (M / 2) := by
    intro r x hx
    rw [mem_ball_zero_iff]
    have h1 : ‖x - D.v r‖ ≤ 4 * R := by simpa [mem_closedBall, dist_eq_norm] using hx
    have h2 : ‖x‖ ≤ ‖x - D.v r‖ + ‖D.v r‖ := by
      have := norm_add_le (x - D.v r) (D.v r)
      simpa [sub_add_cancel] using this
    have h3 : 4 * R < 1 := by change 4 * (d_sep / 10) < 1; linarith
    linarith [hv_norm_le r]
  have hball4_sub : ∀ r, closedBall (D.v r) (4 * R) ⊆ ball (0 : E d) M := fun r x hx =>
    ball_subset_ball (by linarith) (hball4_sub_half r hx)
  have hball4_disj : ∀ r s : Fin m, r ≠ s →
      Disjoint (closedBall (D.v r) (4 * R)) (closedBall (D.v s) (4 * R)) := by
    intro r s hrs
    rw [Set.disjoint_left]
    intro x hxr hxs
    have h1 : ‖x - D.v r‖ ≤ 4 * R := by simpa [mem_closedBall, dist_eq_norm] using hxr
    have h2 : ‖x - D.v s‖ ≤ 4 * R := by simpa [mem_closedBall, dist_eq_norm] using hxs
    have htri : ‖D.v r - D.v s‖ ≤ ‖x - D.v r‖ + ‖x - D.v s‖ := by
      have := norm_sub_le (x - D.v s) (x - D.v r)
      have heq : (x - D.v s) - (x - D.v r) = D.v r - D.v s := by abel
      rw [heq] at this
      linarith
    have hsep : d_sep ≤ ‖D.v r - D.v s‖ := hv_sep r s hrs
    have hRdef : R = d_sep / 10 := rfl
    linarith
  have hΩ_open : IsOpen Ω :=
    isOpen_ball.sdiff (isClosed_iUnion_of_finite hK_closed)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    isBounded_ball.subset sdiff_subset
  have hΩ_conn : IsConnected Ω := by
    apply (isPathConnected_ball_sdiff_obstacles D.hd M hM_pos D.v K (3 * R) (4 * R)
      (by positivity) (by linarith) hK_sub_ball hball4_sub hball4_disj ?_).isConnected
    intro r x ⟨hxball, hxnotK⟩
    have hxpos : 0 < φ r x := lt_of_not_ge hxnotK
    exact obstacle_push_to_sphere (D.v r) (D.F r) hR_pos ψ (D.h r) (D.hh_smooth r).continuous
      (hw_quarter r) hxball hxpos
  -- Local equivalence on `ball (D.v r) (3 * R)`: `x ∈ Ω ↔ 0 < φ r x`
  have hlocal_phi : ∀ (r : Fin m) (x : E d), x ∈ ball (D.v r) (3 * R) → (x ∈ Ω ↔ 0 < φ r x) := by
    intro r x hxball
    have hxM : x ∈ ball (0 : E d) M :=
      hball4_sub r (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxball))
    have hother : ∀ s : Fin m, s ≠ r → x ∉ K s := by
      intro s hsr hxs
      have h1 : x ∈ closedBall (D.v r) (4 * R) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxball)
      have h2 : x ∈ closedBall (D.v s) (4 * R) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hK_sub_ball s hxs))
      exact Set.disjoint_left.mp (hball4_disj r s (Ne.symm hsr)) h1 h2
    constructor
    · intro hxΩ
      by_contra hle; push Not at hle
      exact hxΩ.2 (mem_iUnion.mpr ⟨r, hle⟩)
    · intro hpos
      refine ⟨hxM, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro s hxs
      by_cases hsr : s = r
      · subst hsr; exact not_le_of_gt hpos hxs
      · exact hother s hsr hxs
  -- Smooth boundary at every point of `frontier Ω`
  have hΩ_domain : Domain (∞ : ℕ∞ω) Ω := by
    refine ⟨hΩ_open, hΩ_bdd, hΩ_conn, ?_⟩
    intro x hxfr
    have hxcl : x ∈ closure Ω := hxfr.1
    have hxnotΩ : x ∉ Ω := by
      have := hxfr.2; rwa [hΩ_open.interior_eq] at this
    have hxleM : ‖x‖ ≤ M := by
      have hsub : closure Ω ⊆ closedBall (0 : E d) M :=
        closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
      simpa [mem_closedBall_zero_iff] using hsub hxcl
    rcases eq_or_lt_of_le hxleM with hnormM | hnormltM
    · -- Outer sphere: defining function `M^2 - ‖y‖^2` normalized
      let fout : E d → ℝ := fun y => M ^ 2 - ⟪y, y⟫
      have hfout_eq : ∀ y : E d, fout y = M ^ 2 - ‖y‖ ^ 2 := fun y => by
        simp [fout]
      have hfout_cd : ContDiff ℝ (∞ : ℕ∞ω) fout :=
        contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
      have hfout0 : fout x = 0 := by rw [hfout_eq, hnormM, sub_self]
      have hfout_grad : gradient fout x ≠ 0 := by
        have hgrad : HasGradientAt fout ((-2 : ℝ) • x) x := by
          rw [hasGradientAt_iff_hasFDerivAt]
          have h1 : HasFDerivAt (fun y : E d => ⟪y, y⟫)
              (InnerProductSpace.toDual ℝ (E d) ((2 : ℝ) • x)) x := by
            have hraw := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
            have hclm : InnerProductSpace.toDual ℝ (E d) ((2 : ℝ) • x) =
                (fderivInnerCLM ℝ (x, x)).comp
                  ((ContinuousLinearMap.id ℝ (E d)).prod (ContinuousLinearMap.id ℝ (E d))) := by
              ext w
              simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
                inner_smul_left, RCLike.conj_to_real]
              rw [real_inner_comm w x]
              ring
            rw [hclm]
            exact hraw
          have h2 : HasFDerivAt fout (-(InnerProductSpace.toDual ℝ (E d) ((2 : ℝ) • x))) x := by
            simpa [fout] using (hasFDerivAt_const (M ^ 2) x).fun_sub h1
          have hclm2 : InnerProductSpace.toDual ℝ (E d) ((-2 : ℝ) • x) =
              -(InnerProductSpace.toDual ℝ (E d) ((2 : ℝ) • x)) := by
            ext w
            simp
          rw [hclm2]
          exact h2
        rw [hgrad.gradient]
        intro h0
        have h1 : ‖(-2 : ℝ) • x‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, Real.norm_eq_abs, hnormM] at h1
        norm_num at h1
        linarith
      have hfout_ev : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ 0 < fout y := by
        have hev : ∀ᶠ y in 𝓝 x, M / 2 < ‖y‖ :=
          continuous_norm.continuousAt.eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [hev] with y hy
        have hnotK : y ∉ ⋃ r, K r := by
          simp only [mem_iUnion, not_exists]
          intro r hyr
          have hyhalf := hball4_sub_half r
            (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hK_sub_ball r hyr)))
          rw [mem_ball_zero_iff] at hyhalf
          linarith
        have hmem_ball : y ∈ ball (0 : E d) M ↔ 0 < fout y := by
          rw [mem_ball_zero_iff, hfout_eq]
          constructor
          · intro h; nlinarith only [h, norm_nonneg y, hM_pos]
          · intro h; nlinarith only [h, norm_nonneg y, hM_pos]
        simp only [Ω, Set.mem_sdiff, hnotK, not_false_eq_true, and_true, hmem_ball]
      exact defines_of_unnormalized hfout_cd hfout0 hfout_grad hfout_ev
    · -- Inner obstacle boundary: some `r` has `x ∈ K r` and `φ r x = 0`
      have hxballM : x ∈ ball (0 : E d) M := by simpa [mem_ball_zero_iff] using hnormltM
      have hex_r : ∃ r : Fin m, x ∈ K r := by
        by_contra hno
        exact hxnotΩ ⟨hxballM, by simpa only [mem_iUnion] using hno⟩
      rcases hex_r with ⟨r, hxr⟩
      have hφ0 : φ r x = 0 := by
        apply le_antisymm hxr
        by_contra hlt; push Not at hlt
        have hopen_neg : IsOpen {y | φ r y < 0} := isOpen_lt (hφ_cd r).continuous continuous_const
        have hdisj : Disjoint {y | φ r y < 0} Ω := by
          rw [Set.disjoint_left]
          intro y hy hyΩ
          exact hyΩ.2 (mem_iUnion.mpr ⟨r, show φ r y ≤ 0 from hy.le⟩)
        have := mem_closure_iff.mp hxcl {y | φ r y < 0} hopen_neg hlt
        rcases this with ⟨y, hy1, hy2⟩
        exact Set.disjoint_left.mp hdisj hy1 hy2
      exact defines_of_unnormalized (hφ_cd r) hφ0
        (obstaclePhi_gradient_ne_zero (D.v r) (D.F r) hR_pos ψ hψR (D.hh_smooth r) hφ0)
        (Filter.Eventually.mono (isOpen_ball.mem_nhds (hK_sub_ball r hxr)) fun y hy => hlocal_phi r y hy)
  -- Each vertex `D.v r` lies on `frontier Ω`
  have hv_mem_fr : ∀ r : Fin m, D.v r ∈ frontier Ω := by
    intro r
    have hφv : φ r (D.v r) = 0 := by
      have hw0 : shearOffset R ψ (D.h r) 0 = 0 := by
        simp [shearOffset, D.hh_zero r, hemiHeight_zero hR_pos]
      simp [φ, obstaclePhi, hw0]
    have hvnotΩ : D.v r ∉ Ω := fun h => h.2 (mem_iUnion.mpr ⟨r, hφv.le⟩)
    rw [frontier, hΩ_open.interior_eq]
    refine ⟨?_, hvnotΩ⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε / 2) R
    have ht_pos : 0 < t := lt_min (by positivity) hR_pos
    let y : E d := D.v r + t • (D.F r).n
    refine ⟨y, ?_, ?_⟩
    · have hy_ball : y ∈ ball (D.v r) (3 * R) := by
        rw [mem_ball, dist_eq_norm]
        have : y - D.v r = t • (D.F r).n := by simp [y]
        rw [this, norm_smul, (D.F r).norm_n, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
        have : t ≤ R := min_le_right _ _
        linarith
      rw [hlocal_phi r y hy_ball]
      have hproj : (D.F r).proj (y - D.v r) = 0 := by
        have : y - D.v r = t • (D.F r).n := by simp [y]
        rw [this, map_smul, (D.F r).proj_n, smul_zero]
      have hz : ⟪(D.F r).n, y - D.v r⟫ = t := by
        have : y - D.v r = t • (D.F r).n := by simp [y]
        rw [this, inner_smul_right, real_inner_self_eq_norm_sq, (D.F r).norm_n]
        simp
      have hw0 : shearOffset R ψ (D.h r) 0 = 0 := by
        simp [shearOffset, D.hh_zero r, hemiHeight_zero hR_pos]
      simp only [φ, obstaclePhi, hproj, hz, hw0, norm_zero]
      nlinarith
    · rw [dist_eq_norm]
      have : D.v r - y = (-t) • (D.F r).n := by simp [y]
      rw [this, norm_smul, (D.F r).norm_n, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      have : t ≤ ε / 2 := min_le_left _ _
      linarith
  -- Local graph characterization near `D.v r`
  have hgraph_nbhd : ∀ r : Fin m, ∃ ε > 0, ∀ x : E d,
      ‖(D.F r).proj (x - D.v r)‖ < ε → |⟪(D.F r).n, x - D.v r⟫| < ε →
      (x ∈ Ω ↔ D.h r ((D.F r).proj (x - D.v r)) < ⟪(D.F r).n, x - D.v r⟫) ∧
      (x ∈ frontier Ω ↔ ⟪(D.F r).n, x - D.v r⟫ = D.h r ((D.F r).proj (x - D.v r))) := by
    intro r
    refine ⟨δ, hδ_pos, fun x hX hz => ?_⟩
    let X := (D.F r).proj (x - D.v r)
    let z := ⟪(D.F r).n, x - D.v r⟫
    have hx_ball : x ∈ ball (D.v r) (3 * R) := by
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖x - D.v r‖ ^ 2 = ‖X‖ ^ 2 + z ^ 2 := (D.F r).norm_sq_eq (x - D.v r)
      have hzsq : z ^ 2 < δ ^ 2 := by
        have := mul_self_lt_mul_self (abs_nonneg z) hz
        simpa [sq, sq_abs] using this
      have hXsq : ‖X‖ ^ 2 < δ ^ 2 := by nlinarith only [hX, norm_nonneg X]
      have hδR_sq : 2 * δ ^ 2 < (3 * R) ^ 2 := by nlinarith only [h4δR, hR_pos, hδ_pos]
      have hlt : ‖x - D.v r‖ ^ 2 < (3 * R) ^ 2 := by linarith only [hsq, hzsq, hXsq, hδR_sq]
      nlinarith only [hlt, norm_nonneg (x - D.v r), hR_pos]
    have hψ1 : ψ X = 1 := ψ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hX.le)
    have hX_lt2δ : ‖X‖ < 2 * δ := by linarith
    have hh_lt : |D.h r X| ≤ R / 8 := by
      have h1 := hh_bound r X hX_lt2δ
      have h2 : (c / 4) * ‖X‖ ≤ (1 / 4) * (R / 2) := by nlinarith [norm_nonneg X]
      linarith
    have hrad_sq : R ^ 2 - ‖X‖ ^ 2 ≥ (15 / 16) * R ^ 2 := by
      have h1 : ‖X‖ ≤ R / 4 := by linarith only [hX, h4δR]
      nlinarith only [h1, norm_nonneg X]
    have hrad_pos : R / 2 < Real.sqrt (R ^ 2 - ‖X‖ ^ 2) := by
      have h1 : (R / 2) ^ 2 < R ^ 2 - ‖X‖ ^ 2 := by nlinarith only [hrad_sq, hR_pos]
      rw [← Real.sqrt_sq (by linarith : 0 ≤ R / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    have hdiff_pos : 0 < (z - D.h r X) + Real.sqrt (R ^ 2 - ‖X‖ ^ 2) := by
      have hz_abs : -δ < z := (abs_lt.mp hz).1
      have hh_abs : D.h r X ≤ R / 8 := (abs_le.mp hh_lt).2
      linarith
    have hphi_eq : φ r x =
        ((z - D.h r X) + Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ^ 2 - (Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ^ 2 := by
      have hsq : (Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ^ 2 = R ^ 2 - ‖X‖ ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hrad_sq, hR_pos])
      simp only [φ, obstaclePhi, shearOffset, hψ1, one_mul, hemiHeight, X, z]
      rw [hsq]
      ring
    have hphi_pos_iff : 0 < φ r x ↔ D.h r X < z := by
      rw [hphi_eq]
      have hfac : ((z - D.h r X) + Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ^ 2 -
          (Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ^ 2 =
          (z - D.h r X) * ((z - D.h r X) + 2 * Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) := by ring
      rw [hfac]
      have hsum_pos : 0 < (z - D.h r X) + 2 * Real.sqrt (R ^ 2 - ‖X‖ ^ 2) := by linarith
      constructor
      · intro h; nlinarith only [h, hsum_pos]
      · intro h; exact mul_pos (sub_pos.mpr h) hsum_pos
    have hmem_iff : x ∈ Ω ↔ D.h r X < z := (hlocal_phi r x hx_ball).trans hphi_pos_iff
    refine ⟨hmem_iff, ?_⟩
    constructor
    · intro hxfr
      have hle : φ r x ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hxΩ : x ∈ Ω := (hlocal_phi r x hx_ball).mpr hgt
        have := hxfr.2; rw [hΩ_open.interior_eq] at this; exact this hxΩ
      have hge : 0 ≤ φ r x := by
        by_contra hlt; push Not at hlt
        have hopen_neg : IsOpen {y | φ r y < 0} := isOpen_lt (hφ_cd r).continuous continuous_const
        rcases mem_closure_iff.mp hxfr.1 {y | φ r y < 0} hopen_neg hlt with ⟨y, hy1, hy2⟩
        exact hy2.2 (mem_iUnion.mpr ⟨r, show φ r y ≤ 0 from hy1.le⟩)
      have hφ0 : φ r x = 0 := le_antisymm hle hge
      rw [hphi_eq] at hφ0
      have hfac : (z - D.h r X) * ((z - D.h r X) + 2 * Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) = 0 := by
        linarith
      have hsum_pos : 0 < (z - D.h r X) + 2 * Real.sqrt (R ^ 2 - ‖X‖ ^ 2) := by linarith
      have : z - D.h r X = 0 := (mul_eq_zero.mp hfac).resolve_right hsum_pos.ne'
      linarith
    · intro heq
      have hnotΩ : x ∉ Ω := by rw [hmem_iff]; linarith
      rw [frontier, hΩ_open.interior_eq]
      refine ⟨?_, hnotΩ⟩
      rw [Metric.mem_closure_iff]
      intro ε' hε'
      let s : ℝ := min (ε' / 2) ((δ - |z|) / 2)
      have hs_pos : 0 < s := lt_min (by positivity) (by linarith)
      let y : E d := x + s • (D.F r).n
      have hyX : (D.F r).proj (y - D.v r) = X := by
        have : y - D.v r = (x - D.v r) + s • (D.F r).n := by simp [y]; abel
        rw [this, map_add, map_smul, (D.F r).proj_n, smul_zero, add_zero]
      have hyz : ⟪(D.F r).n, y - D.v r⟫ = z + s := by
        have : y - D.v r = (x - D.v r) + s • (D.F r).n := by simp [y]; abel
        rw [this, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, (D.F r).norm_n]
        simp [z]
      have hy_ball : y ∈ ball (D.v r) (3 * R) := by
        rw [mem_ball, dist_eq_norm]
        have hyz_lt : |z + s| < δ := by
          have hs_le : s ≤ (δ - |z|) / 2 := min_le_right _ _
          have := abs_add_le z s
          rw [abs_of_pos hs_pos] at this
          linarith
        have hsq : ‖y - D.v r‖ ^ 2 = ‖X‖ ^ 2 + (z + s) ^ 2 := by
          rw [← hyX, ← hyz]; exact (D.F r).norm_sq_eq (y - D.v r)
        have h1 : (z + s) ^ 2 < δ ^ 2 := by
          have := mul_self_lt_mul_self (abs_nonneg (z + s)) hyz_lt
          simpa [sq, sq_abs] using this
        have h2 : ‖X‖ ^ 2 < δ ^ 2 := by nlinarith only [hX, norm_nonneg X]
        have hδR_sq : 2 * δ ^ 2 < (3 * R) ^ 2 := by nlinarith only [h4δR, hR_pos, hδ_pos]
        have hlt : ‖y - D.v r‖ ^ 2 < (3 * R) ^ 2 := by linarith only [hsq, h1, h2, hδR_sq]
        nlinarith only [hlt, norm_nonneg (y - D.v r), hR_pos]
      refine ⟨y, ?_, ?_⟩
      · rw [hlocal_phi r y hy_ball]
        have hphi_y : φ r y =
            ((z + s - D.h r X) + Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ^ 2 -
            (Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ^ 2 := by
          have hsq : (Real.sqrt (R ^ 2 - ‖X‖ ^ 2)) ^ 2 = R ^ 2 - ‖X‖ ^ 2 :=
            Real.sq_sqrt (by nlinarith only [hrad_sq, hR_pos])
          simp only [φ, obstaclePhi, hyX, hyz, shearOffset, hψ1, one_mul, hemiHeight]
          rw [hsq]; ring
        have hz_eq : z = D.h r X := heq
        rw [hphi_y, hz_eq]
        have hsr_nn : 0 ≤ Real.sqrt (R ^ 2 - ‖X‖ ^ 2) := Real.sqrt_nonneg _
        have hadd_sub : D.h r X + s - D.h r X = s := by ring
        rw [hadd_sub]
        nlinarith only [hs_pos, hsr_nn]
      · rw [dist_eq_norm]
        have : x - y = (-s) • (D.F r).n := by simp [y]
        rw [this, norm_smul, (D.F r).norm_n, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
        have : s ≤ ε' / 2 := min_le_left _ _
        linarith
  -- Graph defining function and inward normal at each vertex `D.v r`
  have hgraph_grad : ∀ r : Fin m,
      HasGradientAt (fun x => ⟪(D.F r).n, x - D.v r⟫ - D.h r ((D.F r).proj (x - D.v r)))
        (D.F r).n (D.v r) := by
    intro r
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun x : E d => ⟪(D.F r).n, x - D.v r⟫) (innerSL ℝ (D.F r).n) (D.v r) := by
      have h1 : HasFDerivAt (fun x : E d => x - D.v r) (ContinuousLinearMap.id ℝ (E d)) (D.v r) :=
        (hasFDerivAt_id (D.v r)).sub_const (D.v r)
      have h2 := (innerSL ℝ (D.F r).n).hasFDerivAt.comp (D.v r) h1
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    have hproj : HasFDerivAt (fun x : E d => (D.F r).proj (x - D.v r)) (D.F r).proj (D.v r) := by
      have h1 : HasFDerivAt (fun x : E d => x - D.v r) (ContinuousLinearMap.id ℝ (E d)) (D.v r) :=
        (hasFDerivAt_id (D.v r)).sub_const (D.v r)
      have h2 := (D.F r).proj.hasFDerivAt.comp (D.v r) h1
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    have hh0 : HasFDerivAt (D.h r) (0 : E (d - 1) →L[ℝ] ℝ) 0 := by
      rw [← D.hh_fderiv r]; exact ((D.hh_smooth r).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (fun x : E d => D.h r ((D.F r).proj (x - D.v r)))
        (0 : E d →L[ℝ] ℝ) (D.v r) := by
      have h0 : (D.F r).proj (D.v r - D.v r) = 0 := by simp
      have hh0' : HasFDerivAt (D.h r) (0 : E (d - 1) →L[ℝ] ℝ) ((D.F r).proj (D.v r - D.v r)) := by
        rwa [h0]
      have h2 := hh0'.comp (D.v r) hproj
      rwa [ContinuousLinearMap.zero_comp] at h2
    have hsub := hlin.fun_sub hcomp
    rwa [sub_zero] at hsub
  have hv_defines : ∀ r : Fin m, Defines Ω (D.v r)
      (fun x => ⟪(D.F r).n, x - D.v r⟫ - D.h r ((D.F r).proj (x - D.v r))) := by
    intro r
    rcases hgraph_nbhd r with ⟨ε, hε, hnbhd⟩
    refine ⟨by simp [D.hh_zero r], by rw [(hgraph_grad r).gradient, (D.F r).norm_n], ?_⟩
    have hev : ∀ᶠ x in 𝓝 (D.v r), ‖(D.F r).proj (x - D.v r)‖ < ε ∧ |⟪(D.F r).n, x - D.v r⟫| < ε := by
      have hc1 : ContinuousAt (fun x : E d => ‖(D.F r).proj (x - D.v r)‖) (D.v r) := by fun_prop
      have hc2 : ContinuousAt (fun x : E d => |⟪(D.F r).n, x - D.v r⟫|) (D.v r) := by fun_prop
      exact (hc1.eventually (Iio_mem_nhds (by simpa using hε))).and
        (hc2.eventually (Iio_mem_nhds (by simpa using hε)))
    filter_upwards [hev] with x ⟨hx1, hx2⟩
    rw [(hnbhd x hx1 hx2).1]
    simp [sub_pos]
  have hv_normal : ∀ r : Fin m, normal Ω (D.v r) = (D.F r).n := by
    intro r
    have hg_cd : ContDiff ℝ (∞ : ℕ∞ω)
        (fun x => ⟪(D.F r).n, x - D.v r⟫ - D.h r ((D.F r).proj (x - D.v r))) := by
      have h1 : ContDiff ℝ (∞ : ℕ∞ω) (fun x : E d => ⟪(D.F r).n, x - D.v r⟫) :=
        contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
      have h2 : ContDiff ℝ (∞ : ℕ∞ω) (fun x : E d => D.h r ((D.F r).proj (x - D.v r))) :=
        (D.hh_smooth r).comp ((D.F r).proj.contDiff.comp (contDiff_id.sub contDiff_const))
      exact h1.sub h2
    rw [defines_normal_eq (hv_defines r) (hg_cd.contDiffAt.of_le (by simp)), (hgraph_grad r).gradient]
  -- Orbit segments stay in `Ω`, giving `flight`, `First`, `Transverse`, `B`, and `fixed Ω q`
  have horbit_step : ∀ k : Fin q, D.orbitState k ∈ sectionSpace Ω ∧
      flight Ω (D.orbitState k) = D.segLen k ∧
      First Ω (D.orbitState k) ∧
      Transverse Ω (D.orbitState k) ∧
      B Ω (D.orbitState k) = D.orbitState (D.nxt k) := by
    intro k
    have hsec : D.orbitState k ∈ sectionSpace Ω := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [orbitState] using hv_mem_fr (D.idx k)
      · simpa [orbitState] using D.norm_segDir k
      · simpa [orbitState, hv_normal, segDir, segLen, nxt] using (D.hinward k).1
    have hopen_seg : ∀ t ∈ Ioo (0 : ℝ) (D.segLen k), ray (D.orbitState k) t ∈ Ω := by
      intro t ⟨ht0, htL⟩
      let x : E d := D.v (D.idx k) + t • D.segDir k
      change x ∈ Ω
      refine ⟨?_, ?_⟩
      · let α : ℝ := t / D.segLen k
        have hα0 : 0 ≤ α := div_nonneg ht0.le (D.segLen_pos k).le
        have hα1 : α ≤ 1 := (div_le_one (D.segLen_pos k)).mpr htL.le
        have hx_conv : x = (1 - α) • D.v (D.idx k) + α • D.v (D.idx (D.nxt k)) := by
          have h1 : t • D.segDir k = α • (D.v (D.idx (D.nxt k)) - D.v (D.idx k)) := by
            simp only [segDir, α, smul_smul, div_eq_mul_inv]
          simp only [x, h1, smul_sub, sub_smul, one_smul]
          abel
        have h1 : D.v (D.idx k) ∈ ball (0 : E d) M := by
          rw [mem_ball_zero_iff]; linarith [hv_norm_le (D.idx k)]
        have h2 : D.v (D.idx (D.nxt k)) ∈ ball (0 : E d) M := by
          rw [mem_ball_zero_iff]; linarith [hv_norm_le (D.idx (D.nxt k))]
        rw [hx_conv]
        exact convex_ball (0 : E d) M h1 h2 (by linarith) hα0 (by ring)
      · simp only [mem_iUnion, not_exists]
        intro r hxr
        by_cases hr1 : r = D.idx k
        · subst hr1
          have hsub : x - D.v (D.idx k) = t • D.segDir k := by simp [x]
          have hz : ⟪(D.F (D.idx k)).n, x - D.v (D.idx k)⟫ ≥ c * t := by
            rw [hsub, inner_smul_right]
            have h1 := (hc_inw k).1
            nlinarith only [h1, ht0]
          have hX_norm : ‖(D.F (D.idx k)).proj (x - D.v (D.idx k))‖ ≤ t := by
            have hsq := (D.F (D.idx k)).norm_sq_eq (x - D.v (D.idx k))
            have hns : ‖x - D.v (D.idx k)‖ = t := by
              rw [hsub, norm_smul, D.norm_segDir k, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
            rw [hns] at hsq
            nlinarith only [hsq, ht0, sq_nonneg ⟪(D.F (D.idx k)).n, x - D.v (D.idx k)⟫,
              norm_nonneg ((D.F (D.idx k)).proj (x - D.v (D.idx k)))]
          have hw_le : shearOffset R ψ (D.h (D.idx k)) ((D.F (D.idx k)).proj (x - D.v (D.idx k))) ≤ (c / 2) * t := by
            calc shearOffset R ψ (D.h (D.idx k)) ((D.F (D.idx k)).proj (x - D.v (D.idx k)))
                ≤ |shearOffset R ψ (D.h (D.idx k)) ((D.F (D.idx k)).proj (x - D.v (D.idx k)))| := le_abs_self _
              _ ≤ (c / 2) * ‖(D.F (D.idx k)).proj (x - D.v (D.idx k))‖ := hw_lin _ _
              _ ≤ (c / 2) * t := by nlinarith only [hc_pos, hX_norm]
          have hpos_phi : 0 < φ (D.idx k) x := by
            unfold φ obstaclePhi
            have hgt : R < ⟪(D.F (D.idx k)).n, x - D.v (D.idx k)⟫ -
                shearOffset R ψ (D.h (D.idx k)) ((D.F (D.idx k)).proj (x - D.v (D.idx k))) + R := by
              nlinarith only [hz, hw_le, hc_pos, ht0]
            nlinarith only [hgt, hR_pos, sq_nonneg ‖(D.F (D.idx k)).proj (x - D.v (D.idx k))‖]
          exact not_le_of_gt hpos_phi hxr
        · by_cases hr2 : r = D.idx (D.nxt k)
          · subst hr2
            let s : ℝ := D.segLen k - t
            have hs0 : 0 < s := sub_pos.mpr htL
            have hsub : x - D.v (D.idx (D.nxt k)) = s • (-D.segDir k) := by
              have hend := D.seg_end k
              simp only [x, s, smul_neg, sub_smul]
              rw [← hend]
              abel
            have hz : ⟪(D.F (D.idx (D.nxt k))).n, x - D.v (D.idx (D.nxt k))⟫ ≥ c * s := by
              rw [hsub, inner_smul_right]
              have h1 := (hc_inw k).2
              nlinarith only [h1, hs0]
            have hX_norm : ‖(D.F (D.idx (D.nxt k))).proj (x - D.v (D.idx (D.nxt k)))‖ ≤ s := by
              have hsq := (D.F (D.idx (D.nxt k))).norm_sq_eq (x - D.v (D.idx (D.nxt k)))
              have hns : ‖x - D.v (D.idx (D.nxt k))‖ = s := by
                rw [hsub, norm_smul, norm_neg, D.norm_segDir k, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
              rw [hns] at hsq
              nlinarith only [hsq, hs0, sq_nonneg ⟪(D.F (D.idx (D.nxt k))).n, x - D.v (D.idx (D.nxt k))⟫,
                norm_nonneg ((D.F (D.idx (D.nxt k))).proj (x - D.v (D.idx (D.nxt k))))]
            have hw_le : shearOffset R ψ (D.h (D.idx (D.nxt k)))
                ((D.F (D.idx (D.nxt k))).proj (x - D.v (D.idx (D.nxt k)))) ≤ (c / 2) * s := by
              calc shearOffset R ψ (D.h (D.idx (D.nxt k)))
                    ((D.F (D.idx (D.nxt k))).proj (x - D.v (D.idx (D.nxt k))))
                  ≤ |shearOffset R ψ (D.h (D.idx (D.nxt k)))
                    ((D.F (D.idx (D.nxt k))).proj (x - D.v (D.idx (D.nxt k))))| := le_abs_self _
                _ ≤ (c / 2) * ‖(D.F (D.idx (D.nxt k))).proj (x - D.v (D.idx (D.nxt k)))‖ := hw_lin _ _
                _ ≤ (c / 2) * s := by nlinarith only [hc_pos, hX_norm]
            have hpos_phi : 0 < φ (D.idx (D.nxt k)) x := by
              unfold φ obstaclePhi
              have hgt : R < ⟪(D.F (D.idx (D.nxt k))).n, x - D.v (D.idx (D.nxt k))⟫ -
                  shearOffset R ψ (D.h (D.idx (D.nxt k)))
                    ((D.F (D.idx (D.nxt k))).proj (x - D.v (D.idx (D.nxt k)))) + R := by
                nlinarith only [hz, hw_le, hc_pos, hs0]
              nlinarith only [hgt, hR_pos, sq_nonneg ‖(D.F (D.idx (D.nxt k))).proj (x - D.v (D.idx (D.nxt k)))‖]
            exact not_le_of_gt hpos_phi hxr
          · have hsep := hseg_sep k r hr1 hr2 t ⟨ht0.le, htL.le⟩
            have hxball := mem_ball.mp (hK_sub_ball r hxr)
            rw [dist_eq_norm] at hxball
            change ‖x - D.v r‖ < 3 * (d_sep / 10) at hxball
            linarith
    have hfr_end : ray (D.orbitState k) (D.segLen k) ∈ frontier Ω := by
      show D.v (D.idx k) + D.segLen k • D.segDir k ∈ frontier Ω
      rw [D.seg_end k]
      exact hv_mem_fr (D.idx (D.nxt k))
    have ⟨hfl, hfirst⟩ := flight_and_first_of_witness hΩ_open (D.segLen_pos k) hfr_end hopen_seg
    have himp : impact Ω (D.orbitState k) = D.v (D.idx (D.nxt k)) := by
      rw [impact, hfl, ray]
      simp only [orbitState, pos_state, vel_state]
      exact D.seg_end k
    have htrans : Transverse Ω (D.orbitState k) := by
      refine ⟨hfirst, ?_⟩
      rw [himp, hv_normal (D.idx (D.nxt k))]
      have hpos : 0 < ⟪(D.F (D.idx (D.nxt k))).n, -D.segDir k⟫ := by
        simpa [segDir, segLen, nxt] using (D.hinward k).2
      rw [inner_neg_right] at hpos
      simpa [orbitState] using (neg_pos.mp hpos)
    have hB : B Ω (D.orbitState k) = D.orbitState (D.nxt k) := by
      apply state_ext
      · rw [B, pos_state, himp]; rfl
      · rw [B, vel_state, himp, hv_normal (D.idx (D.nxt k))]
        change reflect (D.F (D.idx (D.nxt k))).n (D.segDir k) = D.segDir (D.nxt k)
        simpa [segDir, segLen, nxt] using D.hrefl k
    exact ⟨hsec, hfl, hfirst, htrans, hB⟩
  have hiter : ∀ n : ℕ, (B Ω)^[n] (D.orbitState ⟨0, by have := D.hq; omega⟩) =
      D.orbitState ⟨n % q, Nat.mod_lt _ (by have := D.hq; omega)⟩ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, (horbit_step _).2.2.2.2]
      congr 1
      ext
      simp [nxt, Nat.add_mod]
  have hfix : D.orbitState ⟨0, by have := D.hq; omega⟩ ∈ fixed Ω q := by
    refine ⟨⟨(horbit_step _).1, ?_⟩, ?_⟩
    · intro j _
      rw [hiter j]
      exact (horbit_step _).2.2.2.1
    · rw [hiter q]
      congr 1
      ext
      simp
  exact ⟨Ω, hΩ_domain, hv_mem_fr, hv_defines, hv_normal, hgraph_nbhd, horbit_step, hiter, hfix⟩

end RealizationData

end Ivrii.AppendixA
