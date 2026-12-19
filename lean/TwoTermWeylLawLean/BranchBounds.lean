module

public import TwoTermWeylLawLean.JetBoundAlgebra
public import TwoTermWeylLawLean.BranchTrial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

variable {d q n k : ℕ}

theorem invBound_poly (m C E : ℕ) (hC : 1 ≤ C) :
    ∃ C' E' : ℕ, 1 ≤ C' ∧ ∀ U : ℝ, 1 ≤ U →
      invBound m U ((C : ℝ) * U ^ E) ≤ (C' : ℝ) * U ^ E' := by
  induction m with
  | zero =>
    refine ⟨1,1,le_rfl,fun U _ => ?_⟩
    simp [invBound]
  | succ m ih =>
    obtain ⟨C₁,E₁,hC₁,h1⟩ := ih
    have hpos : 1 ≤ 2 ^ (2 * m) * C₁ ^ 2 * C :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine ⟨2 ^ (2 * m) * C₁ ^ 2 * C,2 * E₁ + E,hpos,fun U hU => ?_⟩
    change 2 ^ (2 * m) * (invBound m U ((C : ℝ) * U ^ E)) ^ 2 * ((C : ℝ) * U ^ E) ≤ _
    have hi0 : 0 ≤ invBound m U ((C : ℝ) * U ^ E) := by
      have hB : (1 : ℝ) ≤ (C : ℝ) * U ^ E := by
        have hC' : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
        have hp : (1 : ℝ) ≤ U ^ E := one_le_pow₀ hU
        nlinarith
      exact (zero_le_one.trans hU).trans (invBound_ge hU hB m)
    have hsq : (invBound m U ((C : ℝ) * U ^ E)) ^ 2 ≤ ((C₁ : ℝ) * U ^ E₁) ^ 2 :=
      pow_le_pow_left₀ hi0 (h1 U hU) 2
    calc
      2 ^ (2 * m) * (invBound m U ((C : ℝ) * U ^ E)) ^ 2 * ((C : ℝ) * U ^ E)
          ≤ 2 ^ (2 * m) * ((C₁ : ℝ) * U ^ E₁) ^ 2 * ((C : ℝ) * U ^ E) := by
            gcongr
      _ = ((2 ^ (2 * m) * C₁ ^ 2 * C : ℕ) : ℝ) * U ^ (2 * E₁ + E) := by
            push_cast
            rw [pow_add,mul_pow,← pow_mul,mul_comm E₁ 2]
            ring

theorem compBound_poly (d m C₁ E₁ C₂ E₂ : ℕ) (hd : 1 ≤ d) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C' E' : ℕ, 1 ≤ C' ∧ ∀ U : ℝ, 1 ≤ U →
      compBound d m ((C₁ : ℝ) * U ^ E₁) ((C₂ : ℝ) * U ^ E₂) ≤ (C' : ℝ) * U ^ E' := by
  induction m with
  | zero =>
    exact ⟨C₁,E₁,hC₁,fun _ _ => le_rfl⟩
  | succ m ih =>
    obtain ⟨C',E',hC',h1⟩ := ih
    have hpos : 1 ≤ d * (2 ^ m * C' * C₂) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine ⟨d * (2 ^ m * C' * C₂),E' + E₂,hpos,fun U hU => ?_⟩
    change (d : ℝ) * (2 ^ m * compBound d m ((C₁ : ℝ) * U ^ E₁) ((C₂ : ℝ) * U ^ E₂) *
      ((C₂ : ℝ) * U ^ E₂)) ≤ _
    calc
      (d : ℝ) * (2 ^ m * compBound d m ((C₁ : ℝ) * U ^ E₁) ((C₂ : ℝ) * U ^ E₂) *
          ((C₂ : ℝ) * U ^ E₂))
          ≤ (d : ℝ) * (2 ^ m * ((C' : ℝ) * U ^ E') * ((C₂ : ℝ) * U ^ E₂)) := by
            gcongr
            exact h1 U hU
      _ = ((d * (2 ^ m * C' * C₂) : ℕ) : ℝ) * U ^ (E' + E₂) := by
            push_cast
            rw [pow_add]
            ring

theorem poly_const_le_pow {U : ℝ} (hU : 2 ≤ U) (C E : ℕ) :
    (C : ℝ) * U ^ E ≤ U ^ (C + E) := by
  have hC : (C : ℝ) ≤ U ^ C := by
    have h1 : (C : ℝ) ≤ (2 : ℝ) ^ C := by exact_mod_cast (Nat.lt_two_pow_self (n := C)).le
    have h2 : (2 : ℝ) ^ C ≤ U ^ C := pow_le_pow_left₀ (by norm_num) hU C
    exact h1.trans h2
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) E)

theorem bounded_clm_coord {L : V k →L[ℝ] ℝ} {x : V k} {B : ℝ}
    (h0 : |L x| ≤ B) (h1 : ∀ a : Fin k, |L (axis a)| ≤ B) (m : ℕ) :
    bounded (fun w => L w) x m B := by
  cases m with
  | zero => exact bounded_zero_iff.mpr h0
  | succ m =>
    rw [bounded_succ_iff L.contDiff.contDiffAt]
    refine ⟨h0,fun a => ?_⟩
    have hev : (fun w => fderiv ℝ (fun u => L u) w (axis a)) =ᶠ[𝓝 x] fun _ => L (axis a) :=
      Eventually.of_forall fun w => by
        change fderiv ℝ L w (axis a) = L (axis a)
        rw [L.fderiv]
    exact (bounded_congr hev).mpr (bounded_const (h1 a))

theorem abs_coord_axis (a : Fin k) (r : ℕ) : |coord (axis a) r| ≤ 1 := by
  unfold coord
  split
  · rename_i hr
    have h1 : |axis a ⟨r,hr⟩| ≤ ‖axis a‖ := by
      simpa using PiLp.norm_apply_le (axis a) ⟨r,hr⟩
    have h2 : ‖axis a‖ = 1 := by simp [axis]
    linarith
  · simp

theorem bounded_position (z : Input d) {U : ℝ} (hz : ‖position d z‖ ≤ U) (hU : 1 ≤ U)
    (j : Fin d) (m : ℕ) :
    bounded (fun w => position d w j) z m U := by
  let L : Input d →L[ℝ] ℝ := (EuclideanSpace.proj j).comp (posMap d)
  have heq : (fun w => position d w j) = fun w => L w := by
    funext w; simp [L,position_eq]
  rw [heq]
  apply bounded_clm_coord
  · have h1 : |L z| ≤ ‖position d z‖ := by
      rw [← congrFun heq z]
      simpa using PiLp.norm_apply_le (position d z) j
    exact h1.trans hz
  · intro a
    have hL : L (axis a) = coord (axis a) j.val := by
      change (posMap d (axis a)) j = _
      rw [posMap,block_apply,zero_add]
    rw [hL]
    exact (abs_coord_axis a j.val).trans hU

theorem bounded_slope (z : Input d) {U : ℝ} (hs : ‖slope d z‖ ≤ U) (hU : 1 ≤ U)
    (j : Fin (d-1)) (m : ℕ) :
    bounded (fun w => slope d w j) z m U := by
  let L : Input d →L[ℝ] ℝ := (EuclideanSpace.proj j).comp (slopeMap d)
  have heq : (fun w => slope d w j) = fun w => L w := by
    funext w; simp [L,slope_eq]
  rw [heq]
  apply bounded_clm_coord
  · have h1 : |L z| ≤ ‖slope d z‖ := by
      rw [← congrFun heq z]
      simpa using PiLp.norm_apply_le (slope d z) j
    exact h1.trans hs
  · intro a
    have hL : L (axis a) = coord (axis a) (d + j.val) := by
      change (slopeMap d (axis a)) j = _
      rw [slopeMap,block_apply]
    rw [hL]
    exact (abs_coord_axis a (d + j.val)).trans hU

theorem initial_compact_bound (hd : 2 ≤ d) (m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ ξ : V (d-1), ‖ξ‖ ≤ 2 * Real.sqrt d →
      ∀ j : Fin d, bounded (fun η => initial (d := d) η j) ξ m (C : ℝ) := by
  have hK : IsCompact (closedBall (0 : V (d-1)) (2 * Real.sqrt d)) := isCompact_closedBall _ _
  have hne : (closedBall (0 : V (d-1)) (2 * Real.sqrt d)).Nonempty :=
    ⟨0,mem_closedBall_self (by positivity)⟩
  have hbound : ∀ (j : Fin d) (h : Fin (m+1)) (I : Fin h.val → Fin (d-1)),
      ∃ B : ℝ, ∀ ξ ∈ closedBall (0 : V (d-1)) (2 * Real.sqrt d),
        |partialAt (fun η => initial (d := d) η j) ξ h.val I| ≤ B := by
    intro j h I
    have hs : ContDiff ℝ ∞ (fun η : V (d-1) => initial (d := d) η j) :=
      (EuclideanSpace.proj j).contDiff.comp (initial_smooth (by omega))
    have hc : Continuous (fun ξ : V (d-1) =>
        |partialAt (fun η => initial (d := d) η j) ξ h.val I|) := by
      unfold partialAt
      have hc1 : Continuous (iteratedFDeriv ℝ h.val (fun η : V (d-1) => initial (d := d) η j)) :=
        (hs.of_le (m := (h.val : ℕ)) (by simp)).continuous_iteratedFDeriv le_rfl
      exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin h.val => V (d-1)) ℝ
        (fun i => axis (I i))).continuous).comp hc1).abs
    obtain ⟨ξ₀,_,hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
    exact ⟨|partialAt (fun η => initial (d := d) η j) ξ₀ h.val I|,fun ξ hξ => hmax hξ⟩
  choose B hB using hbound
  let M : ℝ := ∑ j : Fin d, ∑ h : Fin (m+1), ∑ I : Fin h.val → Fin (d-1), max (B j h I) 0
  obtain ⟨C,hC⟩ := exists_nat_gt (max M 1)
  refine ⟨C,by exact_mod_cast (lt_of_le_of_lt (le_max_right M 1) hC).le,fun ξ hξ j h hh I => ?_⟩
  have hξ' : ξ ∈ closedBall (0 : V (d-1)) (2 * Real.sqrt d) := by
    simpa [mem_closedBall,dist_zero_right] using hξ
  have h1 : |partialAt (fun η => initial (d := d) η j) ξ h I| ≤ max (B j ⟨h,Nat.lt_succ_of_le hh⟩ I) 0 :=
    (hB j ⟨h,Nat.lt_succ_of_le hh⟩ I ξ hξ').trans (le_max_left _ _)
  have h2 : max (B j ⟨h,Nat.lt_succ_of_le hh⟩ I) 0 ≤ M := by
    have hnn : ∀ j' h' I', 0 ≤ max (B j' h' I') 0 := fun _ _ _ => le_max_right _ _
    have hs1 : max (B j ⟨h,Nat.lt_succ_of_le hh⟩ I) 0 ≤
        ∑ I' : Fin h → Fin (d-1), max (B j ⟨h,Nat.lt_succ_of_le hh⟩ I') 0 :=
      Finset.single_le_sum (f := fun I' => max (B j ⟨h,Nat.lt_succ_of_le hh⟩ I') 0)
        (fun I' _ => hnn j _ I') (Finset.mem_univ I)
    have hs2 : (∑ I' : Fin h → Fin (d-1), max (B j ⟨h,Nat.lt_succ_of_le hh⟩ I') 0) ≤
        ∑ h' : Fin (m+1), ∑ I' : Fin h'.val → Fin (d-1), max (B j h' I') 0 :=
      Finset.single_le_sum (f := fun h' : Fin (m+1) => ∑ I' : Fin h'.val → Fin (d-1), max (B j h' I') 0)
        (fun h' _ => Finset.sum_nonneg fun I' _ => hnn j h' I')
        (Finset.mem_univ ⟨h,Nat.lt_succ_of_le hh⟩)
    have hs3 : (∑ h' : Fin (m+1), ∑ I' : Fin h'.val → Fin (d-1), max (B j h' I') 0) ≤ M :=
      Finset.single_le_sum (f := fun j' : Fin d =>
          ∑ h' : Fin (m+1), ∑ I' : Fin h'.val → Fin (d-1), max (B j' h' I') 0)
        (fun j' _ => Finset.sum_nonneg fun h' _ =>
          Finset.sum_nonneg fun I' _ => hnn j' h' I') (Finset.mem_univ j)
    exact hs1.trans (hs2.trans hs3)
  exact h1.trans (h2.trans ((le_max_left M 1).trans hC.le))

theorem gradient_coord_eq {r : V d → ℝ} {y : V d} (j : Fin d) :
    gradient r y j = fderiv ℝ r y (axis j) := by
  have h1 : ⟪gradient r y,axis j⟫ = gradient r y j := by
    rw [real_inner_comm,axis,EuclideanSpace.inner_single_left]
    simp
  have h2 : ⟪gradient r y,axis j⟫ = fderiv ℝ r y (axis j) := by
    simp [gradient,InnerProductSpace.toDual_symm_apply]
  exact h1.symm.trans h2

/-- Pointwise coordinate smoothness from vector smoothness. -/
theorem coord_smooth {F : Input d → V d} {z : Input d} (hF : ContDiffAt ℝ ∞ F z) (j : Fin d) :
    ContDiffAt ℝ ∞ (fun w => F w j) z := by
  change ContDiffAt ℝ ∞ (EuclideanSpace.proj j ∘ F) z
  exact (EuclideanSpace.proj j).contDiff.contDiffAt.comp z hF

/-- Single-order implicit differentiation bound for `l` given `r (Q + l • u) = 0`. -/
theorem implicit_l_succ (m : ℕ) {z : Input d} {U Bq Bu Bl Bg Bdi : ℝ}
    {r : V d → ℝ} {Q u P : Input d → V d} {l : Input d → ℝ}
    (hU : 1 ≤ U)
    (hr : ContDiff ℝ ∞ r) (hQ : ContDiffAt ℝ ∞ Q z) (hu : ContDiffAt ℝ ∞ u z)
    (hl : ContDiffAt ℝ ∞ l z) (hP : ContDiffAt ℝ ∞ P z)
    (hloc : ∀ᶠ w in 𝓝 z, r (P w) = 0 ∧ P w = Q w + l w • u w)
    (hl0 : |l z| ≤ U)
    (hQ_b : ∀ j : Fin d, bounded (fun w => Q w j) z (m+1) Bq)
    (hu_b : ∀ j : Fin d, bounded (fun w => u w j) z (m+1) Bu)
    (hl_b : bounded l z m Bl)
    (hg_b : ∀ j : Fin d, bounded (fun w => fderiv ℝ r (P w) (axis j)) z m Bg)
    (hDlo : U⁻¹ ≤ |⟪u z,gradient r (P z)⟫|)
    (hDinv_b : bounded (fun w => (∑ j : Fin d, u w j * fderiv ℝ r (P w) (axis j))⁻¹) z m Bdi) :
    bounded l z (m+1) (max U (2 ^ m * Bdi * ((d : ℝ) * (2 ^ m * Bg * (Bq + 2 ^ m * Bl * Bu))))) := by
  let gj : Fin d → Input d → ℝ := fun j w => fderiv ℝ r (P w) (axis j)
  have hgj_s : ∀ j : Fin d, ContDiffAt ℝ ∞ (gj j) z := fun j =>
    ((hr.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).comp z hP
  let D : Input d → ℝ := fun w => ∑ j : Fin d, u w j * gj j w
  have hDs : ContDiffAt ℝ ∞ D z :=
    ContDiffAt.sum fun j _ => (coord_smooth hu j).mul (hgj_s j)
  have hDeq : ∀ w, D w = ⟪u w,gradient r (P w)⟫ := fun w => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [D,gj,dotProduct,star_trivial]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gradient_coord_eq j,mul_comm]
  have hDz_ne : D z ≠ 0 := by
    intro h0
    rw [hDeq z] at h0
    rw [h0,abs_zero] at hDlo
    have : (0 : ℝ) < U⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hDinv_s : ContDiffAt ℝ ∞ (fun w => (D w)⁻¹) z := hDs.inv hDz_ne
  rw [bounded_succ_iff hl]
  refine ⟨hl0.trans (le_max_left _ _),fun a => ?_⟩
  let dQ : Fin d → Input d → ℝ := fun j w => fderiv ℝ (fun v => Q v j) w (axis a)
  let du : Fin d → Input d → ℝ := fun j w => fderiv ℝ (fun v => u v j) w (axis a)
  have hdQ_s : ∀ j, ContDiffAt ℝ ∞ (dQ j) z := fun j =>
    ((coord_smooth hQ j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hdu_s : ∀ j, ContDiffAt ℝ ∞ (du j) z := fun j =>
    ((coord_smooth hu j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  let Na : Input d → ℝ := fun w => -(∑ j : Fin d, gj j w * (dQ j w + l w * du j w))
  have hNas : ContDiffAt ℝ ∞ Na z :=
    ContDiffAt.neg (ContDiffAt.sum fun j _ => (hgj_s j).mul ((hdQ_s j).add (hl.mul (hdu_s j))))
  have hev_eq : (fun w => fderiv ℝ l w (axis a)) =ᶠ[𝓝 z] fun w => (D w)⁻¹ * Na w := by
    have hrz : (fun w => r (P w)) =ᶠ[𝓝 z] fun _ => 0 := hloc.mono fun w hw => hw.1
    have hPeq : P =ᶠ[𝓝 z] fun w => Q w + l w • u w := hloc.mono fun w hw => hw.2
    have hDne : ∀ᶠ w in 𝓝 z, D w ≠ 0 := hDs.continuousAt.eventually_ne hDz_ne
    have hPd := ((hP.of_le (m := (1 : ℕ)) (by simp)).eventually (by simp)).mono fun _ hw =>
      hw.differentiableAt one_ne_zero
    have hQd := ((hQ.of_le (m := (1 : ℕ)) (by simp)).eventually (by simp)).mono fun _ hw =>
      hw.differentiableAt one_ne_zero
    have hud := ((hu.of_le (m := (1 : ℕ)) (by simp)).eventually (by simp)).mono fun _ hw =>
      hw.differentiableAt one_ne_zero
    have hld := eventually_diff1 hl
    filter_upwards [hrz.fderiv (𝕜 := ℝ),hPeq.fderiv (𝕜 := ℝ),hDne,hPd,hQd,hud,hld] with
        w hfd hPfd hwD hwP hwQ hwu hwl
    have hzero : fderiv ℝ r (P w) (fderiv ℝ P w (axis a)) = 0 := by
      have hv := DFunLike.congr_fun hfd (axis a)
      rw [(hasFDerivAt_const (0 : ℝ) w).fderiv] at hv
      have hcomp := ((hr.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp w
        hwP.hasFDerivAt).fderiv
      change fderiv ℝ (r ∘ P) w (axis a) = 0 at hv
      rwa [hcomp,ContinuousLinearMap.comp_apply] at hv
    have hexp : fderiv ℝ r (P w) (fderiv ℝ P w (axis a)) =
        ∑ j : Fin d, gj j w * (fderiv ℝ P w (axis a) j) := by
      conv_lhs => rw [← axis_expansion (fderiv ℝ P w (axis a))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,smul_eq_mul,mul_comm]
    rw [hexp] at hzero
    have hcoord : ∀ j : Fin d, fderiv ℝ P w (axis a) j =
        dQ j w + fderiv ℝ l w (axis a) * u w j + l w * du j w := by
      intro j
      have hadd := (hwQ.hasFDerivAt.add (hwl.hasFDerivAt.smul hwu.hasFDerivAt)).fderiv
      have hP' := congrArg (fun L : Input d →L[ℝ] V d => L (axis a) j) (hPfd.trans hadd)
      have hQj : HasFDerivAt (fun v => Q v j) ((EuclideanSpace.proj j).comp (fderiv ℝ Q w)) w := by
        change HasFDerivAt (EuclideanSpace.proj j ∘ Q) _ w
        exact (EuclideanSpace.proj j).hasFDerivAt.comp w hwQ.hasFDerivAt
      have huj : HasFDerivAt (fun v => u v j) ((EuclideanSpace.proj j).comp (fderiv ℝ u w)) w := by
        change HasFDerivAt (EuclideanSpace.proj j ∘ u) _ w
        exact (EuclideanSpace.proj j).hasFDerivAt.comp w hwu.hasFDerivAt
      have hQeq : dQ j w = (fderiv ℝ Q w (axis a)) j := by simp [dQ,hQj.fderiv]
      have hueq : du j w = (fderiv ℝ u w (axis a)) j := by simp [du,huj.fderiv]
      rw [hQeq,hueq]
      change (fderiv ℝ P w (axis a)) j = _
      rw [hP']
      change (fderiv ℝ Q w (axis a)) j +
        (l w * (fderiv ℝ u w (axis a)) j + fderiv ℝ l w (axis a) * u w j) = _
      ring
    have hlin : D w * fderiv ℝ l w (axis a) - Na w = 0 := by
      simp only [D,Na,sub_neg_eq_add,Finset.sum_mul,← Finset.sum_add_distrib]
      rw [← hzero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoord j]
      ring
    have heq := sub_eq_zero.mp hlin
    calc
      fderiv ℝ l w (axis a) = (D w)⁻¹ * (D w * fderiv ℝ l w (axis a)) := by
        rw [← mul_assoc,inv_mul_cancel₀ hwD,one_mul]
      _ = (D w)⁻¹ * Na w := by rw [heq]
  have hNab : bounded Na z m ((d : ℝ) * (2 ^ m * Bg * (Bq + 2 ^ m * Bl * Bu))) := by
    have hsum := bounded_sum Finset.univ
      (fun j w => gj j w * (dQ j w + l w * du j w))
      (fun _ => 2 ^ m * Bg * (Bq + 2 ^ m * Bl * Bu))
      (fun j _ => (hgj_s j).mul ((hdQ_s j).add (hl.mul (hdu_s j))))
      (fun j _ => by
        have hdQb := ((bounded_succ_iff (coord_smooth hQ j)).mp (hQ_b j)).2 a
        have hdub := ((bounded_succ_iff (coord_smooth hu j)).mp (hu_b j)).2 a
        exact bounded_mul (hgj_s j) ((hdQ_s j).add (hl.mul (hdu_s j))) (hg_b j)
          (bounded_add (hdQ_s j) (hl.mul (hdu_s j)) hdQb
            (bounded_mul hl (hdu_s j) hl_b hdub)))
    have hneg := bounded_neg (ContDiffAt.sum fun j _ =>
      (hgj_s j).mul ((hdQ_s j).add (hl.mul (hdu_s j)))) hsum
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hneg
    exact hneg
  exact (bounded_congr hev_eq).mpr (bounded_mono (le_max_right _ _)
    (bounded_mul hDinv_s hNas hDinv_b hNab))

/-- Polynomial bound for one reflection step `(Q, u) ↦ (l, P, u')`. -/
theorem box_step_all (hd : 2 ≤ d) (i : ℕ) (hi : i ∈ Icc 1 q)
    (CQ EQ Cu Eu : ℕ) (hCQ : 1 ≤ CQ) (hCu : 1 ≤ Cu)
    (hQ : ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U → ∀ T : Branch d, box T q n U →
      ∀ j : Fin d, bounded (fun w => (if i = 1 then position d w else T.P (i-1) w) j)
        T.z (n+1) ((CQ : ℝ) * U ^ EQ))
    (hu : ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U → ∀ T : Branch d, box T q n U →
      ∀ j : Fin d, bounded (fun w => T.u (i-1) w j) T.z (n+1) ((Cu : ℝ) * U ^ Eu))
    (hQs : ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U → ∀ T : Branch d, box T q n U →
      ContDiffAt ℝ ∞ (fun w => if i = 1 then position d w else T.P (i-1) w) T.z) :
    (∃ Cl El CP EP Cu' Eu' : ℕ, 1 ≤ Cl ∧ 1 ≤ CP ∧ 1 ≤ Cu' ∧
      ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U → ∀ T : Branch d, box T q n U →
        bounded (T.l (i-1)) T.z (n+1) ((Cl : ℝ) * U ^ El) ∧
        (∀ j : Fin d, bounded (fun w => T.P i w j) T.z (n+1) ((CP : ℝ) * U ^ EP)) ∧
        (∀ j : Fin d, bounded (fun w => T.u i w j) T.z (n+1) ((Cu' : ℝ) * U ^ Eu'))) := by
  have hl_all : ∀ m ≤ n + 1, ∃ Cl El : ℕ, 1 ≤ Cl ∧
      ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U → ∀ T : Branch d, box T q n U →
        bounded (T.l (i-1)) T.z m ((Cl : ℝ) * U ^ El) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨1,1,le_rfl,fun U hU T hB => ?_⟩
      rw [bounded_zero_iff]
      have hstep := hB.2.2.2 i hi
      have hUpos : 0 < U := by
        have : (100 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 100 ≤ 100 + d + q + n by omega)) hU
        linarith
      rw [abs_of_nonneg ((inv_pos.mpr hUpos).le.trans hstep.2.2.2.2.1)]
      simpa using hstep.2.2.2.2.2.1
    | succ m ih =>
      obtain ⟨Cl,El,hCl,hl⟩ := ih (Nat.le_of_succ_le hm)
      let CPm := CQ + 2 ^ m * Cl * Cu
      let EPm := max EQ (El + Eu)
      have hCPm : 1 ≤ CPm := by omega
      obtain ⟨Cg,Eg,hCg,hg_poly⟩ := compBound_poly d m 1 1 CPm EPm (by omega) le_rfl hCPm
      let CD := d * (2 ^ m * Cu * Cg)
      let ED := Eu + Eg
      have hCD : 1 ≤ CD := Nat.one_le_iff_ne_zero.mpr (by positivity)
      obtain ⟨Ci,Ei,hCi,hi_poly⟩ := invBound_poly m CD ED hCD
      let Cnext := max 1 (2 ^ m * Ci * (d * (2 ^ m * Cg * (CQ + 2 ^ m * Cl * Cu))))
      let Enext := max 1 (Ei + (Eg + max EQ (El + Eu)))
      refine ⟨Cnext,Enext,le_max_left _ _,fun U hU T hB => ?_⟩
      have hU1 : 1 ≤ U := le_trans (by exact_mod_cast (show 1 ≤ 100 + d + q + n by omega)) hU
      have hstep := hB.2.2.2 i hi
      have hQ_s := hQs U hU T hB
      have hu_s := hB.u_smooth (by omega) (i-1) ((Nat.sub_le i 1).trans hi.2)
      have hl_s := hstep.2.2.2.2.2.2.2.1
      have hP_s := hstep.2.2.2.2.2.2.2.2.1
      have hlm := hl U hU T hB
      have hQm1 := fun j => bounded_le_order hm (hQ U hU T hB j)
      have hum1 := fun j => bounded_le_order hm (hu U hU T hB j)
      have hQm := fun j => bounded_le_order (Nat.le_succ m) (hQm1 j)
      have hum := fun j => bounded_le_order (Nat.le_succ m) (hum1 j)
      have hPm : ∀ j : Fin d, bounded (fun w => T.P i w j) T.z m ((CPm : ℝ) * U ^ EPm) := by
        intro j
        have hadd := bounded_add (coord_smooth hQ_s j) (hl_s.mul (coord_smooth hu_s j)) (hQm j)
          (bounded_mul hl_s (coord_smooth hu_s j) hlm (hum j))
        have hev : (fun w => T.P i w j) =ᶠ[𝓝 T.z]
            fun w => (if i = 1 then position d w else T.P (i-1) w) j +
              T.l (i-1) w * T.u (i-1) w j :=
          hstep.2.2.2.2.2.2.2.2.2.2.mono fun w hw => by
            simpa using congrArg (fun v : V d => v j) hw.2.1
        refine (bounded_congr hev).mpr (bounded_mono ?_ hadd)
        have h1 : (CQ : ℝ) * U ^ EQ ≤ (CQ : ℝ) * U ^ EPm :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_left _ _)) (by positivity)
        have h2 : 2 ^ m * ((Cl : ℝ) * U ^ El) * ((Cu : ℝ) * U ^ Eu) ≤
            (2 ^ m * Cl * Cu : ℝ) * U ^ EPm := by
          calc
            2 ^ m * ((Cl : ℝ) * U ^ El) * ((Cu : ℝ) * U ^ Eu)
                = (2 ^ m * Cl * Cu : ℝ) * U ^ (El + Eu) := by rw [pow_add]; ring
            _ ≤ (2 ^ m * Cl * Cu : ℝ) * U ^ EPm :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_right _ _)) (by positivity)
        have : (CQ : ℝ) * U ^ EPm + (2 ^ m * Cl * Cu : ℝ) * U ^ EPm = (CPm : ℝ) * U ^ EPm := by
          simp only [CPm]; push_cast; ring
        linarith
      have hgm : ∀ j : Fin d,
          bounded (fun w => fderiv ℝ (T.r i) (T.P i w) (axis j)) T.z m ((Cg : ℝ) * U ^ Eg) := by
        intro j
        have hrs := hstep.1.smooth.contDiffAt (x := T.P i T.z)
        have hrj_s : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (T.r i) y (axis j)) (T.P i T.z) :=
          (hrs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        have hrj_b := ((bounded_succ_iff hrs).mp
          (bounded_le_order (m₁ := m + 1) (m₂ := n + 2) (by omega) hstep.2.1)).2 j
        have hCP1 : (1 : ℝ) ≤ (CPm : ℝ) * U ^ EPm := by
          have : (1 : ℝ) ≤ (CPm : ℝ) := by exact_mod_cast hCPm
          have : (1 : ℝ) ≤ U ^ EPm := one_le_pow₀ hU1
          nlinarith
        exact bounded_mono (by simpa using hg_poly U hU1)
          (bounded_comp (by omega) hrj_s hP_s (by linarith) hCP1 hrj_b hPm)
      have hgj_s : ∀ j : Fin d, ContDiffAt ℝ ∞ (fun w => fderiv ℝ (T.r i) (T.P i w) (axis j)) T.z :=
        fun j => ((hstep.1.smooth.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply
          contDiffAt_const).comp T.z hP_s
      have hDs : ContDiffAt ℝ ∞ (fun w => ∑ j : Fin d, T.u (i-1) w j * fderiv ℝ (T.r i) (T.P i w) (axis j)) T.z :=
        ContDiffAt.sum fun j _ => (coord_smooth hu_s j).mul (hgj_s j)
      have hDb : bounded (fun w => ∑ j : Fin d, T.u (i-1) w j * fderiv ℝ (T.r i) (T.P i w) (axis j))
          T.z m ((CD : ℝ) * U ^ ED) := by
        have hsum := bounded_sum Finset.univ
          (fun j w => T.u (i-1) w j * fderiv ℝ (T.r i) (T.P i w) (axis j))
          (fun _ => 2 ^ m * ((Cu : ℝ) * U ^ Eu) * ((Cg : ℝ) * U ^ Eg))
          (fun j _ => (coord_smooth hu_s j).mul (hgj_s j))
          (fun j _ => bounded_mul (coord_smooth hu_s j) (hgj_s j) (hum j) (hgm j))
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
        refine bounded_mono ?_ hsum
        simp only [CD,ED]; push_cast; rw [pow_add]; linarith
      have hDlo : U⁻¹ ≤ |∑ j : Fin d, T.u (i-1) T.z j * fderiv ℝ (T.r i) (T.P i T.z) (axis j)| := by
        have heq : (∑ j : Fin d, T.u (i-1) T.z j * fderiv ℝ (T.r i) (T.P i T.z) (axis j)) =
            ⟪T.u (i-1) T.z,gradient (T.r i) (T.P i T.z)⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct,star_trivial]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [gradient_coord_eq j,mul_comm]
        rw [heq]; exact hstep.2.2.2.2.2.2.1
      have hCD1 : (1 : ℝ) ≤ (CD : ℝ) * U ^ ED := by
        have : (1 : ℝ) ≤ (CD : ℝ) := by exact_mod_cast hCD
        have : (1 : ℝ) ≤ U ^ ED := one_le_pow₀ hU1
        nlinarith
      have hDinv_b := bounded_mono (hi_poly U hU1) (bounded_inv hDs hU1 hCD1 hDlo hDb)
      have hl0 : |T.l (i-1) T.z| ≤ U := by
        rw [abs_of_nonneg ((inv_pos.mpr (by linarith)).le.trans hstep.2.2.2.2.1)]
        exact hstep.2.2.2.2.2.1
      have hres := implicit_l_succ m hU1 hstep.1.smooth hQ_s hu_s hl_s hP_s
        (hstep.2.2.2.2.2.2.2.2.2.2.mono fun _ hw => ⟨hw.1,hw.2.1⟩)
        hl0 hQm1 hum1 hlm hgm hstep.2.2.2.2.2.2.1 hDinv_b
      refine bounded_mono (max_le ?_ ?_) hres
      · have hC1 : (1 : ℝ) ≤ (Cnext : ℝ) := by exact_mod_cast le_max_left 1 _
        have hUE : U ≤ U ^ Enext := by
          calc U = U ^ 1 := (pow_one U).symm
          _ ≤ U ^ Enext := pow_le_pow_right₀ hU1 (le_max_left 1 _)
        nlinarith
      · have hM1 : (CQ : ℝ) * U ^ EQ ≤ (CQ : ℝ) * U ^ (max EQ (El + Eu)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_left _ _)) (by positivity)
        have hM2 : 2 ^ m * ((Cl : ℝ) * U ^ El) * ((Cu : ℝ) * U ^ Eu) ≤
            (2 ^ m * Cl * Cu : ℝ) * U ^ (max EQ (El + Eu)) := by
          calc
            2 ^ m * ((Cl : ℝ) * U ^ El) * ((Cu : ℝ) * U ^ Eu)
                = (2 ^ m * Cl * Cu : ℝ) * U ^ (El + Eu) := by rw [pow_add]; ring
            _ ≤ (2 ^ m * Cl * Cu : ℝ) * U ^ (max EQ (El + Eu)) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_right _ _)) (by positivity)
        have hbr : (CQ : ℝ) * U ^ EQ + 2 ^ m * ((Cl : ℝ) * U ^ El) * ((Cu : ℝ) * U ^ Eu) ≤
            ((CQ + 2 ^ m * Cl * Cu : ℕ) : ℝ) * U ^ (max EQ (El + Eu)) := by
          push_cast; linarith
        have hC : ((2 ^ m * Ci * (d * (2 ^ m * Cg * (CQ + 2 ^ m * Cl * Cu))) : ℕ) : ℝ) ≤ (Cnext : ℝ) := by
          exact_mod_cast le_max_right 1 _
        have hE : U ^ (Ei + (Eg + max EQ (El + Eu))) ≤ U ^ Enext :=
          pow_le_pow_right₀ hU1 (le_max_right 1 _)
        calc
          2 ^ m * ((Ci : ℝ) * U ^ Ei) *
              ((d : ℝ) * (2 ^ m * ((Cg : ℝ) * U ^ Eg) *
                ((CQ : ℝ) * U ^ EQ + 2 ^ m * ((Cl : ℝ) * U ^ El) * ((Cu : ℝ) * U ^ Eu))))
              ≤ 2 ^ m * ((Ci : ℝ) * U ^ Ei) *
                ((d : ℝ) * (2 ^ m * ((Cg : ℝ) * U ^ Eg) *
                  (((CQ + 2 ^ m * Cl * Cu : ℕ) : ℝ) * U ^ (max EQ (El + Eu))))) := by
                gcongr
          _ = ((2 ^ m * Ci * (d * (2 ^ m * Cg * (CQ + 2 ^ m * Cl * Cu))) : ℕ) : ℝ) *
                U ^ (Ei + (Eg + max EQ (El + Eu))) := by
                push_cast; rw [pow_add,pow_add]; ring
          _ ≤ (Cnext : ℝ) * U ^ Enext := mul_le_mul hC hE (by positivity) (by positivity)
  -- Now obtain Cl, El at order n+1, then bound P_i and u_i at order n+1
  obtain ⟨Cl,El,hCl,hl⟩ := hl_all (n + 1) le_rfl
  let CP := CQ + 2 ^ (n + 1) * Cl * Cu
  let EP := max EQ (El + Eu)
  have hCP : 1 ≤ CP := by omega
  obtain ⟨Cg,Eg,hCg,hg_poly⟩ := compBound_poly d (n + 1) 1 1 CP EP (by omega) le_rfl hCP
  let Cnorm := d * (2 ^ (n + 1) * Cg * Cg)
  let Enorm := Eg + Eg
  have hCnorm : 1 ≤ Cnorm := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨Cninv,Eninv,hCninv,hninv_poly⟩ := invBound_poly (n + 1) Cnorm Enorm hCnorm
  let Cdot := d * (2 ^ (n + 1) * Cu * Cg)
  let Edot := Eu + Eg
  let Cfrac := 2 * (2 ^ (n + 1) * Cdot * Cninv)
  let Efrac := Edot + Eninv
  let Cterm := 2 ^ (n + 1) * Cfrac * Cg
  let Eterm := Efrac + Eg
  let Cu' := Cu + Cterm
  let Eu' := max Eu Eterm
  have hCu' : 1 ≤ Cu' := by omega
  refine ⟨Cl,El,CP,EP,Cu',Eu',hCl,hCP,hCu',fun U hU T hB => ?_⟩
  have hU1 : 1 ≤ U := le_trans (by exact_mod_cast (show 1 ≤ 100 + d + q + n by omega)) hU
  have hstep := hB.2.2.2 i hi
  have hQ_s := hQs U hU T hB
  have hu_s := hB.u_smooth (by omega) (i-1) ((Nat.sub_le i 1).trans hi.2)
  have hl_s := hstep.2.2.2.2.2.2.2.1
  have hP_s := hstep.2.2.2.2.2.2.2.2.1
  have hl_b := hl U hU T hB
  have hP_b : ∀ j : Fin d, bounded (fun w => T.P i w j) T.z (n+1) ((CP : ℝ) * U ^ EP) := by
    intro j
    have hadd := bounded_add (coord_smooth hQ_s j) (hl_s.mul (coord_smooth hu_s j))
      (hQ U hU T hB j) (bounded_mul hl_s (coord_smooth hu_s j) hl_b (hu U hU T hB j))
    have hev : (fun w => T.P i w j) =ᶠ[𝓝 T.z]
        fun w => (if i = 1 then position d w else T.P (i-1) w) j + T.l (i-1) w * T.u (i-1) w j :=
      hstep.2.2.2.2.2.2.2.2.2.2.mono fun w hw => by
        simpa using congrArg (fun v : V d => v j) hw.2.1
    refine (bounded_congr hev).mpr (bounded_mono ?_ hadd)
    have h1 : (CQ : ℝ) * U ^ EQ ≤ (CQ : ℝ) * U ^ EP :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_left _ _)) (by positivity)
    have h2 : 2 ^ (n+1) * ((Cl : ℝ) * U ^ El) * ((Cu : ℝ) * U ^ Eu) ≤
        (2 ^ (n+1) * Cl * Cu : ℝ) * U ^ EP := by
      calc
        2 ^ (n+1) * ((Cl : ℝ) * U ^ El) * ((Cu : ℝ) * U ^ Eu)
            = (2 ^ (n+1) * Cl * Cu : ℝ) * U ^ (El + Eu) := by rw [pow_add]; ring
        _ ≤ (2 ^ (n+1) * Cl * Cu : ℝ) * U ^ EP :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_right _ _)) (by positivity)
    have : (CQ : ℝ) * U ^ EP + (2 ^ (n+1) * Cl * Cu : ℝ) * U ^ EP = (CP : ℝ) * U ^ EP := by
      simp only [CP]; push_cast; ring
    linarith
  have hgj_s : ∀ j : Fin d, ContDiffAt ℝ ∞ (fun w => fderiv ℝ (T.r i) (T.P i w) (axis j)) T.z :=
    fun j => ((hstep.1.smooth.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).comp T.z hP_s
  have hgj_b : ∀ j : Fin d,
      bounded (fun w => fderiv ℝ (T.r i) (T.P i w) (axis j)) T.z (n+1) ((Cg : ℝ) * U ^ Eg) := by
    intro j
    have hrs := hstep.1.smooth.contDiffAt (x := T.P i T.z)
    have hrj_s : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (T.r i) y (axis j)) (T.P i T.z) :=
      (hrs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hrj_b := ((bounded_succ_iff hrs).mp hstep.2.1).2 j
    have hCP1 : (1 : ℝ) ≤ (CP : ℝ) * U ^ EP := by
      have : (1 : ℝ) ≤ (CP : ℝ) := by exact_mod_cast hCP
      have : (1 : ℝ) ≤ U ^ EP := one_le_pow₀ hU1
      nlinarith
    exact bounded_mono (by simpa using hg_poly U hU1)
      (bounded_comp (by omega) hrj_s hP_s (by linarith) hCP1 hrj_b hP_b)
  let Nsq : Input d → ℝ := fun w =>
    ∑ j : Fin d, fderiv ℝ (T.r i) (T.P i w) (axis j) * fderiv ℝ (T.r i) (T.P i w) (axis j)
  have hNsq_s : ContDiffAt ℝ ∞ Nsq T.z := ContDiffAt.sum fun j _ => (hgj_s j).mul (hgj_s j)
  have hNsq_eq : ∀ w, Nsq w = ‖gradient (T.r i) (T.P i w)‖ ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gradient_coord_eq j,Real.norm_eq_abs,sq_abs,sq]
  have hNsq_b : bounded Nsq T.z (n+1) ((Cnorm : ℝ) * U ^ Enorm) := by
    have hsum := bounded_sum Finset.univ
      (fun j w => fderiv ℝ (T.r i) (T.P i w) (axis j) * fderiv ℝ (T.r i) (T.P i w) (axis j))
      (fun _ => 2 ^ (n+1) * ((Cg : ℝ) * U ^ Eg) * ((Cg : ℝ) * U ^ Eg))
      (fun j _ => (hgj_s j).mul (hgj_s j))
      (fun j _ => bounded_mul (hgj_s j) (hgj_s j) (hgj_b j) (hgj_b j))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    refine bounded_mono (le_of_eq ?_) hsum
    simp only [Cnorm,Enorm]; push_cast; rw [pow_add U]; ring
  have hNsq_lo : U⁻¹ ≤ |Nsq T.z| := by
    rw [hNsq_eq T.z,hstep.2.2.1,one_pow,abs_one]
    exact inv_le_one_of_one_le₀ hU1
  have hCnorm1 : (1 : ℝ) ≤ (Cnorm : ℝ) * U ^ Enorm := by
    have : (1 : ℝ) ≤ (Cnorm : ℝ) := by exact_mod_cast hCnorm
    have : (1 : ℝ) ≤ U ^ Enorm := one_le_pow₀ hU1
    nlinarith
  have hNinv_b := bounded_mono (hninv_poly U hU1) (bounded_inv hNsq_s hU1 hCnorm1 hNsq_lo hNsq_b)
  have hNinv_s : ContDiffAt ℝ ∞ (fun w => (Nsq w)⁻¹) T.z :=
    hNsq_s.inv (by rw [hNsq_eq,hstep.2.2.1]; norm_num)
  let Dot : Input d → ℝ := fun w =>
    ∑ j : Fin d, T.u (i-1) w j * fderiv ℝ (T.r i) (T.P i w) (axis j)
  have hDot_s : ContDiffAt ℝ ∞ Dot T.z :=
    ContDiffAt.sum fun j _ => (coord_smooth hu_s j).mul (hgj_s j)
  have hDot_eq : ∀ w, Dot w = ⟪T.u (i-1) w,gradient (T.r i) (T.P i w)⟫ := fun w => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Dot,dotProduct,star_trivial]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gradient_coord_eq j,mul_comm]
  have hDot_b : bounded Dot T.z (n+1) ((Cdot : ℝ) * U ^ Edot) := by
    have hsum := bounded_sum Finset.univ
      (fun j w => T.u (i-1) w j * fderiv ℝ (T.r i) (T.P i w) (axis j))
      (fun _ => 2 ^ (n+1) * ((Cu : ℝ) * U ^ Eu) * ((Cg : ℝ) * U ^ Eg))
      (fun j _ => (coord_smooth hu_s j).mul (hgj_s j))
      (fun j _ => bounded_mul (coord_smooth hu_s j) (hgj_s j) (hu U hU T hB j) (hgj_b j))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    refine bounded_mono (le_of_eq ?_) hsum
    simp only [Cdot,Edot]; push_cast; rw [pow_add U]; ring
  have hFrac_s : ContDiffAt ℝ ∞ (fun w => 2 * (Dot w * (Nsq w)⁻¹)) T.z :=
    contDiffAt_const.mul (hDot_s.mul hNinv_s)
  have hFrac_b : bounded (fun w => 2 * (Dot w * (Nsq w)⁻¹)) T.z (n+1) ((Cfrac : ℝ) * U ^ Efrac) := by
    have h1 := bounded_mul hDot_s hNinv_s hDot_b hNinv_b
    have h2 := bounded_add (hDot_s.mul hNinv_s) (hDot_s.mul hNinv_s) h1 h1
    have hev : (fun w => 2 * (Dot w * (Nsq w)⁻¹)) =ᶠ[𝓝 T.z]
        fun w => Dot w * (Nsq w)⁻¹ + Dot w * (Nsq w)⁻¹ :=
      Eventually.of_forall fun w => two_mul _
    refine (bounded_congr hev).mpr (bounded_mono (le_of_eq ?_) h2)
    simp only [Cfrac,Efrac]; push_cast; rw [pow_add]; ring
  refine ⟨hl_b,hP_b,fun j => ?_⟩
  have hsub := bounded_sub (coord_smooth hu_s j) (hFrac_s.mul (hgj_s j)) (hu U hU T hB j)
    (bounded_mul hFrac_s (hgj_s j) hFrac_b (hgj_b j))
  have hev : (fun w => T.u i w j) =ᶠ[𝓝 T.z]
      fun w => T.u (i-1) w j - (2 * (Dot w * (Nsq w)⁻¹)) * fderiv ℝ (T.r i) (T.P i w) (axis j) :=
    hstep.2.2.2.2.2.2.2.2.2.2.mono fun w hw => by
      dsimp only
      have h1 := congrArg (fun v : V d => v j) hw.2.2
      simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv] at h1
      rw [h1,hDot_eq w,hNsq_eq w,gradient_coord_eq j]
      ring
  refine (bounded_congr hev).mpr (bounded_mono ?_ hsub)
  have h1 : (Cu : ℝ) * U ^ Eu ≤ (Cu : ℝ) * U ^ Eu' :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_left _ _)) (by positivity)
  have h2 : 2 ^ (n+1) * ((Cfrac : ℝ) * U ^ Efrac) * ((Cg : ℝ) * U ^ Eg) ≤
      (Cterm : ℝ) * U ^ Eu' := by
    calc
      2 ^ (n+1) * ((Cfrac : ℝ) * U ^ Efrac) * ((Cg : ℝ) * U ^ Eg)
          = (Cterm : ℝ) * U ^ Eterm := by simp only [Cterm,Eterm]; push_cast; rw [pow_add]; ring
      _ ≤ (Cterm : ℝ) * U ^ Eu' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (le_max_right _ _)) (by positivity)
  have : (Cu : ℝ) * U ^ Eu' + (Cterm : ℝ) * U ^ Eu' = (Cu' : ℝ) * U ^ Eu' := by
    simp only [Cu']; push_cast; ring
  linarith

end Jet
end Weyl
