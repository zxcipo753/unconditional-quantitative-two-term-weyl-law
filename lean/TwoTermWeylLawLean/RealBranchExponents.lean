module

public import TwoTermWeylLawLean.BranchExponents

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

/-! ## Smooth-wall box and Taylor-truncation transfer to `Jet.exponents` -/

/-- Same box conditions as `Jet.box`, but allowing arbitrary smooth defining functions `T.r i`
(such as `sd Ω`) instead of polynomials of degree `n + 2`. -/
def smoothBox {d : ℕ} (T : Branch d) (q n : ℕ) (U : ℝ) : Prop :=
  let z := T.z
  ‖position d z‖ ≤ U ∧ ‖slope d z‖ ≤ 2 * Real.sqrt d ∧
  (∀ᶠ w in 𝓝 z, T.u 0 w = initial (d := d) (slope d w)) ∧
  ∀ i ∈ Icc 1 q,
    let y := T.P i z
    let g := gradient (T.r i)
    let h := i - 1
    ContDiffAt ℝ ∞ (T.r i) y ∧ bounded (T.r i) y (n + 2) U ∧ ‖g y‖ = 1 ∧
    ‖y‖ ≤ U ∧ U⁻¹ ≤ T.l h z ∧ T.l h z ≤ U ∧
    U⁻¹ ≤ |⟪T.u h z, g y⟫| ∧
    ContDiffAt ℝ ∞ (T.l h) z ∧ ContDiffAt ℝ ∞ (T.P i) z ∧ ContDiffAt ℝ ∞ (T.u i) z ∧
    ∀ᶠ w in 𝓝 z, T.r i (T.P i w) = 0 ∧
      T.P i w = (if i = 1 then position d w else T.P h w) + T.l h w • T.u h w ∧
      T.u i w = T.u h w -
        (2 * ⟪T.u h w, g (T.P i w)⟫ / ‖g (T.P i w)‖ ^ 2) • g (T.P i w)

private theorem shift_smooth'' {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V k → F} {z : V k} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun h => f (z + h)) 0 := by
  have h1 : ContDiffAt ℝ ∞ f (z + 0) := by simpa using hf
  exact h1.comp 0 (contDiffAt_const.add contDiffAt_id)

private theorem match_cancel_unit' {k m : ℕ} {f g : V k → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (hg0 : g 0 ≠ 0)
    (hprod : same m (fun x => f x * g x) (fun _ => 0)) :
    same m f (fun _ => 0) := by
  have hinv_s : ContDiffAt ℝ ∞ (fun x => (g x)⁻¹) 0 := hg.inv hg0
  have hfg : Match m (fun x => f x * g x) (fun _ => 0) := ⟨hf.mul hg,contDiffAt_const,hprod⟩
  have hmul : Match m (fun x => f x * g x * (g x)⁻¹) (fun x => (0 : ℝ) * (g x)⁻¹) :=
    hfg.smul (Match.refl hinv_s)
  have hev : (fun x => f x * g x * (g x)⁻¹) =ᶠ[𝓝 0] f := by
    have hne : ∀ᶠ x in 𝓝 0, g x ≠ 0 := hg.continuousAt.eventually_ne hg0
    exact hne.mono fun x hx => mul_inv_cancel_right₀ hx (f x)
  have hm1 := (Match.germ (j := m) hmul.left hev).symm.trans hmul
  have hm2 : Match m (fun x => (0 : ℝ) * (g x)⁻¹) (fun _ => 0) :=
    Match.germ (j := m) (contDiffAt_const.mul hinv_s) (Eventually.of_forall fun _ => zero_mul _)
  exact (hm1.trans hm2).eqs

private theorem match_comp_right {k l m : ℕ} {f g : V l → ℝ} {φ : V k → V l}
    (h : Match m f g) (hφ : ContDiffAt ℝ ∞ φ 0) (hφ0 : φ 0 = 0) :
    Match m (fun x => f (φ x)) (fun x => g (φ x)) := by
  have hf : ContDiffAt ℝ ∞ f (φ 0) := hφ0 ▸ h.left
  have hg : ContDiffAt ℝ ∞ g (φ 0) := hφ0 ▸ h.right
  refine ⟨hf.comp 0 hφ,hg.comp 0 hφ,by dsimp only; rw [hφ0,h.eqs.1],fun r hr => ?_⟩
  change iteratedFDeriv ℝ r (f ∘ φ) 0 = iteratedFDeriv ℝ r (g ∘ φ) 0
  rw [iteratedFDeriv_comp hf hφ (by simp),iteratedFDeriv_comp hg hφ (by simp),hφ0]
  exact compose_terms (fun _ _ => rfl) (fun i hi => h.eqs.2 i (hi.trans hr))

private theorem match_vec_coords {k d m : ℕ} {f g : V k → V d}
    (h : ∀ j : Fin d, Match m (fun x => f x j) (fun x => g x j)) :
    Match m f g := by
  have hf : ContDiffAt ℝ ∞ f 0 :=
    contDiffAt_piLp' (p := 2) (𝕜 := ℝ) fun j => (h j).left
  have hg : ContDiffAt ℝ ∞ g 0 :=
    contDiffAt_piLp' (p := 2) (𝕜 := ℝ) fun j => (h j).right
  refine ⟨hf,hg,by ext j; exact (h j).eqs.1,fun r hr => ?_⟩
  ext v j
  have hproj : (iteratedFDeriv ℝ r f 0 v) j = iteratedFDeriv ℝ r (fun x => f x j) 0 v := by
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (iteratedFDeriv ℝ r f 0 v) = _
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) j).iteratedFDeriv_comp_left (hf.of_le (by simp)) (i := r) le_rfl
    exact (congrArg (fun M : V k [×r]→L[ℝ] ℝ => M v) h1).symm
  have hproj' : (iteratedFDeriv ℝ r g 0 v) j = iteratedFDeriv ℝ r (fun x => g x j) 0 v := by
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (iteratedFDeriv ℝ r g 0 v) = _
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) j).iteratedFDeriv_comp_left (hg.of_le (by simp)) (i := r) le_rfl
    exact (congrArg (fun M : V k [×r]→L[ℝ] ℝ => M v) h1).symm
  rw [hproj,hproj',(h j).eqs.2 r hr]

private theorem match_div' {k m : ℕ} {f₁ f₂ g₁ g₂ : V k → ℝ}
    (hf : Match m f₁ f₂) (hg : Match m g₁ g₂) (hg0 : g₁ 0 ≠ 0) :
    Match m (fun x => f₁ x / g₁ x) (fun x => f₂ x / g₂ x) := by
  have hg0' : g₂ 0 ≠ 0 := hg.eqs.1 ▸ hg0
  have hinv_m : Match m (fun x => (g₁ x)⁻¹) (fun x => (g₂ x)⁻¹) := by
    have h1s : ContDiffAt ℝ ∞ (fun x => (g₁ x)⁻¹) 0 := hg.left.inv hg0
    have h2s : ContDiffAt ℝ ∞ (fun x => (g₂ x)⁻¹) 0 := hg.right.inv hg0'
    have hprod1 : Match m (fun x => (g₁ x)⁻¹ * g₁ x) (fun _ => 1) :=
      Match.germ (j := m) (h1s.mul hg.left)
        ((hg.left.continuousAt.eventually_ne hg0).mono fun x hx => inv_mul_cancel₀ hx)
    have hprod2 : Match m (fun x => (g₂ x)⁻¹ * g₂ x) (fun _ => 1) :=
      Match.germ (j := m) (h2s.mul hg.right)
        ((hg.right.continuousAt.eventually_ne hg0').mono fun x hx => inv_mul_cancel₀ hx)
    have hprod2' : Match m (fun x => (g₂ x)⁻¹ * g₁ x) (fun x => (g₂ x)⁻¹ * g₂ x) :=
      (Match.refl h2s).smul hg
    have hdiff := (hprod1.trans (hprod2'.trans hprod2).symm).sub
      (Match.refl (j := m) (f := fun x => (g₂ x)⁻¹ * g₁ x) (h2s.mul hg.left))
    have hfac : same m (fun x => ((g₁ x)⁻¹ - (g₂ x)⁻¹) * g₁ x) (fun _ => 0) := by
      have heq1 : (fun x => (g₁ x)⁻¹ * g₁ x - (g₂ x)⁻¹ * g₁ x) =
          fun x => ((g₁ x)⁻¹ - (g₂ x)⁻¹) * g₁ x := funext fun x => by ring
      have heq2 : (fun x => (g₂ x)⁻¹ * g₁ x - (g₂ x)⁻¹ * g₁ x) = fun _ => (0 : ℝ) :=
        funext fun x => sub_self _
      simpa [heq1,heq2] using hdiff.eqs
    have h0 := match_cancel_unit' (h1s.sub h2s) hg.left hg0 hfac
    have hm0 : Match m (fun x => (g₁ x)⁻¹ - (g₂ x)⁻¹) (fun _ => 0) :=
      ⟨h1s.sub h2s,contDiffAt_const,h0⟩
    simpa using hm0.add (Match.refl (j := m) h2s)
  simpa [div_eq_mul_inv] using hf.smul hinv_m

private theorem match_fderiv_axis {k m : ℕ} {f g : V k → ℝ} (h : Match (m + 1) f g) (j : Fin k) :
    Match m (fun x => fderiv ℝ f x (axis j)) (fun x => fderiv ℝ g x (axis j)) :=
  h.axis_deriv (Nat.succ_pos m) j

private theorem evalJet_shifted_poly {d k : ℕ} (c : Mon d k → ℝ) (y : V d) :
    poly k (fun x => evalJet c (x - y)) := by
  obtain ⟨Q,hQdeg,hQe⟩ := evalJet_poly c
  let Qs : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.aeval (fun j : Fin d => MvPolynomial.X j - MvPolynomial.C (y j)) Q
  refine ⟨Qs,?_,?_⟩
  · have h1 : ∀ p : MvPolynomial (Fin d) ℝ,
        (MvPolynomial.aeval (fun j : Fin d => MvPolynomial.X j - MvPolynomial.C (y j)) p).totalDegree ≤
        p.totalDegree := by
      intro p
      rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq']
      apply (MvPolynomial.totalDegree_finsetSum _ _).trans
      apply Finset.sup_le; intro s hs
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.algebraMap_eq,MvPolynomial.totalDegree_C,zero_add]
      apply (MvPolynomial.totalDegree_finsetProd _ _).trans
      have hterm : ∀ j : Fin d,
          ((MvPolynomial.X j - MvPolynomial.C (y j) : MvPolynomial (Fin d) ℝ) ^ s j).totalDegree ≤ s j := by
        intro j
        have hlin : (MvPolynomial.X j - MvPolynomial.C (y j) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
          apply (MvPolynomial.totalDegree_sub _ _).trans
          simp [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]
        exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s j) hlin)
      have hsum_le : (∑ j : Fin d,
          ((MvPolynomial.X j - MvPolynomial.C (y j) : MvPolynomial (Fin d) ℝ) ^ s j).totalDegree) ≤
          s.sum fun _ e => e := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_le_sum fun j _ => hterm j
      exact hsum_le.trans (Finset.le_sup (f := fun s : Fin d →₀ ℕ => s.sum fun _ e => e) hs)
    exact (h1 Q).trans hQdeg
  · intro x
    dsimp only
    rw [hQe (x - y)]
    have heval : ∀ p : MvPolynomial (Fin d) ℝ,
        MvPolynomial.eval (fun j => x j - y j) p =
          MvPolynomial.eval (fun j => x j)
            (MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (y j)) p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p1 p2 ih1 ih2 => simp [ih1,ih2]
      | mul_X p1 j ih1 => simp [ih1]
    exact heval Q

private theorem implicit_poly_step {d k : ℕ} {z : Input d}
    {Q u : Input d → V d} {l0 : ℝ} {y : V d} {c : Mon d k → ℝ}
    (hQ : ContDiffAt ℝ ∞ Q z) (hu : ContDiffAt ℝ ∞ u z)
    (hy : y = Q z + l0 • u z)
    (hry : evalJet c 0 = 0)
    (hgn : ‖gradient (fun x => evalJet c (x - y)) y‖ = 1)
    (htr : ⟪u z, gradient (fun x => evalJet c (x - y)) y⟫ ≠ 0) :
    ∃ (l : Input d → ℝ) (P u' : Input d → V d),
      l z = l0 ∧ P z = y ∧
      ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ P z ∧ ContDiffAt ℝ ∞ u' z ∧
      ∀ᶠ w in 𝓝 z,
        evalJet c (P w - y) = 0 ∧
        P w = Q w + l w • u w ∧
        u' w = u w - (2 * ⟪u w, gradient (fun x => evalJet c (x - y)) (P w)⟫ /
          ‖gradient (fun x => evalJet c (x - y)) (P w)‖ ^ 2) •
          gradient (fun x => evalJet c (x - y)) (P w) := by
  let r : V d → ℝ := fun x => evalJet c (x - y)
  have hr : ContDiff ℝ ∞ r := (evalJet_smooth c).comp (contDiff_id.sub contDiff_const)
  let F : Input d × ℝ → ℝ := fun p => r (Q p.1 + p.2 • u p.1)
  have hF : ContDiffAt ℝ ∞ F (z, l0) :=
    hr.contDiffAt.comp (z, l0)
      ((hQ.comp (z, l0) contDiffAt_fst).add (contDiffAt_snd.smul (hu.comp (z, l0) contDiffAt_fst)))
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 : HasFDerivAt (fun t : ℝ => Q z + t • u z)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (u z)) l0 :=
    ((hasFDerivAt_id l0).smul_const (u z)).const_add (Q z)
  have h2 := (hr.differentiable (by simp) (Q z + l0 • u z)).hasFDerivAt.comp l0 h1
  have he := ((hF.differentiableAt hne).hasFDerivAt.comp l0
    (hasFDerivAt_prodMk_right z l0)).unique h2
  have hinv : (fderiv ℝ F (z, l0) ∘L ContinuousLinearMap.inr ℝ (Input d) ℝ).IsInvertible := by
    apply Variation.scalar_invertible
    change (fderiv ℝ F (z, l0) (0, 1)) ≠ 0
    have hcomp : fderiv ℝ F (z, l0) (0, 1) =
        (fderiv ℝ F (z, l0) ∘L ContinuousLinearMap.inr ℝ (Input d) ℝ) 1 := rfl
    rw [hcomp,he]
    have hev : ((fderiv ℝ r (Q z + l0 • u z)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (u z))) 1 =
        ⟪u z, gradient r y⟫ := by
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply,one_smul,← hy,real_inner_comm,gradient,
        InnerProductSpace.toDual_symm_apply]
    rw [hev]
    exact htr
  let l : Input d → ℝ := hF.implicitFunction hne hinv
  have hl_s : ContDiffAt ℝ ∞ l z := hF.contDiffAt_implicitFunction hne hinv
  have hl_z : l z = l0 := hF.implicitFunction_apply_self hne hinv
  let P : Input d → V d := fun w => Q w + l w • u w
  have hP_s : ContDiffAt ℝ ∞ P z := hQ.add (hl_s.smul hu)
  have hP_z : P z = y := by simp [P,hl_z,hy]
  have hg_s : ContDiff ℝ ∞ (gradient r) :=
    (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.comp (hr.fderiv_right (m := ∞) (by simp))
  have hgP_s : ContDiffAt ℝ ∞ (fun w => gradient r (P w)) z := hg_s.contDiffAt.comp z hP_s
  have hgn_ne : ‖gradient r (P z)‖ ^ 2 ≠ 0 := by rw [hP_z,hgn]; norm_num
  have hgn_s : ContDiffAt ℝ ∞ (fun w => ‖gradient r (P w)‖ ^ 2) z := hgP_s.norm_sq ℝ
  let u' : Input d → V d := fun w =>
    u w - (2 * ⟪u w, gradient r (P w)⟫ / ‖gradient r (P w)‖ ^ 2) • gradient r (P w)
  have hu'_s : ContDiffAt ℝ ∞ u' z :=
    hu.sub (((contDiffAt_const.mul (hu.inner ℝ hgP_s)).div hgn_s hgn_ne).smul hgP_s)
  refine ⟨l,P,u',hl_z,hP_z,hl_s,hP_s,hu'_s,?_⟩
  have hFz : F (z, l0) = 0 := by simp [F,r,← hy,hry]
  have htend : Tendsto (fun w => (w, l w)) (𝓝 z) (𝓝 (z, l0)) :=
    hl_z ▸ continuousAt_id.prodMk_nhds hl_s.continuousAt
  filter_upwards [htend.eventually (hF.eventually_apply_eq_iff_implicitFunction hne hinv)] with w hw
  rw [hFz] at hw
  exact ⟨hw.mpr rfl,rfl,rfl⟩

private theorem gradient_coord_shift {d : ℕ} {f : V d → ℝ} {y : V d} (j : Fin d) (h : V d) :
    gradient f (y + h) j = fderiv ℝ (fun w => f (y + w)) h (axis j) := by
  rw [gradient_coord_eq]
  have heq : fderiv ℝ (fun w => f (y + w)) h = fderiv ℝ f (y + h) := fderiv_comp_add_left y
  rw [heq]

/-- Transfer `A ∈ Jet.exponents d q n` to any smooth-wall branch `smoothBox T q n U` by
Taylor-truncating each mirror `T.r i` to degree `n + 2` at `T.P i T.z`. -/
theorem smoothBox_exponents {d q n A : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hA : A ∈ exponents d q n) {U : ℝ} (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U)
    {T : Branch d} (hB : smoothBox T q n U) :
    (∀ f ∈ outputs T q, bounded f T.z (n + 1) (U ^ A)) ∧
    (U⁻¹ ≤ T.closing q T.z → ∃ j ≤ n, ∃ v, grid d n v ∧ ∃ i : Fin d,
      let D := iteratedFDeriv ℝ j (T.defect q) T.z (fun _ => ‖v‖⁻¹ • v)
      (U ^ A)⁻¹ ≤ |D.1 i| ∨ (U ^ A)⁻¹ ≤ |D.2 i|) := by
  let z := T.z
  have hUpos : 0 < U := lt_of_lt_of_le (by exact_mod_cast (show 0 < 100 + d + q + n by omega)) hU
  -- Define Taylor-truncated polynomial mirrors `rPoly m`
  let cPoly : ℕ → Mon d (n + 2) → ℝ := fun m =>
    taylorJet (n + 2) (fun h => T.r m (T.P m z + h))
  let rPoly : ℕ → V d → ℝ := fun m x => evalJet (cPoly m) (x - T.P m z)
  have hr_match : ∀ m ∈ Icc 1 q,
      Match (n + 2) (fun h => rPoly m (T.P m z + h)) (fun h => T.r m (T.P m z + h)) := by
    intro m hm
    have hst := hB.2.2.2 m hm
    have hs : ContDiffAt ℝ ∞ (fun h => T.r m (T.P m z + h)) 0 := shift_smooth'' hst.1
    have hsimp : (fun h => rPoly m (T.P m z + h)) = evalJet (cPoly m) := by
      funext h; simp [rPoly]
    rw [hsimp]
    exact ⟨(evalJet_smooth _).contDiffAt,hs,(evalJet_taylorJet hs).2⟩
  have hg_match : ∀ m ∈ Icc 1 q, ∀ j : Fin d,
      Match (n + 1) (fun h => gradient (rPoly m) (T.P m z + h) j)
        (fun h => gradient (T.r m) (T.P m z + h) j) := by
    intro m hm j
    have hm1 := match_fderiv_axis (hr_match m hm) j
    have heq1 : (fun h => fderiv ℝ (fun w => rPoly m (T.P m z + w)) h (axis j)) =
        fun h => gradient (rPoly m) (T.P m z + h) j := funext fun h => (gradient_coord_shift j h).symm
    have heq2 : (fun h => fderiv ℝ (fun w => T.r m (T.P m z + w)) h (axis j)) =
        fun h => gradient (T.r m) (T.P m z + h) j := funext fun h => (gradient_coord_shift j h).symm
    rwa [heq1,heq2] at hm1
  have hu0_s : ContDiffAt ℝ ∞ (T.u 0) z := by
    have hs : ContDiffAt ℝ ∞ (fun w => initial (d := d) (slope d w)) z := by
      have : (fun w => initial (d := d) (slope d w)) = fun w => initial (d := d) (slopeMap d w) :=
        funext fun w => by simp [slope_eq]
      rw [this]; exact (initial_smooth (by omega)).contDiffAt.comp z (slopeMap d).contDiff.contDiffAt
    exact hs.congr_of_eventuallyEq hB.2.2.1
  -- Build polynomial branch inductively matching `T` through order `n + 1`!
  have hbuild : ∀ k (hk : k ≤ q),
      ∃ (P' u' : ℕ → Input d → V d) (l' : ℕ → Input d → ℝ),
        u' 0 = T.u 0 ∧
        (∀ m ≤ k, ContDiffAt ℝ ∞ (u' m) z ∧
          Match (n + 1) (fun h => u' m (z + h)) (fun h => T.u m (z + h))) ∧
        (∀ m, 1 ≤ m → m ≤ k →
          l' (m - 1) z = T.l (m - 1) z ∧ P' m z = T.P m z ∧
          ContDiffAt ℝ ∞ (l' (m - 1)) z ∧ ContDiffAt ℝ ∞ (P' m) z ∧
          (∀ᶠ w in 𝓝 z, rPoly m (P' m w) = 0 ∧
            P' m w = (if m = 1 then position d w else P' (m - 1) w) + l' (m - 1) w • u' (m - 1) w ∧
            u' m w = u' (m - 1) w - (2 * ⟪u' (m - 1) w, gradient (rPoly m) (P' m w)⟫ /
              ‖gradient (rPoly m) (P' m w)‖ ^ 2) • gradient (rPoly m) (P' m w)) ∧
          Match (n + 1) (fun h => l' (m - 1) (z + h)) (fun h => T.l (m - 1) (z + h)) ∧
          Match (n + 1) (fun h => P' m (z + h)) (fun h => T.P m (z + h))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ => 0,fun _ => T.u 0,fun _ _ => 0,rfl,fun m hm => ?_,fun m hm1 hmk => by omega⟩
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      exact ⟨hu0_s,Match.refl (shift_smooth'' hu0_s)⟩
    | succ k ih =>
      intro hkq
      obtain ⟨Pprev,uprev,lprev,hu0_eq,hu_prev,hstep_prev⟩ := ih (Nat.le_of_succ_le hkq)
      have hm_mem : k + 1 ∈ Icc 1 q := ⟨Nat.succ_pos _,hkq⟩
      have hst := hB.2.2.2 (k + 1) hm_mem
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      let y : V d := T.P (k + 1) z
      let Q' : Input d → V d := if k = 0 then position d else Pprev k
      let Q : Input d → V d := if k = 0 then position d else T.P k
      have hpos_s : ContDiffAt ℝ ∞ (position d) z := by
        have : position d = posMap d := funext position_eq
        rw [this]; exact (posMap d).contDiff.contDiffAt
      have hQ'_s : ContDiffAt ℝ ∞ Q' z := by
        dsimp only [Q']; split_ifs with hk0
        · exact hpos_s
        · exact (hstep_prev k (by omega) le_rfl).2.2.2.1
      have hQ_m : Match (n + 1) (fun h => Q' (z + h)) (fun h => Q (z + h)) := by
        dsimp only [Q',Q]; split_ifs with hk0
        · exact Match.refl (shift_smooth'' hpos_s)
        · exact (hstep_prev k (by omega) le_rfl).2.2.2.2.2.2
      have hu_k_s : ContDiffAt ℝ ∞ (uprev k) z := (hu_prev k le_rfl).1
      have hu_k_m : Match (n + 1) (fun h => uprev k (z + h)) (fun h => T.u k (z + h)) :=
        (hu_prev k le_rfl).2
      have hQ0 : Q' z = Q z := by simpa using hQ_m.eqs.1
      have hu0 : uprev k z = T.u k z := by simpa using hu_k_m.eqs.1
      have hloc_T := hst.2.2.2.2.2.2.2.2.2.2
      have hloc_Tz := hloc_T.self_of_nhds
      have hy_eq : y = Q' z + T.l k z • uprev k z := by
        rw [hQ0,hu0]
        have h1 := hloc_Tz.2.1
        dsimp only [Q]
        by_cases hk0 : k = 0
        · subst hk0; simpa using h1
        · have hne1 : k + 1 ≠ 1 := by omega
          simpa [hne1,hsub,hk0] using h1
      have hry0 : evalJet (cPoly (k + 1)) 0 = 0 := by
        have h1 := (hr_match (k + 1) hm_mem).eqs.1
        dsimp only [rPoly] at h1
        rw [add_zero,sub_self] at h1
        rw [h1]; exact hloc_Tz.1
      have hg_eq0 : gradient (rPoly (k + 1)) y = gradient (T.r (k + 1)) y := by
        ext j
        have h1 := (hg_match (k + 1) hm_mem j).eqs.1
        dsimp only at h1; rw [add_zero] at h1; exact h1
      have hgn1 : ‖gradient (fun x => evalJet (cPoly (k + 1)) (x - y)) y‖ = 1 := by
        change ‖gradient (rPoly (k + 1)) y‖ = 1
        rw [hg_eq0]; exact hst.2.2.1
      have htr_ne : ⟪uprev k z, gradient (fun x => evalJet (cPoly (k + 1)) (x - y)) y⟫ ≠ 0 := by
        change ⟪uprev k z, gradient (rPoly (k + 1)) y⟫ ≠ 0
        rw [hu0,hg_eq0]
        have h1 : U⁻¹ ≤ |⟪T.u k z, gradient (T.r (k + 1)) y⟫| := by
          simpa [hsub,y,z] using hst.2.2.2.2.2.2.1
        intro h0; rw [h0,abs_zero] at h1
        exact (inv_pos.mpr hUpos).not_ge h1
      obtain ⟨lnew,Pnew,unew,hlz,hPz,hl_s,hP_s,hu'_s,hloc⟩ :=
        implicit_poly_step hQ'_s hu_k_s hy_eq hry0 hgn1 htr_ne
      -- Prove `Match (n + 1)` for `lnew`, `Pnew`, `unew` vs `T.l k`, `T.P (k+1)`, `T.u (k+1)`!
      have hloc0 : ∀ᶠ h in 𝓝 (0 : Input d),
          rPoly (k + 1) (Pnew (z + h)) = 0 ∧
          Pnew (z + h) = Q' (z + h) + lnew (z + h) • uprev k (z + h) ∧
          unew (z + h) = uprev k (z + h) -
            (2 * ⟪uprev k (z + h), gradient (rPoly (k + 1)) (Pnew (z + h))⟫ /
              ‖gradient (rPoly (k + 1)) (Pnew (z + h))‖ ^ 2) • gradient (rPoly (k + 1)) (Pnew (z + h)) := by
        have hc : ContinuousAt (fun h : Input d => z + h) 0 := continuousAt_const.add continuousAt_id
        have hnh := hloc; rw [← add_zero z] at hnh
        exact hc.eventually hnh
      have hlocT0 : ∀ᶠ h in 𝓝 (0 : Input d),
          T.r (k + 1) (T.P (k + 1) (z + h)) = 0 ∧
          T.P (k + 1) (z + h) = Q (z + h) + T.l k (z + h) • T.u k (z + h) ∧
          T.u (k + 1) (z + h) = T.u k (z + h) -
            (2 * ⟪T.u k (z + h), gradient (T.r (k + 1)) (T.P (k + 1) (z + h))⟫ /
              ‖gradient (T.r (k + 1)) (T.P (k + 1) (z + h))‖ ^ 2) •
              gradient (T.r (k + 1)) (T.P (k + 1) (z + h)) := by
        have hc : ContinuousAt (fun h : Input d => z + h) 0 := continuousAt_const.add continuousAt_id
        have hnh : ∀ᶠ w in 𝓝 (z + 0), T.r (k + 1) (T.P (k + 1) w) = 0 ∧
            T.P (k + 1) w = (if k + 1 = 1 then position d w else T.P (k + 1 - 1) w) +
              T.l (k + 1 - 1) w • T.u (k + 1 - 1) w ∧
            T.u (k + 1) w = T.u (k + 1 - 1) w -
              (2 * ⟪T.u (k + 1 - 1) w, gradient (T.r (k + 1)) (T.P (k + 1) w)⟫ /
                ‖gradient (T.r (k + 1)) (T.P (k + 1) w)‖ ^ 2) •
                gradient (T.r (k + 1)) (T.P (k + 1) w) := by
          simpa [z] using hloc_T
        exact (hc.eventually hnh).mono fun h hh => by
          dsimp only [Q]
          by_cases hk0 : k = 0
          · subst hk0; simpa using hh
          · have hne1 : k + 1 ≠ 1 := by omega
            simpa [hne1,hsub,hk0] using hh
      have hml : Match (n + 1) (fun h => lnew (z + h)) (fun h => T.l k (z + h)) := by
        obtain ⟨R,hR_s,hR_fac,hR_zero⟩ := evalJet_increment_factor (cPoly (k + 1))
        let ufn : Input d → V d := fun h => T.P (k + 1) (z + h) - y
        let vfn : Input d → V d := fun h => T.u k (z + h)
        let tfn : Input d → ℝ := fun h => lnew (z + h) - T.l k (z + h)
        let ψ : Input d → ℝ := fun h => R (ufn h, vfn h, tfn h)
        have hTlk_s : ContDiffAt ℝ ∞ (T.l k) z := by simpa [hsub] using hst.2.2.2.2.2.2.2.1
        have hTP_s : ContDiffAt ℝ ∞ (T.P (k + 1)) z := hst.2.2.2.2.2.2.2.2.1
        have hTu_s : ContDiffAt ℝ ∞ (T.u k) z := by
          have := hu_k_m.right
          have hc : ContDiffAt ℝ ∞ (fun w : Input d => w + (-z)) z := contDiffAt_id.add contDiffAt_const
          have h1 : ContDiffAt ℝ ∞ (fun h => T.u k (z + h)) (z + (-z)) := by simpa using this
          have h2 := h1.comp z hc
          have heq : ((fun h => T.u k (z + h)) ∘ fun w => w + (-z)) = T.u k :=
            funext fun w => by simp
          rwa [heq] at h2
        have hufn_s : ContDiffAt ℝ ∞ ufn 0 := (shift_smooth'' hTP_s).sub contDiffAt_const
        have hvfn_s : ContDiffAt ℝ ∞ vfn 0 := shift_smooth'' hTu_s
        have htfn_s : ContDiffAt ℝ ∞ tfn 0 := (shift_smooth'' hl_s).sub (shift_smooth'' hTlk_s)
        have hψ_s : ContDiffAt ℝ ∞ ψ 0 := hR_s.contDiffAt.comp 0 (hufn_s.prodMk (hvfn_s.prodMk htfn_s))
        have hufn0 : ufn 0 = 0 := by simp [ufn,y]
        have htfn0 : tfn 0 = 0 := by simp [tfn,hlz]
        have hψ0 : ψ 0 ≠ 0 := by
          dsimp only [ψ]; rw [hufn0,htfn0,hR_zero]
          have hg0 : gradient (evalJet (cPoly (k + 1))) 0 = gradient (rPoly (k + 1)) y := by
            ext j; rw [gradient_coord_eq,gradient_coord_eq]
            have hfun : rPoly (k + 1) = fun x => evalJet (cPoly (k + 1)) (x + (-y)) :=
              funext fun x => by simp [rPoly,y,sub_eq_add_neg]
            have hsh : fderiv ℝ (fun x => evalJet (cPoly (k + 1)) (x + (-y))) y =
                fderiv ℝ (evalJet (cPoly (k + 1))) (y + (-y)) := fderiv_comp_add_right _
            rw [hfun,hsh,add_neg_cancel]
          rw [hg0]
          change ⟪T.u k (z + 0), gradient (rPoly (k + 1)) y⟫ ≠ 0
          rw [add_zero,← hu0]
          exact htr_ne
        -- `Pnew (z + h) - y` matches `ufn h + tfn h • vfn h` to order `n + 1`
        have hmP_sum : Match (n + 1) (fun h => Pnew (z + h) - y) (fun h => ufn h + tfn h • vfn h) := by
          have hm1 : Match (n + 1) (fun h => Q' (z + h) + lnew (z + h) • uprev k (z + h) - y)
              (fun h => Q (z + h) + lnew (z + h) • T.u k (z + h) - y) :=
            (hQ_m.add ((Match.refl (shift_smooth'' hl_s)).smul hu_k_m)).sub (Match.refl contDiffAt_const)
          have hevL : (fun h => Pnew (z + h) - y) =ᶠ[𝓝 0]
              fun h => Q' (z + h) + lnew (z + h) • uprev k (z + h) - y :=
            hloc0.mono fun h hh => by dsimp only; rw [hh.2.1]
          have hevR : (fun h => Q (z + h) + lnew (z + h) • T.u k (z + h) - y) =ᶠ[𝓝 0]
              fun h => ufn h + tfn h • vfn h :=
            hlocT0.mono fun h hh => by
              dsimp only [ufn,vfn,tfn]; rw [hh.2.1]; module
          exact (Match.germ (j := n + 1) ((shift_smooth'' hP_s).sub contDiffAt_const) hevL).trans
            (hm1.trans (Match.germ (j := n + 1) hm1.right hevR))
        have hcomp1 : Match (n + 1) (fun h => evalJet (cPoly (k + 1)) (ufn h + tfn h • vfn h)) (fun _ => 0) := by
          have h1 := hmP_sum.symm.map (evalJet_smooth (cPoly (k + 1))).contDiffAt
          have h2 : Match (n + 1) (fun h => evalJet (cPoly (k + 1)) (Pnew (z + h) - y)) (fun _ => 0) :=
            Match.germ (j := n + 1) h1.right (hloc0.mono fun h hh => hh.1)
          exact h1.trans h2
        have hcomp2 : Match (n + 1) (fun h => evalJet (cPoly (k + 1)) (ufn h)) (fun _ => 0) := by
          have hr1 : Match (n + 1) (evalJet (cPoly (k + 1))) (fun w => T.r (k + 1) (y + w)) := by
            have h1 := (hr_match (k + 1) hm_mem).lower (Nat.le_succ (n + 1))
            have hsimp : (fun w => rPoly (k + 1) (y + w)) = evalJet (cPoly (k + 1)) := by
              funext w; simp [rPoly,y]
            rwa [hsimp] at h1
          have h1 := match_comp_right hr1 hufn_s hufn0
          have h2 : Match (n + 1) (fun h => T.r (k + 1) (y + ufn h)) (fun _ => 0) :=
            Match.germ (j := n + 1) h1.right (hlocT0.mono fun h hh => by simp [ufn,hh.1])
          exact h1.trans h2
        have hprod_zero : same (n + 1) (fun h => tfn h * ψ h) (fun _ => 0) := by
          have hsub' := (hcomp1.sub hcomp2).eqs
          have heq_f : (fun h => evalJet (cPoly (k + 1)) (ufn h + tfn h • vfn h) -
              evalJet (cPoly (k + 1)) (ufn h)) = fun h => tfn h * ψ h :=
            funext fun h => hR_fac (ufn h) (vfn h) (tfn h)
          simpa [heq_f] using hsub'
        have ht0 := match_cancel_unit' htfn_s hψ_s hψ0 hprod_zero
        have hm0 : Match (n + 1) tfn (fun _ => 0) := ⟨htfn_s,contDiffAt_const,ht0⟩
        simpa [tfn] using hm0.add (Match.refl (j := n + 1) (shift_smooth'' hTlk_s))
      have hmP : Match (n + 1) (fun h => Pnew (z + h)) (fun h => T.P (k + 1) (z + h)) := by
        have h1 := hQ_m.add (hml.smul hu_k_m)
        have hevL : (fun h => Pnew (z + h)) =ᶠ[𝓝 0] fun h => Q' (z + h) + lnew (z + h) • uprev k (z + h) :=
          hloc0.mono fun h hh => hh.2.1
        have hevR : (fun h => Q (z + h) + T.l k (z + h) • T.u k (z + h)) =ᶠ[𝓝 0]
            fun h => T.P (k + 1) (z + h) := hlocT0.mono fun h hh => hh.2.1.symm
        exact (Match.germ (j := n + 1) (shift_smooth'' hP_s) hevL).trans
          (h1.trans (Match.germ (j := n + 1) h1.right hevR))
      have hmG : Match (n + 1) (fun h => gradient (rPoly (k + 1)) (Pnew (z + h)))
          (fun h => gradient (T.r (k + 1)) (T.P (k + 1) (z + h))) := by
        apply match_vec_coords; intro j
        have hmSh : Match (n + 1) (fun h => Pnew (z + h) - y) (fun h => T.P (k + 1) (z + h) - y) :=
          hmP.sub (Match.refl contDiffAt_const)
        have hG1 := match_comp_right (hg_match (k + 1) hm_mem j) hmSh.left (by simp [hPz])
        have hG2 := hmSh.map (show ContDiffAt ℝ ∞
            (fun h => gradient (T.r (k + 1)) (T.P (k + 1) z + h) j) (Pnew (z + 0) - y) by
            simpa [hPz,y] using (hg_match (k + 1) hm_mem j).right)
        have h1 := hG1.trans hG2
        dsimp only [y] at h1
        simpa [add_sub_cancel] using h1
      have hmu' : Match (n + 1) (fun h => unew (z + h)) (fun h => T.u (k + 1) (z + h)) := by
        have hnum : Match (n + 1) (fun h => 2 * ⟪uprev k (z + h), gradient (rPoly (k + 1)) (Pnew (z + h))⟫)
            (fun h => 2 * ⟪T.u k (z + h), gradient (T.r (k + 1)) (T.P (k + 1) (z + h))⟫) :=
          (Match.refl (j := n + 1) (f := fun _ : Input d => (2 : ℝ)) contDiffAt_const).smul
            (hu_k_m.dot hmG)
        have hden := hmG.dot hmG
        have hden0 : ⟪gradient (rPoly (k + 1)) (Pnew (z + 0)), gradient (rPoly (k + 1)) (Pnew (z + 0))⟫ ≠ 0 := by
          rw [add_zero,hPz,real_inner_self_eq_norm_sq,hg_eq0,hst.2.2.1]; norm_num
        have hquot := match_div' hnum hden hden0
        have hrefl := hu_k_m.sub (hquot.smul hmG)
        have hevL : (fun h => unew (z + h)) =ᶠ[𝓝 0]
            fun h => uprev k (z + h) -
              (2 * ⟪uprev k (z + h), gradient (rPoly (k + 1)) (Pnew (z + h))⟫ /
                ⟪gradient (rPoly (k + 1)) (Pnew (z + h)), gradient (rPoly (k + 1)) (Pnew (z + h))⟫) •
              gradient (rPoly (k + 1)) (Pnew (z + h)) :=
          hloc0.mono fun h hh => by simpa [real_inner_self_eq_norm_sq] using hh.2.2
        have hevR : (fun h => T.u k (z + h) -
              (2 * ⟪T.u k (z + h), gradient (T.r (k + 1)) (T.P (k + 1) (z + h))⟫ /
                ⟪gradient (T.r (k + 1)) (T.P (k + 1) (z + h)), gradient (T.r (k + 1)) (T.P (k + 1) (z + h))⟫) •
              gradient (T.r (k + 1)) (T.P (k + 1) (z + h))) =ᶠ[𝓝 0]
            fun h => T.u (k + 1) (z + h) :=
          hlocT0.mono fun h hh => by simpa [real_inner_self_eq_norm_sq] using hh.2.2.symm
        exact (Match.germ (j := n + 1) (shift_smooth'' hu'_s) hevL).trans
          (hrefl.trans (Match.germ (j := n + 1) hrefl.right hevR))
      let P' : ℕ → Input d → V d := fun m => if m = k + 1 then Pnew else Pprev m
      let u' : ℕ → Input d → V d := fun m => if m = k + 1 then unew else uprev m
      let l' : ℕ → Input d → ℝ := fun m => if m = k then lnew else lprev m
      refine ⟨P',u',l',by simp [u',hu0_eq],fun m hm => ?_,fun m hm1 hmk => ?_⟩
      · by_cases hmk' : m = k + 1
        · subst hmk'; simpa [u'] using ⟨hu'_s,hmu'⟩
        · simpa [u',hmk'] using hu_prev m (by omega)
      · by_cases hmk' : m = k + 1
        · subst hmk'
          have hQ_eq : ∀ w, (if k + 1 = 1 then position d w else P' k w) = Q' w := fun w => by
            dsimp only [Q',P']
            by_cases hk0 : k = 0
            · subst hk0; simp
            · simp [hk0]
          simp only [P',u',l',hsub,↓reduceIte]
          refine ⟨hlz,hPz,hl_s,hP_s,hloc.mono fun w hw => ?_,hml,hmP⟩
          have hQ' := hQ_eq w
          simp only [P',show k ≠ k + 1 by omega,↓reduceIte] at hQ' ⊢
          rw [hQ']
          exact hw
        · have hm1' : m - 1 ≠ k := by omega
          have hm2' : m - 1 ≠ k + 1 := by omega
          have hprev := hstep_prev m hm1 (by omega)
          simp only [P',u',l',hmk',hm1',↓reduceIte]
          refine ⟨hprev.1,hprev.2.1,hprev.2.2.1,hprev.2.2.2.1,hprev.2.2.2.2.1.mono fun w hw => ?_,
            hprev.2.2.2.2.2⟩
          simp only [hm2',↓reduceIte]
          exact hw
  obtain ⟨P',u',l',hu0_eq,hu_all,hstep_all⟩ := hbuild q le_rfl
  let T' : Branch d := ⟨z,rPoly,P',u',l'⟩
  -- Verify `box T' q n U`
  have hbox' : box T' q n U := by
    refine ⟨hB.1,hB.2.1,by simpa [T',hu0_eq] using hB.2.2.1,fun m hm => ?_⟩
    have hst := hB.2.2.2 m hm
    have hsp := hstep_all m hm.1 hm.2
    have hPz : T'.P m T'.z = T.P m z := hsp.2.1
    have hrz : T'.r m = rPoly m := rfl
    have hg_eq0 : gradient (T'.r m) (T'.P m T'.z) = gradient (T.r m) (T.P m z) := by
      rw [hrz,hPz]; ext j
      have h1 := (hg_match m hm j).eqs.1
      dsimp only at h1; rw [add_zero] at h1; exact h1
    have hu_eq0 : T'.u (m - 1) T'.z = T.u (m - 1) z := by
      have hmq : m ≤ q := hm.2
      have h1 := (hu_all (m - 1) (by omega)).2.eqs.1
      dsimp only at h1; rw [add_zero] at h1; exact h1
    have hbd_r : bounded (T'.r m) (T'.P m T'.z) (n + 2) U := by
      intro h hh I
      rw [hPz,hrz]
      have h1 := (hr_match m hm).eqs.2 h hh
      have heq : partialAt (rPoly m) (T.P m z) h I = partialAt (T.r m) (T.P m z) h I := by
        unfold partialAt
        have ha : iteratedFDeriv ℝ h (fun w => rPoly m (T.P m z + w)) 0 =
            iteratedFDeriv ℝ h (rPoly m) (T.P m z) := by
          rw [iteratedFDeriv_comp_add_left,add_zero]
        have hb : iteratedFDeriv ℝ h (fun w => T.r m (T.P m z + w)) 0 =
            iteratedFDeriv ℝ h (T.r m) (T.P m z) := by
          rw [iteratedFDeriv_comp_add_left,add_zero]
        rw [← ha,← hb,h1]
      rw [heq]; exact hst.2.1 h hh I
    refine ⟨evalJet_shifted_poly (cPoly m) (T.P m z),hbd_r,by rw [hg_eq0]; exact hst.2.2.1,
      by rw [hPz]; exact hst.2.2.2.1,by rw [show T'.l (m - 1) T'.z = T.l (m - 1) z from hsp.1]; exact hst.2.2.2.2.1,
      by rw [show T'.l (m - 1) T'.z = T.l (m - 1) z from hsp.1]; exact hst.2.2.2.2.2.1,
      by rw [hu_eq0,hg_eq0]; exact hst.2.2.2.2.2.2.1,
      hsp.2.2.1,hsp.2.2.2.1,(hu_all m hm.2).1,hsp.2.2.2.2.1⟩
  have hcl_m : Match (n + 1) (fun h => T'.closing q (z + h)) (fun h => T.closing q (z + h)) := by
    have hP1 := (hstep_all 1 le_rfl hq).2.2.2.2.2.2
    have hPq := (hstep_all q hq le_rfl).2.2.2.2.2.2
    have huq := (hu_all q le_rfl).2
    exact (hP1.sub hPq).dot huq
  have hdef1_m : Match (n + 1) (fun h => (T'.defect q (z + h)).1) (fun h => (T.defect q (z + h)).1) :=
    (hu_all q le_rfl).2.sub (hu_all 0 (Nat.zero_le q)).2
  have hdef2_m : Match (n + 1) (fun h => (T'.defect q (z + h)).2) (fun h => (T.defect q (z + h)).2) := by
    have hP1 := (hstep_all 1 le_rfl hq).2.2.2.2.2.2
    have hPq := (hstep_all q hq le_rfl).2.2.2.2.2.2
    have huq := (hu_all q le_rfl).2
    exact (hP1.sub hPq).sub (hcl_m.smul huq)
  have hbd_of_match : ∀ {f' f : Input d → ℝ},
      Match (n + 1) (fun h => f' (z + h)) (fun h => f (z + h)) →
      bounded f' z (n + 1) (U ^ A) → bounded f z (n + 1) (U ^ A) := by
    intro f' f hm hb h hh I
    have heq : partialAt f z h I = partialAt f' z h I := by
      unfold partialAt
      have ha : iteratedFDeriv ℝ h (fun w => f' (z + w)) 0 = iteratedFDeriv ℝ h f' z := by
        rw [iteratedFDeriv_comp_add_left,add_zero]
      have hb' : iteratedFDeriv ℝ h (fun w => f (z + w)) 0 = iteratedFDeriv ℝ h f z := by
        rw [iteratedFDeriv_comp_add_left,add_zero]
      rw [← ha,← hb',hm.eqs.2 h hh]
    rw [heq]; exact hb h hh I
  obtain ⟨hup,hlo⟩ := hA.2 U hU T' hbox'
  refine ⟨fun f hf => ?_,fun hclose => ?_⟩
  · rcases hf with ⟨i,hi,rfl⟩ | rfl | ⟨i,hi,j,rfl⟩ | ⟨i,hi,j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have hm := (hstep_all (i + 1) (Nat.succ_pos _) hi).2.2.2.2.2.1
      rw [Nat.add_sub_cancel] at hm
      exact hbd_of_match hm (hup (T'.l i) (Or.inl ⟨i,hi,rfl⟩))
    · exact hbd_of_match hcl_m (hup (T'.closing q) (Or.inr (Or.inl rfl)))
    · have hm := (hstep_all i hi.1 hi.2).2.2.2.2.2.2.map (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
      exact hbd_of_match hm (hup _ (Or.inr (Or.inr (Or.inl ⟨i,hi,j,rfl⟩))))
    · have hm := (hu_all i hi).2.map (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
      exact hbd_of_match hm (hup _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,j,rfl⟩)))))
    · have hm := hdef1_m.map (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
      exact hbd_of_match hm (hup _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩))))))
    · have hm := hdef2_m.map (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
      exact hbd_of_match hm (hup _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,rfl⟩))))))
  · have hcl0 : T'.closing q T'.z = T.closing q T.z := by
      have h1 := hcl_m.eqs.1; dsimp only at h1; rwa [add_zero] at h1
    obtain ⟨j,hj,v,hv,i,hD⟩ := hlo (hcl0.symm ▸ hclose)
    have hdef_m : Match (n + 1) (fun h => T'.defect q (z + h)) (fun h => T.defect q (z + h)) :=
      hdef1_m.pair hdef2_m
    have hDeq : iteratedFDeriv ℝ j (T'.defect q) T'.z = iteratedFDeriv ℝ j (T.defect q) T.z := by
      have ha : iteratedFDeriv ℝ j (fun w => T'.defect q (z + w)) 0 = iteratedFDeriv ℝ j (T'.defect q) z := by
        rw [iteratedFDeriv_comp_add_left,add_zero]
      have hb : iteratedFDeriv ℝ j (fun w => T.defect q (z + w)) 0 = iteratedFDeriv ℝ j (T.defect q) z := by
        rw [iteratedFDeriv_comp_add_left,add_zero]
      rw [← ha,← hb,hdef_m.eqs.2 j (hj.trans (Nat.le_succ n))]
    refine ⟨j,hj,v,hv,i,?_⟩
    simpa [hDeq] using hD

end Jet
end Weyl
