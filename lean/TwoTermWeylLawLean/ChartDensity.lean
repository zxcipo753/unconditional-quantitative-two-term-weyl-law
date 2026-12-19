module

public import TwoTermWeylLawLean.InputPlane
public import TwoTermWeylLawLean.Chord
public import TwoTermWeylLawLean.Tubes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal Pointwise

namespace Weyl
namespace Tubes

open Jet

/-! ## Signed coordinate isometries and domain invariance -/

/-- Coordinate permutation isometry on `V d`. -/
def permIso {d : ℕ} (σ : Equiv.Perm (Fin d)) : V d ≃ₗᵢ[ℝ] V d where
  toFun x := WithLp.toLp 2 fun i => x (σ i)
  invFun x := WithLp.toLp 2 fun i => x (σ.symm i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i : Fin d => x (σ i))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin d => x (σ i))‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
      exact Equiv.sum_comp σ fun i => x i ^ 2
    nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin d => x (σ i)),norm_nonneg x]

/-- Optional sign flip on the last coordinate of `V d`. -/
def flipLastIso {d : ℕ} (hd : 2 ≤ d) (neg : Bool) : V d ≃ₗᵢ[ℝ] V d where
  toFun x := WithLp.toLp 2 fun i => if i.val = d - 1 ∧ neg = true then -x i else x i
  invFun x := WithLp.toLp 2 fun i => if i.val = d - 1 ∧ neg = true then -x i else x i
  left_inv x := by
    ext i; dsimp only; split_ifs <;> simp
  right_inv x := by
    ext i; dsimp only; split_ifs <;> simp
  map_add' x y := by
    ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; split_ifs <;> ring
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i : Fin d => if i.val = d - 1 ∧ neg = true then -x i else x i)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin d =>
        if i.val = d - 1 ∧ neg = true then -x i else x i)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have _ := hd
    nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin d =>
      if i.val = d - 1 ∧ neg = true then -x i else x i),norm_nonneg x]

/-- Signed coordinate chart isometry moving coordinate `k` to the last coordinate with sign `neg`. -/
def axisPerm {d : ℕ} (hd : 2 ≤ d) (k : Fin d) (neg : Bool) : V d ≃ₗᵢ[ℝ] V d :=
  (permIso (Equiv.swap k ⟨d - 1,by omega⟩)).trans (flipLastIso hd neg)

theorem axisPerm_last {d : ℕ} (hd : 2 ≤ d) (k : Fin d) (neg : Bool) (x : V d) :
    (axisPerm hd k neg x) ⟨d - 1,by omega⟩ = if neg = true then -x k else x k := by
  simp [axisPerm,flipLastIso,permIso]

theorem axisPerm_symm_axis {d : ℕ} (hd : 2 ≤ d) (k : Fin d) (neg : Bool) (j : Fin d) :
    ∃ (j' : Fin d) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (axisPerm hd k neg).symm (axis j) = s • axis j' := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap k ⟨d - 1,by omega⟩
  refine ⟨σ j,if j.val = d - 1 ∧ neg = true then -1 else 1,by split_ifs <;> simp,?_⟩
  ext i
  have hsymm : ∀ x : V d, (axisPerm hd k neg).symm x i =
      if (σ.symm i).val = d - 1 ∧ neg = true then -x (σ.symm i) else x (σ.symm i) := fun x => rfl
  rw [hsymm]
  have hax : ∀ a b : Fin d, (axis a : V d) b = if b = a then 1 else 0 := fun a b => by
    simp [axis,EuclideanSpace.single]
  simp only [PiLp.smul_apply,smul_eq_mul,hax]
  have heq : σ.symm i = j ↔ i = σ j := Equiv.symm_apply_eq σ
  by_cases hi : i = σ j
  · subst hi
    simp only [Equiv.symm_apply_apply,↓reduceIte]
    split_ifs <;> ring
  · have hi' : σ.symm i ≠ j := fun h => hi (heq.mp h)
    simp only [hi,hi',↓reduceIte]
    split_ifs <;> ring

/-- Every unit vector is sent by some `axisPerm` to the positive hemisphere `(√d)⁻¹ ≤ v_{d-1}`. -/
theorem exists_axisPerm_pos {d : ℕ} (hd : 2 ≤ d) (v : Dir d) :
    ∃ (k : Fin d) (neg : Bool),
      (Real.sqrt d)⁻¹ ≤ (axisPerm hd k neg v.val) ⟨d - 1,by omega⟩ := by
  have hsum : ∑ k : Fin d, (v.val k) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v.val
    have hv : ‖v.val‖ = 1 := by simp
    simpa [hv,Real.norm_eq_abs,sq_abs] using h.symm
  have hex : ∃ k : Fin d, (d : ℝ)⁻¹ ≤ (v.val k) ^ 2 := by
    by_contra hall
    have hall' : ∀ k : Fin d, (v.val k) ^ 2 < (d : ℝ)⁻¹ := fun k => lt_of_not_ge fun h => hall ⟨k,h⟩
    have hlt : ∑ k : Fin d, (v.val k) ^ 2 < ∑ _k : Fin d, ((d : ℝ)⁻¹) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,by omega⟩⟩) fun k _ => hall' k
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity : (d : ℝ) ≠ 0)] at hlt
    linarith
  obtain ⟨k,hk⟩ := hex
  refine ⟨k,decide (v.val k < 0),?_⟩
  rw [axisPerm_last]
  have habs : (if decide (v.val k < 0) = true then -v.val k else v.val k) = |v.val k| := by
    by_cases hlt : v.val k < 0
    · simp [hlt,abs_of_neg hlt]
    · simp [hlt,abs_of_nonneg (not_lt.mp hlt)]
  rw [habs]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hsq : ((Real.sqrt d)⁻¹) ^ 2 ≤ |v.val k| ^ 2 := by
    rw [inv_pow,Real.sq_sqrt hd_pos.le,sq_abs]; exact hk
  nlinarith [abs_nonneg (v.val k),inv_nonneg.mpr (Real.sqrt_nonneg d)]

/-- Recover the slope `ξ` of any unit vector with positive last coordinate. -/
theorem exists_initial_of_last_pos {d : ℕ} (hd : 2 ≤ d) {v : V d} (hv : ‖v‖ = 1)
    (hlast : (Real.sqrt d)⁻¹ ≤ v ⟨d - 1,by omega⟩) :
    ∃ ξ : V (d - 1), ‖ξ‖ ≤ Real.sqrt d ∧ initial (d := d) ξ = v := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hr_pos : 0 < v ⟨d - 1,by omega⟩ := lt_of_lt_of_le (by positivity) hlast
  let r : ℝ := v ⟨d - 1,by omega⟩
  let ξ : V (d - 1) := r⁻¹ • dropLast v
  have hnorm_sum : ‖dropLast v‖ ^ 2 + r ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs] at h1 ⊢
    have hsplit : ∑ i : Fin d, (v i) ^ 2 = (∑ j : Fin (d - 1), (dropLast v j) ^ 2) + r ^ 2 := by
      have hm : d = (d - 1) + 1 := by omega
      have hsum := Fin.sum_univ_castSucc (fun i : Fin ((d - 1) + 1) => (v ⟨i.val,by omega⟩) ^ 2)
      have hlhs : ∑ i : Fin d, (v i) ^ 2 = ∑ i : Fin ((d - 1) + 1), (v ⟨i.val,by omega⟩) ^ 2 := by
        refine Finset.sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin ((d - 1) + 1))) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val,by omega⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hlhs,hsum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [dropLast,coord,show j.val < d by omega]
    linarith
  have h1ξ : 1 + ‖ξ‖ ^ 2 = (r ^ 2)⁻¹ := by
    dsimp only [ξ]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr_pos),mul_pow,inv_pow]
    have hne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    dsimp only [r] at hnorm_sum hne ⊢
    field_simp [hne]
    linarith [hnorm_sum]
  have hsqrt : Real.sqrt (1 + ‖ξ‖ ^ 2) = r⁻¹ := by
    rw [h1ξ,Real.sqrt_inv,Real.sqrt_sq hr_pos.le]
  refine ⟨ξ,?_,?_⟩
  · have hr2 : (d : ℝ)⁻¹ ≤ r ^ 2 := by
      have h1 : ((Real.sqrt d)⁻¹) ^ 2 ≤ r ^ 2 := by
        dsimp only [r]; nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg d)]
      rwa [inv_pow,Real.sq_sqrt hd_pos.le] at h1
    have hinv_le : (r ^ 2)⁻¹ ≤ (d : ℝ) := by
      have := inv_anti₀ (by positivity : (0 : ℝ) < (d : ℝ)⁻¹) hr2
      rwa [inv_inv] at this
    have hξ2 : ‖ξ‖ ^ 2 ≤ (d : ℝ) := by linarith
    have hsq : ‖ξ‖ ^ 2 ≤ (Real.sqrt d) ^ 2 := by rwa [Real.sq_sqrt hd_pos.le]
    nlinarith [norm_nonneg ξ,Real.sqrt_nonneg d]
  · ext i
    simp only [initial,hsqrt,inv_inv,graph,PiLp.smul_apply,smul_eq_mul]
    by_cases hi : i.val = d - 1
    · have h1 : i = ⟨d - 1,by omega⟩ := Fin.ext hi
      rw [h1]; simp [r]
    · have hilt : i.val < d - 1 := by omega
      simp only [hi,↓reduceIte,coord,hilt,↓reduceDIte,ξ,PiLp.smul_apply,smul_eq_mul,
        dropLast,show i.val < d by omega]
      rw [← mul_assoc,mul_inv_cancel₀ hr_pos.ne',one_mul]

/-- Action of a linear isometry `Q : V d ≃ₗᵢ[ℝ] V d` on unit directions and states. -/
def isoDir {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) (v : Dir d) : Dir d :=
  ⟨Q v.val,by simp [Q.norm_map]⟩

def isoState {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) (z : State d) : State d :=
  (Q z.1,isoDir Q z.2)

theorem isoDir_preserving {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) :
    MeasurePreserving (isoDir Q) (directions d) (directions d) := by
  have hm : Measurable (isoDir Q) := by
    unfold isoDir
    exact (Q.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  refine ⟨hm,?_⟩
  ext S hS
  rw [Measure.map_apply hm hS,directions,Measure.toSphere_apply' _ (hm hS),
    Measure.toSphere_apply' _ hS]
  have he : Ioo (0 : ℝ) 1 • Subtype.val '' (isoDir Q ⁻¹' S) =
      Q ⁻¹' (Ioo (0 : ℝ) 1 • Subtype.val '' S : Set (V d)) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_smul]
    constructor
    · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨r,hr,Q v.val,⟨isoDir Q v,hv,rfl⟩,by simp [map_smul]⟩
    · rintro ⟨r,hr,_,⟨w,hw,rfl⟩,hx⟩
      refine ⟨r,hr,(isoDir Q.symm w).val,⟨isoDir Q.symm w,?_,rfl⟩,?_⟩
      · change isoDir Q (isoDir Q.symm w) ∈ S
        have : isoDir Q (isoDir Q.symm w) = w := by ext i; simp [isoDir]
        rwa [this]
      · have := congrArg Q.symm hx
        simpa [isoDir,map_smul] using this
  rw [he]
  have hmp : MeasurePreserving Q.toHomeomorph.toMeasurableEquiv volume volume := Q.measurePreserving
  exact congrArg _ (hmp.measure_preimage_equiv _)

theorem isoState_preserving {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) (Ω : Set (V d)) :
    MeasurePreserving (isoState Q) (liouville Ω) (liouville (Q '' Ω)) := by
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have : SFinite (dx (Q '' Ω)) := by unfold dx; infer_instance
  have hdx : MeasurePreserving Q (dx Ω) (dx (Q '' Ω)) := by
    unfold dx
    have hpre : Q ⁻¹' (Q '' Ω) = Ω := Q.injective.preimage_image Ω
    refine ⟨Q.continuous.measurable,?_⟩
    ext S hS
    rw [Measure.map_apply Q.continuous.measurable hS,Measure.restrict_apply (Q.continuous.measurable hS),
      Measure.restrict_apply hS]
    have heq : Q ⁻¹' S ∩ Ω = Q ⁻¹' (S ∩ Q '' Ω) := by
      rw [Set.preimage_inter,hpre]
    rw [heq]
    have hmp : MeasurePreserving Q.toHomeomorph.toMeasurableEquiv volume volume := Q.measurePreserving
    exact hmp.measure_preimage_equiv _
  exact hdx.prod (isoDir_preserving Q)

private theorem infDist_image_iso {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) (x : V d) (S : Set (V d)) :
    infDist (Q x) (Q '' S) = infDist x S := by
  rw [infDist,infDist]
  congr 1
  simp only [Metric.infEDist,iInf_image]
  exact iInf_congr fun y => iInf_congr fun _ => Q.isometry x y

theorem sd_image_iso {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) (Ω : Set (V d)) (x : V d) :
    sd (Q '' Ω) (Q x) = sd Ω x := by
  unfold sd
  have h1 : (Q '' Ω)ᶜ = Q '' Ωᶜ := (Set.image_compl_eq Q.bijective).symm
  rw [h1,infDist_image_iso,infDist_image_iso]

theorem sd_image_iso_eq {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) (Ω : Set (V d)) :
    sd (Q '' Ω) = fun y => sd Ω (Q.symm y) := by
  funext y
  have := sd_image_iso Q Ω (Q.symm y)
  simpa using this

theorem frontier_image_iso {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) (Ω : Set (V d)) :
    frontier (Q '' Ω) = Q '' frontier Ω := by
  have hc : closure (Q '' Ω) = Q '' closure Ω := (Q.toHomeomorph.image_closure Ω).symm
  have hi : interior (Q '' Ω) = Q '' interior Ω := (Q.toHomeomorph.image_interior Ω).symm
  rw [frontier,frontier,hc,hi,Set.image_sdiff Q.injective]

theorem normal_image_iso {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) (Ω : Set (V d)) (x : V d) :
    normal (Q '' Ω) (Q x) = Q (normal Ω x) := by
  rw [normal,normal,map_neg]
  congr 1
  apply ext_inner_right ℝ
  intro w
  rw [gradient,gradient,sd_image_iso_eq,InnerProductSpace.toDual_symm_apply,
    Q.inner_map_eq_flip,InnerProductSpace.toDual_symm_apply]
  have hcomp : fderiv ℝ (fun y => sd Ω (Q.symm y)) (Q x) =
      (fderiv ℝ (sd Ω) x).comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    by_cases hd : DifferentiableAt ℝ (sd Ω) x
    · have h0 : HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) x) (Q.symm (Q x)) := by
        simpa using hd.hasFDerivAt
      have h1 := h0.comp (Q x) Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      exact h1.fderiv
    · have hnd : ¬ DifferentiableAt ℝ (fun y => sd Ω (Q.symm y)) (Q x) := by
        intro h
        have h2 := h.comp x Q.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
        have heq : (fun y => sd Ω (Q.symm y)) ∘ Q = sd Ω := by funext z; simp
        rw [heq] at h2
        exact hd h2
      rw [fderiv_zero_of_not_differentiableAt hd,fderiv_zero_of_not_differentiableAt hnd,
        ContinuousLinearMap.zero_comp]
  rw [hcomp,ContinuousLinearMap.comp_apply]
  rfl

theorem domain_image_iso {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) {Ω : Set (V d)} (hΩ : Domain Ω) :
    Domain (Q '' Ω) := by
  refine ⟨hΩ.1,hΩ.2.1.image Q,Q.toHomeomorph.isOpenMap Ω hΩ.2.2.1,
    Q.lipschitzWith.isBounded_image hΩ.2.2.2.1,fun y hy => ?_⟩
  rw [frontier_image_iso] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [sd_image_iso_eq]
  have h1 : ContDiffAt ℝ ∞ (sd Ω) (Q.symm (Q x)) := by simpa using hΩ.2.2.2.2 x hx
  exact h1.comp (Q x) Q.symm.toContinuousLinearEquiv.contDiff.contDiffAt

private theorem iteratedFDeriv_comp_clm_at {d : ℕ} (L : V d →L[ℝ] V d) :
    ∀ (h : ℕ) {f : V d → ℝ} {y : V d}, ContDiffAt ℝ ∞ f (L y) →
      iteratedFDeriv ℝ h (fun z => f (L z)) y =
        (iteratedFDeriv ℝ h f (L y)).compContinuousLinearMap fun _ => L := by
  intro h
  induction h with
  | zero =>
    intro f y _
    ext v; simp [iteratedFDeriv_zero_apply]
  | succ h ih =>
    intro f y hf
    have hnh : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f (L z) :=
      L.continuous.continuousAt.eventually
        (((hf.of_le (m := (1 : ℕ)) (by simp)).eventually (by simp)).mono fun _ hw =>
          hw.differentiableAt one_ne_zero)
    have hfd : fderiv ℝ (fun z => f (L z)) =ᶠ[𝓝 y] fun z => (fderiv ℝ f (L z)).comp L := by
      filter_upwards [hnh] with z hz
      exact (hz.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    ext v
    rw [iteratedFDeriv_succ_apply_right,ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_succ_apply_right]
    have h1 := congrArg (fun M : V d [×h]→L[ℝ] (V d →L[ℝ] ℝ) => M (Fin.init v) (v (Fin.last h)))
      (hfd.iteratedFDeriv (𝕜 := ℝ) h).eq_of_nhds
    rw [h1]
    let B : (V d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (v (Fin.last h))
    let A : (V d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (L (v (Fin.last h)))
    have hf' : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ f (L z)).comp L) y :=
      ((ContinuousLinearMap.compL ℝ (V d) (V d) ℝ).flip L).contDiff.contDiffAt.comp y
        ((hf.fderiv_right (by simp)).comp y L.contDiff.contDiffAt)
    have hcomp1 := congrArg (fun M : V d [×h]→L[ℝ] ℝ => M (Fin.init v))
      (B.iteratedFDeriv_comp_left (hf'.of_le (by simp)) (i := h) le_rfl)
    have hcomp2 := congrArg (fun M : V d [×h]→L[ℝ] ℝ => M (fun i => L (Fin.init v i)))
      (A.iteratedFDeriv_comp_left ((hf.fderiv_right (m := ∞) (by simp)).of_le (by simp)) (i := h) le_rfl)
    have hL : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w (L (v (Fin.last h)))) (L y) :=
      (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hih := congrArg (fun M : V d [×h]→L[ℝ] ℝ => M (Fin.init v)) (ih hL)
    change (B.compContinuousMultilinearMap _) (Fin.init v) =
      (A.compContinuousMultilinearMap _) (fun i => L (Fin.init v i))
    rw [← hcomp1,← hcomp2]
    exact hih

theorem majorants_image_axisPerm {d : ℕ} (hd : 2 ≤ d) (k : Fin d) (neg : Bool)
    {Ω : Set (V d)} {M : ℕ → ℕ} (hM : Majorants Ω M) :
    Majorants (axisPerm hd k neg '' Ω) M := by
  let Q := axisPerm hd k neg
  obtain ⟨hmono,hM2,ρ,hρ,hbd⟩ := hM
  refine ⟨hmono,hM2,ρ,hρ,fun y hy => ?_⟩
  have hx : |sd Ω (Q.symm y)| ≤ ρ := by rwa [sd_image_iso_eq] at hy
  obtain ⟨hs,hb⟩ := hbd (Q.symm y) hx
  refine ⟨?_,fun m h hm I => ?_⟩
  · rw [sd_image_iso_eq]
    exact hs.comp y Q.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  · change |iteratedFDeriv ℝ h (sd (Q '' Ω)) y (fun r => axis (I r))| ≤ (M m : ℝ)
    rw [sd_image_iso_eq]
    have hcomp := iteratedFDeriv_comp_clm_at Q.symm.toContinuousLinearEquiv.toContinuousLinearMap h hs
    have hev := congrArg (fun M' : V d [×h]→L[ℝ] ℝ => M' (fun r => axis (I r))) hcomp
    dsimp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hev
    change |iteratedFDeriv ℝ h (fun z => sd Ω (Q.symm.toContinuousLinearEquiv.toContinuousLinearMap z)) y
      (fun r => axis (I r))| ≤ (M m : ℝ)
    rw [hev]
    choose J s hs_sign hax using fun r : Fin h => axisPerm_symm_axis hd k neg (I r)
    have hfun : (fun r : Fin h => Q.symm.toContinuousLinearEquiv.toContinuousLinearMap (axis (I r))) =
        fun r : Fin h => s r • axis (J r) := funext fun r => hax r
    rw [hfun,ContinuousMultilinearMap.map_smul_univ,smul_eq_mul,abs_mul]
    have hprod_abs : |∏ r : Fin h, s r| = 1 := by
      rw [Finset.abs_prod]
      have h1 : ∀ r : Fin h, |s r| = 1 := fun r => by
        rcases hs_sign r with h | h <;> simp [h]
      simp [h1]
    rw [hprod_abs,one_mul]
    exact hb m h hm J

/-! ## Orbit-level good near returns and isometry transport -/

/-- Good near-return condition with explicit lower bounds on initial depth and incident cosines. -/
def GoodReturn {d : ℕ} (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (q : ℕ) (z : State d) : Prop :=
  (L : ℝ)⁻¹ < sd Ω z.1 ∧ ∃ o, Regular Ω z o ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ q → (L : ℝ)⁻¹ < Charge.alpha Ω o i) ∧
    ∃ s : ℝ, 0 < s ∧ s ≤ L ∧ s ∈ Ico (o.t q) (o.t (q + 1)) ∧ gap o z q s ≤ ε

theorem nearSection_diff_collar_subset_goodReturn {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (L q : ℕ) (ε : ℝ) :
    nearSection Ω L ε q \ ({z | sd Ω z.1 ≤ (L : ℝ)⁻¹} ∪ Collar.visits Ω 0 L (L : ℝ)⁻¹) ⊆
      {z | GoodReturn Ω L ε q z} := by
  rintro z ⟨⟨o,ho,s,hs0,hsL,hsI,hgap⟩,hnotE⟩
  have hsd : (L : ℝ)⁻¹ < sd Ω z.1 := lt_of_not_ge fun h => hnotE (Or.inl h)
  refine ⟨hsd,o,ho,fun i hi1 hiq => ?_,s,hs0,hsL,hsI,hgap⟩
  by_contra hle
  have hle' : Charge.alpha Ω o i ≤ (L : ℝ)⁻¹ := not_lt.mp hle
  apply hnotE
  right
  refine ⟨⟨o,ho⟩,o.t i,⟨?_,?_⟩,?_⟩
  · have h1 : o.t 1 ≤ o.t i := ho.mono.monotone (by exact_mod_cast hi1)
    linarith [ho.2.2.1]
  · have hq' : o.t i ≤ o.t q := ho.mono.monotone (by exact_mod_cast hiq)
    linarith [hsI.1,hsL]
  · have hv := Charge.hit_values hΩ.2.2.1 ho i
    exact ⟨by rw [hv.1]; positivity,by rw [hv.2]; exact hle'⟩

theorem goodReturn_iso {d : ℕ} (Q : V d ≃ₗᵢ[ℝ] V d) {Ω : Set (V d)}
    {L q : ℕ} {ε : ℝ} {z : State d} (hz : GoodReturn Ω L ε q z) :
    GoodReturn (Q '' Ω) L ε q (isoState Q z) := by
  obtain ⟨hsd,o,ho,halpha,s,hs0,hsL,hsI,hgap⟩ := hz
  let o' : Orbit d := ⟨o.t,fun i => Q (o.y i),fun i => Q (o.u i)⟩
  have hat : ∀ i t, o'.atFlight i t = Q (o.atFlight i t) := fun i t => by
    simp [Orbit.atFlight,o',map_add,map_smul]
  have hreg' : Regular (Q '' Ω) (isoState Q z) o' := by
    refine ⟨⟨z.1,ho.1,rfl⟩,ho.2.1,ho.2.2.1,?_,by simp [o',isoState,isoDir,ho.2.2.2.2.1],
      ho.2.2.2.2.2.1,ho.2.2.2.2.2.2.1,ho.2.2.2.2.2.2.2.1,fun i => ?_⟩
    · rw [hat,ho.2.2.2.1]; rfl
    · have hi := ho.2.2.2.2.2.2.2.2 i
      refine ⟨by rw [frontier_image_iso]; exact ⟨o.y i,hi.1,rfl⟩,
        by simp [o',Q.norm_map,hi.2.1],?_,?_,?_,fun t ht => ?_⟩
      · simp only [o',normal_image_iso,Q.inner_map_map]; exact hi.2.2.1
      · simp only [o',normal_image_iso,reflect,Q.inner_map_map]
        rw [hi.2.2.2.1]; simp [reflect,map_sub,map_smul]
      · rw [hat,hi.2.2.2.2.1]
      · rw [hat]; exact ⟨o.atFlight i t,hi.2.2.2.2.2 t ht,rfl⟩
  refine ⟨by simpa [isoState,sd_image_iso] using hsd,o',hreg',fun i hi1 hiq => ?_,s,hs0,hsL,hsI,?_⟩
  · have ha : Charge.alpha (Q '' Ω) o' i = Charge.alpha Ω o i := by
      simp [Charge.alpha,o',normal_image_iso,Q.inner_map_map]
    rw [ha]; exact halpha i hi1 hiq
  · unfold gap
    rw [hat]
    simp only [isoState,isoDir,o',← map_sub,Q.norm_map]
    exact hgap

/-! ## Liouville measure bound in the `(x, ξ)` slope chart -/

private theorem initial_norm_eq_one {d : ℕ} (hd : 2 ≤ d) (ξ : V (d - 1)) :
    ‖initial (d := d) ξ‖ = 1 := by
  have hsq : ‖initial (d := d) ξ‖ ^ 2 = 1 := by
    rw [initial,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0 : ℝ) < (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹),
      mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
    have hgn : ‖graph (d := d) ξ‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs,sq_abs]
      have hm : d = (d - 1) + 1 := by omega
      have hsum := Fin.sum_univ_castSucc (fun i : Fin ((d - 1) + 1) => (graph (d := d) ξ ⟨i.val,by omega⟩) ^ 2)
      have hlhs : ∑ i : Fin d, (graph (d := d) ξ i) ^ 2 =
          ∑ i : Fin ((d - 1) + 1), (graph (d := d) ξ ⟨i.val,by omega⟩) ^ 2 :=
        Finset.sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin ((d - 1) + 1))) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val,by omega⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hlhs,hsum,add_comm]
      congr 1
      · simp [graph,Fin.last]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [graph,coord,show j.val ≠ d - 1 by omega,j.isLt]
    rw [hgn,inv_mul_cancel₀ (by positivity)]
  nlinarith [norm_nonneg (initial (d := d) ξ)]

/-- Slope chart map `(x, ξ) ↦ (x, initial ξ)` from `Input d` to `State d`. -/
def stateChart {d : ℕ} (hd : 2 ≤ d) (z : Input d) : State d :=
  (position d z,⟨initial (d := d) (Jet.slope d z),by
    simpa [mem_sphere_zero_iff_norm] using initial_norm_eq_one hd (Jet.slope d z)⟩)

/-- Liouville measure of a slope-chart image is bounded by `d` times Lebesgue volume on `Input d`. -/
theorem liouville_stateChart_le {d : ℕ} (hd : 2 ≤ d) (Ω : Set (V d)) (S : Set (Input d)) :
    liouville Ω (stateChart hd '' S) ≤ (d : ℝ≥0∞) * volume S := by
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  let H : Set (Input d) := toMeasurable volume S
  have hH_meas : MeasurableSet H := measurableSet_toMeasurable volume S
  have hS_sub : S ⊆ H := subset_toMeasurable volume S
  have hH_vol : volume H = volume S := measure_toMeasurable S
  let pIn : Fin (d + (d - 1)) → Prop := fun i => i.val < d
  let eLeft : Fin d ≃ {i : Fin (d + (d - 1)) // pIn i} :=
    { toFun := fun i => ⟨⟨i.val,by omega⟩,i.isLt⟩
      invFun := fun i => ⟨i.1.val,i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eRight : Fin (d - 1) ≃ {i : Fin (d + (d - 1)) // ¬ pIn i} :=
    { toFun := fun j => ⟨⟨d + j.val,by omega⟩,by dsimp only [pIn]; omega⟩
      invFun := fun j => ⟨j.1.val - d,by have := j.1.isLt; have := j.2; dsimp only [pIn] at this; omega⟩
      left_inv := fun j => Fin.ext (by simp)
      right_inv := fun j => Subtype.ext (Fin.ext (by
        have := j.2; dsimp only [pIn] at this; dsimp only; omega)) }
  let splitPi : (Fin (d + (d - 1)) → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin (d - 1) → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) pIn).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eLeft).symm
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRight).symm)
  have hsplitPi_mp : MeasurePreserving splitPi volume volume :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) pIn).trans
      ((measurePreserving_piCongrLeft (fun _ => volume) eLeft).symm.prod
        (measurePreserving_piCongrLeft (fun _ => volume) eRight).symm)
  let eOf (k : ℕ) : V k ≃ᵐ (Fin k → ℝ) :=
    { toEquiv := WithLp.equiv 2 (Fin k → ℝ)
      measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable
      measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable }
  have heOf_mp (k : ℕ) : MeasurePreserving (eOf k) volume volume := PiLp.volume_preserving_ofLp (Fin k)
  let splitIn : Input d ≃ᵐ V d × V (d - 1) :=
    (eOf (d + (d - 1))).trans (splitPi.trans (MeasurableEquiv.prodCongr (eOf d).symm (eOf (d - 1)).symm))
  have hsplit_mp : MeasurePreserving splitIn volume volume :=
    (heOf_mp _).trans (hsplitPi_mp.trans ((heOf_mp d).symm.prod (heOf_mp (d - 1)).symm))
  have hsplit_apply : ∀ z : Input d, splitIn z = (position d z,Jet.slope d z) := by
    intro z
    apply Prod.ext
    · ext j
      simp only [position,coord,show j.val < d + (d - 1) by omega,↓reduceDIte]
      rfl
    · ext j
      simp only [Jet.slope,coord,show d + j.val < d + (d - 1) by omega,↓reduceDIte]
      rfl
  let H' : Set (V d × V (d - 1)) := splitIn.symm ⁻¹' H
  have hH'_meas : MeasurableSet H' := hH_meas.preimage splitIn.symm.measurable
  have hH'_vol : volume H' = volume S := by
    rw [← hH_vol]; exact hsplit_mp.symm.measure_preimage_equiv H
  let lastIdx : Fin d := ⟨d - 1,by omega⟩
  let dirSlope : Dir d → V (d - 1) := fun v => (v.val lastIdx)⁻¹ • dropLast v.val
  have hds_meas : Measurable dirSlope := by
    unfold dirSlope dropLast
    have h1 : Measurable (fun v : Dir d => (v.val lastIdx)⁻¹) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) lastIdx).continuous.comp continuous_subtypeVal).measurable.inv
    have h2 : Measurable (fun v : Dir d => WithLp.toLp 2 fun i : Fin (d - 1) => coord v.val i.val) := by
      have hc : Continuous (fun v : Dir d => WithLp.toLp 2 fun i : Fin (d - 1) => coord v.val i.val) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        simp only [coord,show i.val < d by omega,↓reduceDIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val,by omega⟩ : Fin d)).continuous.comp continuous_subtypeVal
      exact hc.measurable
    exact h1.smul h2
  let posHem : Set (Dir d) := {v : Dir d | 0 < v.val lastIdx}
  have hpos_meas : MeasurableSet posHem :=
    (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) lastIdx).continuous.comp continuous_subtypeVal)).measurableSet
  let T : Set (State d) := {p : State d | p.2 ∈ posHem ∧ (p.1,dirSlope p.2) ∈ H'}
  have hT_meas : MeasurableSet T :=
    (hpos_meas.preimage measurable_snd).inter
      (hH'_meas.preimage (measurable_fst.prodMk (hds_meas.comp measurable_snd)))
  have hsub : stateChart hd '' S ⊆ T := by
    rintro _ ⟨z,hzS,rfl⟩
    have hlast_pos : 0 < initial (d := d) (Jet.slope d z) lastIdx := by
      simp only [initial,graph,lastIdx,PiLp.smul_apply,smul_eq_mul,↓reduceIte,mul_one]
      positivity
    refine ⟨hlast_pos,?_⟩
    have hds_eq : dirSlope (stateChart hd z).2 = Jet.slope d z := by
      ext j
      simp only [dirSlope,stateChart,dropLast,initial,graph,coord,lastIdx,PiLp.smul_apply,
        smul_eq_mul,show j.val < d by omega,show j.val < d - 1 from j.isLt,
        show j.val ≠ d - 1 by omega,↓reduceDIte,↓reduceIte,mul_one]
      have hpos : (0 : ℝ) < Real.sqrt (1 + ‖Jet.slope d z‖ ^ 2) := by positivity
      rw [inv_inv,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
    rw [show (stateChart hd z).1 = position d z from rfl,hds_eq,← hsplit_apply z]
    change splitIn.symm (splitIn z) ∈ H
    simpa using hS_sub hzS
  refine (measure_mono hsub).trans ?_
  have hliou : liouville Ω T ≤ ((volume : Measure (V d)).prod (directions d)) T := by
    unfold liouville dx
    exact Measure.prod_mono Measure.restrict_le_self le_rfl T
  refine hliou.trans ?_
  rw [Measure.prod_apply hT_meas]
  have hslice : ∀ x : V d,
      directions d (Prod.mk x ⁻¹' T) ≤ (d : ℝ≥0∞) * volume (Prod.mk x ⁻¹' H') := by
    intro x
    let Ax : Set (V (d - 1)) := Prod.mk x ⁻¹' H'
    have hAx_meas : MeasurableSet Ax := hH'_meas.preimage measurable_prodMk_left
    have hTx_meas : MeasurableSet (Prod.mk x ⁻¹' T) := hT_meas.preimage measurable_prodMk_left
    rw [directions,Measure.toSphere_apply' _ hTx_meas]
    simp only [V,finrank_euclideanSpace,Fintype.card_fin]
    refine mul_le_mul_right ?_ _
    have hm' : d = (d - 1) + 1 := by omega
    let eV : V d ≃ᵐ ℝ × V (d - 1) :=
      (eOf d).trans
        (((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hm')).trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((d - 1) + 1) => ℝ) (Fin.last (d - 1)))).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (eOf (d - 1)).symm))
    have heV_mp : MeasurePreserving eV volume volume :=
      (heOf_mp d).trans
        (((measurePreserving_piCongrLeft (fun _ => volume) (finCongr hm')).trans
          (volume_preserving_piFinSuccAbove (fun _ : Fin ((d - 1) + 1) => ℝ) (Fin.last (d - 1)))).trans
          ((MeasurePreserving.id _).prod (heOf_mp (d - 1)).symm))
    let C : Set (ℝ × V (d - 1)) := {p | p.1 ∈ Ioo 0 1 ∧ p.1⁻¹ • p.2 ∈ Ax}
    have hC_meas : MeasurableSet C :=
      (measurableSet_Ioo.preimage measurable_fst).inter
        (hAx_meas.preimage (measurable_fst.inv.smul measurable_snd))
    have hcone_sub : Ioo (0 : ℝ) 1 • Subtype.val '' (Prod.mk x ⁻¹' T) ⊆ eV ⁻¹' C := by
      rintro _ ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
      have hvl : 0 < v.val lastIdx := hv.1
      have hvle : v.val lastIdx ≤ 1 := by
        have h1 : |v.val lastIdx| ≤ ‖v.val‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v.val lastIdx
        have h2 : ‖v.val‖ = 1 := by simp
        linarith [le_abs_self (v.val lastIdx)]
      have he1 : (eV (r • v.val)).1 = r * v.val lastIdx := rfl
      have he2 : (eV (r • v.val)).2 = r • dropLast v.val := by
        ext j
        simp only [dropLast,coord,PiLp.smul_apply,smul_eq_mul,show j.val < d by omega,↓reduceDIte]
        change (r • v.val).ofLp ((finCongr hm').symm ((Fin.last (d - 1)).succAbove j)) = _
        have hidx : (finCongr hm').symm ((Fin.last (d - 1)).succAbove j) = ⟨j.val,by omega⟩ := by
          ext; simp [Fin.succAbove_last]
        rw [hidx]; rfl
      refine ⟨⟨by rw [he1]; exact mul_pos hr.1 hvl,by rw [he1]; nlinarith [hr.1,hr.2,hvl,hvle]⟩,?_⟩
      rw [he1,he2,mul_inv,smul_smul,mul_right_comm,inv_mul_cancel₀ hr.1.ne',one_mul]
      exact hv.2
    refine (measure_mono hcone_sub).trans ?_
    rw [heV_mp.measure_preimage_equiv]
    change (volume.prod volume) C ≤ volume Ax
    rw [Measure.prod_apply hC_meas]
    have hinner : ∀ t : ℝ, volume (Prod.mk t ⁻¹' C) ≤ (Ioo (0 : ℝ) 1).indicator (fun _ => volume Ax) t := by
      intro t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem ht]
        have heq : Prod.mk t ⁻¹' C = (fun ξ : V (d - 1) => t⁻¹ • ξ) ⁻¹' Ax := by
          ext ξ; simp only [Set.mem_preimage,Set.mem_ofPred_eq,C,ht,true_and]
        rw [heq]
        have hsmul : volume ((fun ξ : V (d - 1) => t⁻¹ • ξ) ⁻¹' Ax) =
            ENNReal.ofReal (|t| ^ Module.finrank ℝ (V (d - 1))) * volume Ax := by
          have := Measure.addHaar_preimage_smul (μ := (volume : Measure (V (d - 1))))
            (inv_ne_zero ht.1.ne') Ax
          simpa [abs_inv,inv_inv,ENNReal.ofReal_pow (abs_nonneg t)] using this
        rw [hsmul,abs_of_pos ht.1]
        have hpow : t ^ Module.finrank ℝ (V (d - 1)) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
        exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _).trans_eq (by simp)
      · rw [indicator_of_notMem ht]
        have heq : Prod.mk t ⁻¹' C = ∅ := by
          ext ξ; simp only [Set.mem_preimage,Set.mem_ofPred_eq,C,ht,false_and,mem_empty_iff_false]
        rw [heq,measure_empty]
    calc ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' C) ∂volume
        ≤ ∫⁻ t : ℝ, (Ioo (0 : ℝ) 1).indicator (fun _ => volume Ax) t ∂volume := lintegral_mono hinner
      _ = volume Ax * volume (Ioo (0 : ℝ) 1) := lintegral_indicator_const measurableSet_Ioo _
      _ = volume Ax := by simp [Real.volume_Ioo]
  calc ∫⁻ x : V d, directions d (Prod.mk x ⁻¹' T) ∂volume
      ≤ ∫⁻ x : V d, (d : ℝ≥0∞) * volume (Prod.mk x ⁻¹' H') ∂volume := lintegral_mono hslice
    _ = (d : ℝ≥0∞) * ∫⁻ x : V d, volume (Prod.mk x ⁻¹' H') ∂volume :=
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d)
    _ = (d : ℝ≥0∞) * volume H' := by
        congr 1; exact (Measure.prod_apply hH'_meas).symm
    _ = (d : ℝ≥0∞) * volume S := by rw [hH'_vol]

end Tubes
end Weyl
