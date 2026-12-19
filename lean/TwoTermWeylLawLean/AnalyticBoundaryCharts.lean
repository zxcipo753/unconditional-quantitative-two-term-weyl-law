module

public import TwoTermWeylLawLean.ComplexBilliardIterates
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal Classical

namespace Weyl
namespace Analytic

open Tubes

/-! ## Lipschitz volume pushforward on Euclidean space -/

/-- Any `K`-Lipschitz map on a subset `s ⊆ V n` scales Lebesgue volume by at most `K ^ n`. -/
theorem volume_image_le_of_lipschitzOnWith {n : ℕ} {K : NNReal} {f : V n → V n} {s : Set (V n)}
    (hf : LipschitzOnWith K f s) :
    volume (f '' s) ≤ ((K : ℝ≥0∞) ^ n) * volume s := by
  have hdim : Module.finrank ℝ (V n) = n := finrank_euclideanSpace_fin
  let μH : Measure (V n) := Measure.hausdorffMeasure (Module.finrank ℝ (V n) : ℝ)
  have heq : (volume : Measure (V n)) = Measure.addHaarScalarFactor (volume : Measure (V n)) μH • μH :=
    Measure.isAddLeftInvariant_eq_smul (volume : Measure (V n)) μH
  rw [heq]
  simp only [smul_apply]
  have hH : μH (f '' s) ≤ ((K : ℝ≥0∞) ^ n) * μH s := by
    have h1 := hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ (V n) : ℝ)) (Nat.cast_nonneg _)
    rw [ENNReal.rpow_natCast] at h1
    simpa only [μH,hdim] using h1
  calc (Measure.addHaarScalarFactor (volume : Measure (V n)) μH : ℝ≥0∞) * μH (f '' s)
      ≤ (Measure.addHaarScalarFactor (volume : Measure (V n)) μH : ℝ≥0∞) * (((K : ℝ≥0∞) ^ n) * μH s) :=
        mul_le_mul_right hH _
    _ = ((K : ℝ≥0∞) ^ n) * ((Measure.addHaarScalarFactor (volume : Measure (V n)) μH : ℝ≥0∞) * μH s) := by ring

/-! ## Householder orthonormal frames and tangent embeddings -/

/-- Explicit Householder linear isometry sending `axis (d - 1)` to a given unit vector `e`. -/
def householderIso {d : ℕ} (hd : 2 ≤ d) (e : V d) (_he : ‖e‖ = 1) : V d ≃ₗᵢ[ℝ] V d :=
  let eL : V d := axis ⟨d - 1,by omega⟩
  if h : e = eL then LinearIsometryEquiv.refl ℝ (V d)
  else
    let w : V d := ‖e - eL‖⁻¹ • (e - eL)
    have hw1 : ‖w‖ = 1 := by
      have hne : e - eL ≠ 0 := sub_ne_zero.mpr h
      dsimp only [w]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hinvol : ∀ x : V d, reflect w (reflect w x) = x := fun x => by
      unfold reflect
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw1,one_pow,mul_one]
      module
    have hnorm : ∀ x : V d, ‖reflect w x‖ = ‖x‖ := fun x => by
      have hsq : ‖reflect w x‖ ^ 2 = ‖x‖ ^ 2 := by
        unfold reflect
        rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hw1,mul_one,sq_abs,real_inner_smul_right]
        ring
      nlinarith [norm_nonneg (reflect w x),norm_nonneg x]
    { toFun := reflect w
      invFun := reflect w
      left_inv := hinvol
      right_inv := hinvol
      map_add' := fun x y => by unfold reflect; rw [inner_add_left]; module
      map_smul' := fun c x => by unfold reflect; rw [real_inner_smul_left]; simp only [RingHom.id_apply]; module
      norm_map' := hnorm }

theorem householderIso_last {d : ℕ} (hd : 2 ≤ d) (e : V d) (he : ‖e‖ = 1) :
    householderIso hd e he (axis ⟨d - 1,by omega⟩) = e := by
  dsimp only [householderIso]
  split_ifs with h
  · simpa using h.symm
  · set eL : V d := axis ⟨d - 1,by omega⟩
    have heL : ‖eL‖ = 1 := by simp [eL,axis]
    have hne : e - eL ≠ 0 := sub_ne_zero.mpr h
    have hnp : 0 < ‖e - eL‖ := norm_pos_iff.mpr hne
    have hsq : ‖e - eL‖ ^ 2 = 2 - 2 * ⟪e, eL⟫ := by
      rw [norm_sub_sq_real,he,heL]; ring
    have hdot : ⟪eL, e - eL⟫ = ⟪e, eL⟫ - 1 := by
      rw [inner_sub_right,real_inner_comm,real_inner_self_eq_norm_sq,heL,one_pow]
    change reflect (‖e - eL‖⁻¹ • (e - eL)) eL = e
    unfold reflect
    rw [real_inner_smul_right,smul_smul,hdot]
    have hcoeff : 2 * (‖e - eL‖⁻¹ * (⟪e, eL⟫ - 1)) * ‖e - eL‖⁻¹ = -1 := by
      have hne' : ‖e - eL‖ ≠ 0 := hnp.ne'
      have h2 : 2 * (⟪e, eL⟫ - 1) = -(‖e - eL‖ ^ 2) := by linarith
      calc 2 * (‖e - eL‖⁻¹ * (⟪e, eL⟫ - 1)) * ‖e - eL‖⁻¹
          = (2 * (⟪e, eL⟫ - 1)) * (‖e - eL‖ ^ 2)⁻¹ := by rw [sq]; ring
        _ = (-(‖e - eL‖ ^ 2)) * (‖e - eL‖ ^ 2)⁻¹ := by rw [h2]
        _ = -1 := by rw [neg_mul,mul_inv_cancel₀ (pow_ne_zero 2 hne')]
    rw [hcoeff]; module

/-- Isometric embedding of `V (d - 1)` onto the hyperplane orthogonal to `Q (axis (d - 1))`. -/
def embedTang {d : ℕ} (_hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ : V (d - 1)) : V d :=
  Q (WithLp.toLp 2 fun i : Fin d => if h : i.val < d - 1 then ξ ⟨i.val,h⟩ else 0)

/-- Orthogonal projection of `V d` onto `V (d - 1)` in the frame `Q`. -/
def projTang {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (x : V d) : V (d - 1) :=
  WithLp.toLp 2 fun j : Fin (d - 1) => (Q.symm x) ⟨j.val,by omega⟩

/-- Complexified tangent embedding `CV (d - 1) → CV d` associated with the real isometry `Q`. -/
def embedTangC {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ : CV (d - 1)) : CV d :=
  fun i => ∑ j : Fin (d - 1), ξ j * ((Q (axis ⟨j.val,by omega⟩) i : ℝ) : ℂ)

lemma embedTang_norm {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ : V (d - 1)) :
    ‖embedTang hd Q ξ‖ = ‖ξ‖ := by
  dsimp only [embedTang]
  rw [Q.norm_map]
  have hsq : ‖WithLp.toLp 2 (fun i : Fin d => if h : i.val < d - 1 then ξ ⟨i.val,h⟩ else 0)‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    have hm : d = (d - 1) + 1 := by omega
    have hbij : ∑ i : Fin d, ‖(WithLp.toLp 2 fun k : Fin d => if h : k.val < d - 1 then ξ ⟨k.val,h⟩ else 0) i‖ ^ 2 =
        ∑ i : Fin ((d - 1) + 1), ‖if h : i.val < d - 1 then ξ ⟨i.val,h⟩ else 0‖ ^ 2 :=
      Finset.sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin ((d - 1) + 1))) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val,by omega⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hbij,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.is_lt,↓reduceDIte,Fin.val_last,lt_self_iff_false,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin d => if h : i.val < d - 1 then ξ ⟨i.val,h⟩ else 0),
    norm_nonneg ξ]

lemma embedTang_sub {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ₁ ξ₂ : V (d - 1)) :
    embedTang hd Q (ξ₁ - ξ₂) = embedTang hd Q ξ₁ - embedTang hd Q ξ₂ := by
  dsimp only [embedTang]
  rw [← map_sub]
  congr 1; ext i; simp only [PiLp.sub_apply]; split_ifs <;> simp

lemma embedTang_zero {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) :
    embedTang hd Q 0 = 0 := by
  dsimp only [embedTang]
  have : (WithLp.toLp 2 fun i : Fin d => if h : i.val < d - 1 then (0 : V (d - 1)) ⟨i.val,h⟩ else 0) = 0 := by
    ext i; dsimp only; split_ifs <;> simp
  rw [this,map_zero]

lemma embedTang_orth {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ : V (d - 1)) :
    ⟪embedTang hd Q ξ, Q (axis ⟨d - 1,by omega⟩)⟫ = 0 := by
  dsimp only [embedTang]
  rw [Q.inner_map_map,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,axis,EuclideanSpace.single]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = ⟨d - 1,by omega⟩
  · subst hi; simp
  · simp [Ne.symm hi]

lemma projTang_embedTang {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ : V (d - 1)) :
    projTang hd Q (embedTang hd Q ξ) = ξ := by
  ext j
  simp [projTang,embedTang]

lemma projTang_norm_le {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (x : V d) :
    ‖projTang hd Q x‖ ≤ ‖x‖ := by
  have hsq : ‖projTang hd Q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← Q.symm.norm_map x,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    have hbij : ∑ i : Fin d, ‖Q.symm x i‖ ^ 2 =
        ∑ i : Fin ((d - 1) + 1), ‖Q.symm x ⟨i.val,by omega⟩‖ ^ 2 :=
      Finset.sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin ((d - 1) + 1))) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val,by omega⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hbij,Fin.sum_univ_castSucc]
    have hnn : 0 ≤ ‖Q.symm x ⟨d - 1,by omega⟩‖ ^ 2 := sq_nonneg _
    simpa [projTang] using hnn
  nlinarith [norm_nonneg (projTang hd Q x),norm_nonneg x]

lemma projTang_sub {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (x y : V d) :
    projTang hd Q (x - y) = projTang hd Q x - projTang hd Q y := by
  ext j; simp [projTang,map_sub]

lemma projTang_last {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) :
    projTang hd Q (Q (axis ⟨d - 1,by omega⟩)) = 0 := by
  ext j
  simp [projTang,axis,EuclideanSpace.single,show j.val ≠ d - 1 by omega]

lemma decomp_along_frame {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (x : V d) :
    x = embedTang hd Q (projTang hd Q x) + ⟪x, Q (axis ⟨d - 1,by omega⟩)⟫ • Q (axis ⟨d - 1,by omega⟩) := by
  apply Q.symm.injective
  rw [map_add,map_smul,Q.symm_apply_apply]
  have hinner : ⟪x, Q (axis ⟨d - 1,by omega⟩)⟫ = (Q.symm x) ⟨d - 1,by omega⟩ := by
    rw [← Q.symm.inner_map_map,Q.symm_apply_apply,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,axis,EuclideanSpace.single]
    rw [Finset.sum_eq_single ⟨d - 1,by omega⟩]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hinner]
  ext i
  dsimp only [embedTang,projTang]
  rw [Q.symm_apply_apply]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,axis,EuclideanSpace.single]
  by_cases hi : i.val < d - 1
  · have hne : i ≠ ⟨d - 1,by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    simp [hi,Ne.symm hne]
  · have hival : i.val = d - 1 := by have := i.isLt; omega
    have heq : i = ⟨d - 1,by omega⟩ := Fin.ext hival
    rw [heq]; simp

lemma embedTangC_r2c {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ : V (d - 1)) :
    embedTangC hd Q (r2c ξ) = r2c (embedTang hd Q ξ) := by
  have hvec : (WithLp.toLp 2 fun i : Fin d => if h : i.val < d - 1 then ξ ⟨i.val,h⟩ else 0) =
      ∑ j : Fin (d - 1), ξ j • axis ⟨j.val,by omega⟩ := by
    apply ext_inner_right ℝ; intro w
    rw [sum_inner,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,real_inner_smul_left]
    have hbij : ∑ i : Fin d, w i * (if h : i.val < d - 1 then ξ ⟨i.val,h⟩ else 0) =
        ∑ i : Fin ((d - 1) + 1), w ⟨i.val,by omega⟩ * (if h : i.val < d - 1 then ξ ⟨i.val,h⟩ else 0) :=
      Finset.sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin ((d - 1) + 1))) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val,by omega⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hbij,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.is_lt,↓reduceDIte,Fin.val_last,lt_self_iff_false,mul_zero,add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,axis,EuclideanSpace.single]
    rw [Finset.sum_eq_single ⟨j.val,by omega⟩]
    · simp [mul_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hQ : embedTang hd Q ξ = ∑ j : Fin (d - 1), ξ j • Q (axis ⟨j.val,by omega⟩) := by
    dsimp only [embedTang]; rw [hvec,map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
  funext i
  unfold embedTangC r2c
  rw [hQ]
  have hcoord : (∑ j : Fin (d - 1), ξ j • Q (axis ⟨j.val,by omega⟩)) i =
      ∑ j : Fin (d - 1), ξ j * Q (axis ⟨j.val,by omega⟩) i := by
    have h1 : ⟪∑ j : Fin (d - 1), ξ j • Q (axis ⟨j.val,by omega⟩), axis i⟫ =
        (∑ j : Fin (d - 1), ξ j • Q (axis ⟨j.val,by omega⟩)) i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct,star_trivial,axis,EuclideanSpace.single]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← h1,sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,axis,EuclideanSpace.single]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcoord,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_mul]

lemma norm_embedTangC_le {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ : CV (d - 1)) :
    ‖embedTangC hd Q ξ‖ ≤ (d : ℝ) * ‖ξ‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  dsimp only [embedTangC]
  calc ‖∑ j : Fin (d - 1), ξ j * ((Q (axis ⟨j.val,by omega⟩) i : ℝ) : ℂ)‖
      ≤ ∑ j : Fin (d - 1), ‖ξ j * ((Q (axis ⟨j.val,by omega⟩) i : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (d - 1), ‖ξ‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        have h1 : |Q (axis ⟨j.val,by omega⟩) i| ≤ 1 := by
          have ha : |Q (axis ⟨j.val,by omega⟩) i| ≤ ‖Q (axis ⟨j.val,by omega⟩)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Q (axis ⟨j.val,by omega⟩)) i
          rw [Q.norm_map,show ‖(axis ⟨j.val,by omega⟩ : V d)‖ = 1 by simp [axis]] at ha
          exact ha
        exact (mul_le_mul (norm_le_pi_norm ξ j) h1 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = ((d - 1 : ℕ) : ℝ) * ‖ξ‖ := by simp
    _ ≤ (d : ℝ) * ‖ξ‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show d - 1 ≤ d by omega)) (norm_nonneg _)

lemma embedTangC_sub {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d) (ξ₁ ξ₂ : CV (d - 1)) :
    embedTangC hd Q (ξ₁ - ξ₂) = embedTangC hd Q ξ₁ - embedTangC hd Q ξ₂ := by
  funext i; dsimp only [embedTangC,Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring

lemma differentiableOn_embedTangC {d : ℕ} (hd : 2 ≤ d) (Q : V d ≃ₗᵢ[ℝ] V d)
    {ξ : ℂ → CV (d - 1)} {U : Set ℂ} (hξ : DifferentiableOn ℂ ξ U) :
    DifferentiableOn ℂ (fun z => embedTangC hd Q (ξ z)) U := by
  rw [differentiableOn_cv_iff]
  intro i
  exact DifferentiableOn.fun_sum fun j _ =>
    (differentiableOn_cv_iff.mp hξ j).mul (differentiableOn_const _)

/-! ## Splitting `V (2 * (d - 1))` into position and velocity chart coordinates -/

def splitLeft {d : ℕ} (x : V (2 * (d - 1))) : V (d - 1) :=
  WithLp.toLp 2 fun j : Fin (d - 1) => x ⟨j.val,by omega⟩

def splitRight {d : ℕ} (x : V (2 * (d - 1))) : V (d - 1) :=
  WithLp.toLp 2 fun j : Fin (d - 1) => x ⟨(d - 1) + j.val,by omega⟩

def joinPair {d : ℕ} (ξ η : V (d - 1)) : V (2 * (d - 1)) :=
  WithLp.toLp 2 fun k : Fin (2 * (d - 1)) =>
    if h : k.val < d - 1 then ξ ⟨k.val,h⟩ else η ⟨k.val - (d - 1),by omega⟩

lemma splitLeft_joinPair {d : ℕ} (ξ η : V (d - 1)) : splitLeft (joinPair ξ η) = ξ := by
  ext j; simp [splitLeft,joinPair]

lemma splitRight_joinPair {d : ℕ} (ξ η : V (d - 1)) : splitRight (joinPair ξ η) = η := by
  ext j
  simp [splitRight,joinPair]

lemma joinPair_split {d : ℕ} (x : V (2 * (d - 1))) :
    joinPair (splitLeft x) (splitRight x) = x := by
  ext k
  dsimp only [joinPair,splitLeft,splitRight]
  split_ifs with h
  · rfl
  · exact congrArg x (Fin.ext (by dsimp only; omega))

lemma splitLeft_sub {d : ℕ} (x y : V (2 * (d - 1))) : splitLeft (x - y) = splitLeft x - splitLeft y := by
  ext j; simp [splitLeft]

lemma splitRight_sub {d : ℕ} (x y : V (2 * (d - 1))) : splitRight (x - y) = splitRight x - splitRight y := by
  ext j; simp [splitRight]

lemma splitLeft_add {d : ℕ} (x y : V (2 * (d - 1))) : splitLeft (x + y) = splitLeft x + splitLeft y := by
  ext j; simp [splitLeft]

lemma splitRight_add {d : ℕ} (x y : V (2 * (d - 1))) : splitRight (x + y) = splitRight x + splitRight y := by
  ext j; simp [splitRight]

lemma splitLeft_smul {d : ℕ} (c : ℝ) (x : V (2 * (d - 1))) : splitLeft (c • x) = c • splitLeft x := by
  ext j; simp [splitLeft]

lemma splitRight_smul {d : ℕ} (c : ℝ) (x : V (2 * (d - 1))) : splitRight (c • x) = c • splitRight x := by
  ext j; simp [splitRight]

lemma norm_sq_split {d : ℕ} (x : V (2 * (d - 1))) :
    ‖x‖ ^ 2 = ‖splitLeft x‖ ^ 2 + ‖splitRight x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have hm : 2 * (d - 1) = (d - 1) + (d - 1) := by omega
  have hbij : ∑ k : Fin (2 * (d - 1)), ‖x k‖ ^ 2 =
      ∑ k : Fin ((d - 1) + (d - 1)), ‖x ⟨k.val,by omega⟩‖ ^ 2 :=
    Finset.sum_bij (fun k _ => (⟨k.val,by omega⟩ : Fin ((d - 1) + (d - 1)))) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun k _ => ⟨⟨k.val,by omega⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
  rw [hbij,Fin.sum_univ_add]
  rfl

lemma norm_splitLeft_le {d : ℕ} (x : V (2 * (d - 1))) : ‖splitLeft x‖ ≤ ‖x‖ := by
  have h := norm_sq_split x
  nlinarith [norm_nonneg x,norm_nonneg (splitLeft x),sq_nonneg ‖splitRight x‖]

lemma norm_splitRight_le {d : ℕ} (x : V (2 * (d - 1))) : ‖splitRight x‖ ≤ ‖x‖ := by
  have h := norm_sq_split x
  nlinarith [norm_nonneg x,norm_nonneg (splitRight x),sq_nonneg ‖splitLeft x‖]

lemma norm_le_two_mul_max_split {d : ℕ} (x : V (2 * (d - 1))) :
    ‖x‖ ≤ 2 * max ‖splitLeft x‖ ‖splitRight x‖ := by
  have h := norm_sq_split x
  set m := max ‖splitLeft x‖ ‖splitRight x‖
  have h1 : ‖splitLeft x‖ ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith [norm_nonneg (splitLeft x),le_max_left ‖splitLeft x‖ ‖splitRight x‖]) (le_max_left _ _)
  have h2 : ‖splitRight x‖ ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith [norm_nonneg (splitRight x),le_max_right ‖splitLeft x‖ ‖splitRight x‖]) (le_max_right _ _)
  have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
  nlinarith [norm_nonneg x]

/-! ## Uniform analytic boundary & sphere charts -/

/-- A uniform real-analytic chart on `frontier Ω × S^{d-1}` around `(y₀, u₀)`. -/
structure BoundaryChart (d : ℕ) (Ω : Set (V d)) (cd : ComplexBoundaryData d Ω)
    (δ_ch C_ch : ℝ) (p₀ : V d × V d) where
  hd : 2 ≤ d
  Ψ : V (2 * (d - 1)) → V d × V d
  k_ax : Fin d
  neg_ax : Bool
  map_zero : Ψ 0 = p₀
  mem_bdry : ∀ x ∈ ball (0 : V (2 * (d - 1))) δ_ch, (Ψ x).1 ∈ frontier Ω ∧ ‖(Ψ x).2‖ = 1
  hemisphere : ∀ x ∈ ball (0 : V (2 * (d - 1))) δ_ch,
    (2 * Real.sqrt d)⁻¹ ≤ (axisPerm hd k_ax neg_ax (Ψ x).2) ⟨d - 1,by omega⟩
  lip_hi : ∀ x₁ ∈ ball (0 : V (2 * (d - 1))) δ_ch, ∀ x₂ ∈ ball (0 : V (2 * (d - 1))) δ_ch,
    dist (Ψ x₁) (Ψ x₂) ≤ 2 * ‖x₁ - x₂‖
  lip_lo : ∀ x₁ ∈ ball (0 : V (2 * (d - 1))) δ_ch, ∀ x₂ ∈ ball (0 : V (2 * (d - 1))) δ_ch,
    (1 / 2) * ‖x₁ - x₂‖ ≤ dist (Ψ x₁) (Ψ x₂)
  surj : ∀ w : V d × V d, w.1 ∈ frontier Ω → ‖w.2‖ = 1 → dist w p₀ < δ_ch / 4 →
    ∃ x ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 2), Ψ x = w
  lift : ∀ (x₀ e : V (2 * (d - 1))), x₀ ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 2) → ‖e‖ = 1 →
    ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ δ_ch / 16 →
      ∃ y_hol u_hol : ℂ → CV d,
        DifferentiableOn ℂ y_hol (ball (0 : ℂ) 6) ∧
        DifferentiableOn ℂ u_hol (ball (0 : ℂ) 6) ∧
        (∀ z ∈ ball (0 : ℂ) 6, cd.rC (y_hol z) = 0) ∧
        (∀ z ∈ ball (0 : ℂ) 6, ‖y_hol z - r2c (Ψ x₀).1‖ ≤ C_ch * ϱ ∧
          ‖u_hol z - r2c (Ψ x₀).2‖ ≤ C_ch * ϱ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          y_hol (t : ℂ) = r2c (Ψ (x₀ + (ϱ * t) • e)).1 ∧
          u_hol (t : ℂ) = r2c (Ψ (x₀ + (ϱ * t) • e)).2)

private structure HeightGraphData (d : ℕ) (Ω : Set (V d)) (cd : ComplexBoundaryData d Ω)
    (y₀ : V d) (ρ_h δ_ch : ℝ) where
  hd : 2 ≤ d
  Qy : V d ≃ₗᵢ[ℝ] V d
  hQy_last : Qy (axis ⟨d - 1,by omega⟩) = normal Ω y₀
  hR : V (d - 1) → ℝ
  pt_in : ∀ w_ξ : CV (d - 1), ‖w_ξ‖ < 2 * δ_ch → ∀ t ∈ closedBall (0 : ℂ) ρ_h,
    ‖embedTangC hd Qy w_ξ + t • r2c (normal Ω y₀)‖ < cd.δ_c / (2 * Real.sqrt d) ∧
    r2c y₀ + embedTangC hd Qy w_ξ + t • r2c (normal Ω y₀) ∈ ball (r2c y₀) cd.δ_c
  GC_lip : ∀ w_ξ : CV (d - 1), ‖w_ξ‖ < 2 * δ_ch →
    ∀ t₁ ∈ closedBall (0 : ℂ) ρ_h, ∀ t₂ ∈ closedBall (0 : ℂ) ρ_h,
      ‖(t₁ + cd.rC (r2c y₀ + embedTangC hd Qy w_ξ + t₁ • r2c (normal Ω y₀))) -
        (t₂ + cd.rC (r2c y₀ + embedTangC hd Qy w_ξ + t₂ • r2c (normal Ω y₀)))‖ ≤ (1 / 2) * ‖t₁ - t₂‖
  GC_0 : ∀ w_ξ : CV (d - 1), ‖w_ξ‖ < 2 * δ_ch →
    ‖(0 + cd.rC (r2c y₀ + embedTangC hd Qy w_ξ + (0 : ℂ) • r2c (normal Ω y₀))) - 0‖ ≤ (d : ℝ) * cd.M_c * ‖w_ξ‖ ∧
    ‖(0 + cd.rC (r2c y₀ + embedTangC hd Qy w_ξ + (0 : ℂ) • r2c (normal Ω y₀))) - 0‖ ≤ ρ_h / 2
  hR_spec : ∀ ξ : V (d - 1), ‖ξ‖ < 2 * δ_ch →
    hR ξ ∈ Icc (-ρ_h) ρ_h ∧ sd Ω (y₀ + embedTang hd Qy ξ + hR ξ • normal Ω y₀) = 0
  hR_uniq : ∀ ξ : V (d - 1), ‖ξ‖ < 2 * δ_ch → ∀ h : ℝ, h ∈ Icc (-ρ_h) ρ_h →
    sd Ω (y₀ + embedTang hd Qy ξ + h • normal Ω y₀) = 0 → h = hR ξ
  hR_zero : hR 0 = 0
  hR_lip : ∀ ξ₁ ξ₂ : V (d - 1), ‖ξ₁‖ < δ_ch → ‖ξ₂‖ < δ_ch → |hR ξ₁ - hR ξ₂| ≤ (1 / 4) * ‖ξ₁ - ξ₂‖

private lemma build_height_graph_data {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (cd : ComplexBoundaryData d Ω) {y₀ : V d} (hy₀ : y₀ ∈ frontier Ω) :
    let M := cd.M_c
    let δ := cd.δ_c
    let ρ_h : ℝ := min (δ / (8 * Real.sqrt d)) (1 / (32 * (d : ℝ) * M))
    let δ_ch : ℝ := min (1 / 8) (min (1 / (4 * Real.sqrt d))
      (min (ρ_h / (8 * (d : ℝ) * M)) (min (δ / (32 * (d : ℝ) * Real.sqrt d))
        (1 / (64 * (d : ℝ) ^ 2 * M)))))
    Nonempty (HeightGraphData d Ω cd y₀ ρ_h δ_ch) := by
  dsimp only
  have hd : 2 ≤ d := hΩ.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  let M := cd.M_c
  let δ := cd.δ_c
  have hM : 1 ≤ M := cd.hM_c
  have hδ : 0 < δ := cd.hδ_c
  let ρ_h : ℝ := min (δ / (8 * Real.sqrt d)) (1 / (32 * (d : ℝ) * M))
  have hρ_h : 0 < ρ_h := lt_min (by positivity) (by positivity)
  let δ_ch : ℝ := min (1 / 8) (min (1 / (4 * Real.sqrt d))
    (min (ρ_h / (8 * (d : ℝ) * M)) (min (δ / (32 * (d : ℝ) * Real.sqrt d))
      (1 / (64 * (d : ℝ) ^ 2 * M)))))
  have hδ_ch : 0 < δ_ch := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  let N₀ : V d := normal Ω y₀
  have hN₀ : ‖N₀‖ = 1 := normal_norm hΩ hy₀
  let Qy : V d ≃ₗᵢ[ℝ] V d := householderIso hd N₀ hN₀
  have hQy_last : Qy (axis ⟨d - 1,by omega⟩) = N₀ := householderIso_last hd N₀ hN₀
  -- Contraction estimates for `G(w_ξ, t) := t + cd.rC (r2c y₀ + embedTangC Qy w_ξ + t • r2c N₀)`
  have hρh_δ : ρ_h ≤ δ / (8 * Real.sqrt d) := min_le_left _ _
  have hρh_dM : 32 * (d : ℝ) * M * ρ_h ≤ 1 := by
    have h1 : ρ_h ≤ 1 / (32 * (d : ℝ) * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * (d : ℝ) * M)
    have hrhs : 32 * (d : ℝ) * M * (1 / (32 * (d : ℝ) * M)) = 1 := by
      field_simp [hd_pos.ne',show M ≠ 0 by linarith]
    linarith only [h2,hrhs]
  have hδch_ρh : 8 * (d : ℝ) * M * δ_ch ≤ ρ_h := by
    have h1 : δ_ch ≤ ρ_h / (8 * (d : ℝ) * M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * (d : ℝ) * M)
    have hrhs : 8 * (d : ℝ) * M * (ρ_h / (8 * (d : ℝ) * M)) = ρ_h := by
      field_simp [hd_pos.ne',show M ≠ 0 by linarith]
    linarith only [h2,hrhs]
  have hδch_δ : (d : ℝ) * δ_ch ≤ δ / (32 * Real.sqrt d) := by
    have h1 : δ_ch ≤ δ / (32 * (d : ℝ) * Real.sqrt d) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
    have hrhs : (d : ℝ) * (δ / (32 * (d : ℝ) * Real.sqrt d)) = δ / (32 * Real.sqrt d) := by
      field_simp [hd_pos.ne',show Real.sqrt d ≠ 0 by positivity]
    linarith only [h2,hrhs]
  have hδch_d2M : 64 * (d : ℝ) ^ 2 * M * δ_ch ≤ 1 := by
    have h1 : δ_ch ≤ 1 / (64 * (d : ℝ) ^ 2 * M) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 64 * (d : ℝ) ^ 2 * M)
    have hrhs : 64 * (d : ℝ) ^ 2 * M * (1 / (64 * (d : ℝ) ^ 2 * M)) = 1 := by
      field_simp [hd_pos.ne',show M ≠ 0 by linarith]
    linarith only [h2,hrhs]
  -- Pointwise ball containment and contraction for `w_ξ ∈ ball 0 (2 * δ_ch)` and `t ∈ closedBall 0 ρ_h`
  have hpt_in : ∀ w_ξ : CV (d - 1), ‖w_ξ‖ < 2 * δ_ch → ∀ t ∈ closedBall (0 : ℂ) ρ_h,
      ‖embedTangC hd Qy w_ξ + t • r2c N₀‖ < δ / (2 * Real.sqrt d) ∧
      r2c y₀ + embedTangC hd Qy w_ξ + t • r2c N₀ ∈ ball (r2c y₀) δ := by
    intro w_ξ hwξ t ht
    have hdt : ‖t‖ ≤ ρ_h := by simpa [mem_closedBall,dist_eq_norm] using ht
    have hN1 : ‖r2c N₀‖ ≤ 1 := (norm_r2c_le N₀).trans hN₀.le
    have h1 : ‖embedTangC hd Qy w_ξ + t • r2c N₀‖ ≤ (d : ℝ) * ‖w_ξ‖ + ρ_h := by
      calc _ ≤ ‖embedTangC hd Qy w_ξ‖ + ‖t • r2c N₀‖ := norm_add_le _ _
        _ ≤ (d : ℝ) * ‖w_ξ‖ + ‖t‖ * 1 := by
            rw [norm_smul]; exact add_le_add (norm_embedTangC_le hd Qy w_ξ)
              (mul_le_mul_of_nonneg_left hN1 (norm_nonneg _))
        _ ≤ (d : ℝ) * ‖w_ξ‖ + ρ_h := by linarith only [hdt]
    have h2 : (d : ℝ) * ‖w_ξ‖ < 2 * (δ / (32 * Real.sqrt d)) := by
      have ha : (d : ℝ) * ‖w_ξ‖ < (d : ℝ) * (2 * δ_ch) := mul_lt_mul_of_pos_left hwξ hd_pos
      linarith only [ha,hδch_δ]
    have hlt : ‖embedTangC hd Qy w_ξ + t • r2c N₀‖ < δ / (2 * Real.sqrt d) := by
      have hpos : 0 < δ / (32 * Real.sqrt d) := by positivity
      have h8a : δ / (2 * Real.sqrt d) = 16 * (δ / (32 * Real.sqrt d)) := by ring
      have h8b : δ / (8 * Real.sqrt d) = 4 * (δ / (32 * Real.sqrt d)) := by ring
      linarith only [h1,h2,hρh_δ,hpos,h8a,h8b]
    refine ⟨hlt,?_⟩
    rw [mem_ball,dist_eq_norm,show r2c y₀ + embedTangC hd Qy w_ξ + t • r2c N₀ - r2c y₀ =
      embedTangC hd Qy w_ξ + t • r2c N₀ by abel]
    exact hlt.trans_le (div_le_self hδ.le (by linarith only [hsqd]))
  let GC : CV (d - 1) → ℂ → ℂ := fun w_ξ t => t + cd.rC (r2c y₀ + embedTangC hd Qy w_ξ + t • r2c N₀)
  have hGC_lip : ∀ w_ξ : CV (d - 1), ‖w_ξ‖ < 2 * δ_ch →
      ∀ t₁ ∈ closedBall (0 : ℂ) ρ_h, ∀ t₂ ∈ closedBall (0 : ℂ) ρ_h,
        ‖GC w_ξ t₁ - GC w_ξ t₂‖ ≤ (1 / 2) * ‖t₁ - t₂‖ := by
    intro w_ξ hwξ t₁ ht₁ t₂ ht₂
    set p₁ := r2c y₀ + embedTangC hd Qy w_ξ + t₁ • r2c N₀
    set p₂ := r2c y₀ + embedTangC hd Qy w_ξ + t₂ • r2c N₀
    have hp1 := (hpt_in w_ξ hwξ t₁ ht₁).2
    have hp2 := (hpt_in w_ξ hwξ t₂ ht₂).2
    have hdiff_p : p₁ - p₂ = (t₁ - t₂) • r2c N₀ := by
      dsimp only [p₁,p₂]; funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    have hdot0 : cdot (cd.gC (r2c y₀)) (r2c N₀) = -1 := by
      rw [cd.real_gC y₀ ⟨y₀,hy₀,by simpa using hδ⟩,cdot_r2c]
      have : ⟪gradient (sd Ω) y₀, N₀⟫ = -1 := by
        dsimp only [N₀]; rw [normal,inner_neg_right,real_inner_self_eq_norm_sq,
          show ‖gradient (sd Ω) y₀‖ = 1 by have := normal_norm hΩ hy₀; rwa [normal,norm_neg] at this,one_pow]
      rw [this,Complex.ofReal_neg,Complex.ofReal_one]
    have hsplit : GC w_ξ t₁ - GC w_ξ t₂ =
        (cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)) +
          (t₁ - t₂) * (cdot (cd.gC p₂ - cd.gC (r2c y₀)) (r2c N₀)) := by
      dsimp only [GC,p₁,p₂]
      rw [hdiff_p,cdot_smul_right,cdot_sub_left,hdot0]; ring
    rw [hsplit]
    have hN1 : ‖r2c N₀‖ ≤ 1 := (norm_r2c_le N₀).trans hN₀.le
    have hdt12 : ‖t₁ - t₂‖ ≤ 2 * ρ_h := by
      have h1 : ‖t₁‖ ≤ ρ_h := by simpa [mem_closedBall,dist_eq_norm] using ht₁
      have h2 : ‖t₂‖ ≤ ρ_h := by simpa [mem_closedBall,dist_eq_norm] using ht₂
      exact (norm_sub_le _ _).trans (by linarith only [h1,h2])
    have ht1 : ‖cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)‖ ≤ (1 / 4) * ‖t₁ - t₂‖ := by
      have htay := rC_taylor_err cd hy₀ hp2 hp1
      have hnp : ‖p₁ - p₂‖ ^ 2 ≤ (2 * ρ_h) * ‖t₁ - t₂‖ := by
        rw [hdiff_p,norm_smul,mul_pow]
        have hN2 : ‖r2c N₀‖ ^ 2 ≤ 1 := by nlinarith only [hN1,norm_nonneg (r2c N₀)]
        have ht2 : ‖t₁ - t₂‖ ^ 2 ≤ (2 * ρ_h) * ‖t₁ - t₂‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hdt12 (norm_nonneg _)
        calc ‖t₁ - t₂‖ ^ 2 * ‖r2c N₀‖ ^ 2 ≤ ((2 * ρ_h) * ‖t₁ - t₂‖) * 1 :=
              mul_le_mul ht2 hN2 (sq_nonneg _) (by positivity)
          _ = (2 * ρ_h) * ‖t₁ - t₂‖ := mul_one _
      have hpos : 0 ≤ (d : ℝ) * M * ρ_h := by positivity
      calc _ ≤ (d : ℝ) * M * ((2 * ρ_h) * ‖t₁ - t₂‖) :=
            htay.trans (mul_le_mul_of_nonneg_left hnp (by positivity))
        _ = (2 * (d : ℝ) * M * ρ_h) * ‖t₁ - t₂‖ := by ring
        _ ≤ (1 / 4) * ‖t₁ - t₂‖ := mul_le_mul_of_nonneg_right (by linarith only [hρh_dM,hpos]) (norm_nonneg _)
    have ht2 : ‖cdot (cd.gC p₂ - cd.gC (r2c y₀)) (r2c N₀)‖ ≤ 1 / 4 := by
      have hglip := cd.gC_lip y₀ hy₀ p₂ hp2 (r2c y₀) (mem_ball_self hδ)
      have hp2_d : ‖p₂ - r2c y₀‖ ≤ 2 * (d : ℝ) * δ_ch + ρ_h := by
        have heq : p₂ - r2c y₀ = embedTangC hd Qy w_ξ + t₂ • r2c N₀ := by dsimp only [p₂]; abel
        rw [heq]
        have hdt2 : ‖t₂‖ ≤ ρ_h := by simpa [mem_closedBall,dist_eq_norm] using ht₂
        have h1 : ‖embedTangC hd Qy w_ξ‖ ≤ 2 * (d : ℝ) * δ_ch :=
          (norm_embedTangC_le hd Qy w_ξ).trans (by nlinarith only [hwξ,hd_pos])
        have h2 : ‖t₂ • r2c N₀‖ ≤ ρ_h := by
          rw [norm_smul]; exact (mul_le_mul hdt2 hN1 (norm_nonneg _) hρ_h.le).trans_eq (mul_one _)
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      have hpos1 : 0 ≤ (d : ℝ) ^ 2 * M * δ_ch := by positivity
      have hpos2 : 0 ≤ (d : ℝ) * M * ρ_h := by positivity
      calc _ ≤ (d : ℝ) * ‖cd.gC p₂ - cd.gC (r2c y₀)‖ * ‖r2c N₀‖ := norm_cdot_le _ _
        _ ≤ (d : ℝ) * (M * (2 * (d : ℝ) * δ_ch + ρ_h)) * 1 := by
            have h1 := hglip.trans (mul_le_mul_of_nonneg_left hp2_d (by linarith only [hM]))
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hd_pos.le) hN1 (norm_nonneg _) (by positivity)
        _ = 2 * (d : ℝ) ^ 2 * M * δ_ch + (d : ℝ) * M * ρ_h := by ring
        _ ≤ 1 / 4 := by linarith only [hδch_d2M,hρh_dM,hpos1,hpos2]
    calc _ ≤ ‖cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)‖ +
              ‖t₁ - t₂‖ * ‖cdot (cd.gC p₂ - cd.gC (r2c y₀)) (r2c N₀)‖ := by
            simpa [norm_mul] using norm_add_le (cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂))
              ((t₁ - t₂) * cdot (cd.gC p₂ - cd.gC (r2c y₀)) (r2c N₀))
      _ ≤ (1 / 4) * ‖t₁ - t₂‖ + ‖t₁ - t₂‖ * (1 / 4) := by gcongr
      _ = (1 / 2) * ‖t₁ - t₂‖ := by ring
  have hGC_0 : ∀ w_ξ : CV (d - 1), ‖w_ξ‖ < 2 * δ_ch →
      ‖GC w_ξ 0 - 0‖ ≤ (d : ℝ) * M * ‖w_ξ‖ ∧ ‖GC w_ξ 0 - 0‖ ≤ ρ_h / 2 := by
    intro w_ξ hwξ
    have hp0 := (hpt_in w_ξ hwξ 0 (mem_closedBall_self hρ_h.le)).2
    have hr0 : cd.rC (r2c y₀) = 0 := by
      rw [cd.real_rC y₀ ⟨y₀,hy₀,by simpa using hδ⟩,sd_boundary hy₀,Complex.ofReal_zero]
    have hdiff : GC w_ξ 0 - 0 = cd.rC (r2c y₀ + embedTangC hd Qy w_ξ + (0 : ℂ) • r2c N₀) - cd.rC (r2c y₀) := by
      dsimp only [GC]; rw [hr0]; ring
    rw [hdiff]
    have hlip := cd.rC_lip y₀ hy₀ _ hp0 (r2c y₀) (mem_ball_self hδ)
    have heq : (r2c y₀ + embedTangC hd Qy w_ξ + (0 : ℂ) • r2c N₀) - r2c y₀ = embedTangC hd Qy w_ξ := by
      rw [zero_smul,add_zero,add_sub_cancel_left]
    rw [heq] at hlip
    have h1 : ‖cd.rC (r2c y₀ + embedTangC hd Qy w_ξ + (0 : ℂ) • r2c N₀) - cd.rC (r2c y₀)‖ ≤
        (d : ℝ) * M * ‖w_ξ‖ := by
      calc _ ≤ M * ‖embedTangC hd Qy w_ξ‖ := hlip
        _ ≤ M * ((d : ℝ) * ‖w_ξ‖) := mul_le_mul_of_nonneg_left (norm_embedTangC_le hd Qy w_ξ) (by linarith only [hM])
        _ = (d : ℝ) * M * ‖w_ξ‖ := by ring
    refine ⟨h1,h1.trans ?_⟩
    have h2 : (d : ℝ) * M * ‖w_ξ‖ ≤ 2 * (d : ℝ) * M * δ_ch := by
      have hpos : 0 ≤ (d : ℝ) * M := by positivity
      nlinarith only [hwξ,hpos]
    have hpos2 : 0 ≤ (d : ℝ) * M * δ_ch := by positivity
    linarith only [h2,hδch_ρh,hpos2]
  -- Real height function `hR : V (d - 1) → ℝ` on `ball 0 (2 * δ_ch)` via 1D IVT + uniqueness
  have hhR_ex : ∀ ξ : V (d - 1), ‖ξ‖ < 2 * δ_ch →
      ∃! h : ℝ, h ∈ Icc (-ρ_h) ρ_h ∧ sd Ω (y₀ + embedTang hd Qy ξ + h • N₀) = 0 := by
    intro ξ hξ
    have hwξ : ‖r2c ξ‖ < 2 * δ_ch := (norm_r2c_le ξ).trans_lt hξ
    let gR : ℝ → ℝ := fun t => t + sd Ω (y₀ + embedTang hd Qy ξ + t • N₀)
    have hgR_eq : ∀ t ∈ Icc (-ρ_h) ρ_h, (gR t : ℂ) = GC (r2c ξ) (t : ℂ) := fun t ht => by
      have htC : (t : ℂ) ∈ closedBall (0 : ℂ) ρ_h := by
        rw [mem_closedBall,dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_le]; exact ht
      have hdistC := (hpt_in (r2c ξ) hwξ (t : ℂ) htC).1
      rw [embedTangC_r2c,← r2c_smul,← r2c_add] at hdistC
      have hdistR : ‖(y₀ + embedTang hd Qy ξ + t • N₀) - y₀‖ < δ := by
        rw [show (y₀ + embedTang hd Qy ξ + t • N₀) - y₀ = embedTang hd Qy ξ + t • N₀ by abel]
        calc _ ≤ Real.sqrt d * ‖r2c (embedTang hd Qy ξ + t • N₀)‖ := norm_le_sqrt_mul_norm_r2c _
          _ < Real.sqrt d * (δ / (2 * Real.sqrt d)) := mul_lt_mul_of_pos_left hdistC (by positivity)
          _ = δ / 2 := by field_simp [show Real.sqrt d ≠ 0 by positivity]
          _ < δ := by linarith only [hδ]
      have hrc := cd.real_rC (y₀ + embedTang hd Qy ξ + t • N₀) ⟨y₀,hy₀,hdistR⟩
      dsimp only [gR,GC]
      rw [embedTangC_r2c,← r2c_smul,← r2c_add,← r2c_add,hrc]; push_cast; rfl
    have hgR_lip : ∀ t₁ ∈ Icc (-ρ_h) ρ_h, ∀ t₂ ∈ Icc (-ρ_h) ρ_h, |gR t₁ - gR t₂| ≤ (1 / 2) * |t₁ - t₂| := by
      intro t₁ ht₁ t₂ ht₂
      have ht1C : (t₁ : ℂ) ∈ closedBall (0 : ℂ) ρ_h := by
        rw [mem_closedBall,dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_le]; exact ht₁
      have ht2C : (t₂ : ℂ) ∈ closedBall (0 : ℂ) ρ_h := by
        rw [mem_closedBall,dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_le]; exact ht₂
      have h := hGC_lip (r2c ξ) hwξ (t₁ : ℂ) ht1C (t₂ : ℂ) ht2C
      rw [← hgR_eq t₁ ht₁,← hgR_eq t₂ ht₂,← Complex.ofReal_sub,← Complex.ofReal_sub,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
      exact h
    have hgR_maps : ∀ t ∈ Icc (-ρ_h) ρ_h, |gR t| ≤ ρ_h := fun t ht => by
      have h0 : |gR 0| ≤ ρ_h / 2 := by
        have h := (hGC_0 (r2c ξ) hwξ).2
        rw [sub_zero,← Complex.ofReal_zero,← hgR_eq 0 ⟨by linarith,by linarith⟩,
          Complex.norm_real,Real.norm_eq_abs] at h
        exact h
      have h1 := hgR_lip t ht 0 ⟨by linarith,by linarith⟩
      rw [sub_zero] at h1
      have h2 : |gR t| ≤ |gR t - gR 0| + |gR 0| := by simpa using abs_add_le (gR t - gR 0) (gR 0)
      have ht_abs : |t| ≤ ρ_h := abs_le.mpr ht
      linarith only [h0,h1,h2,ht_abs]
    have hsd_cont : Continuous (sd Ω) := (Metric.continuous_infDist_pt Ωᶜ).sub (Metric.continuous_infDist_pt Ω)
    have hcont : ContinuousOn (fun t : ℝ => gR t - t) (Icc (-ρ_h) ρ_h) := by
      have hc : Continuous (fun t : ℝ => sd Ω (y₀ + embedTang hd Qy ξ + t • N₀)) :=
        hsd_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact (hc.congr fun t => by dsimp only [gR]; ring).continuousOn
    have hleft : (0 : ℝ) ≤ gR (-ρ_h) - (-ρ_h) := by
      linarith only [(abs_le.mp (hgR_maps (-ρ_h) ⟨le_rfl,by linarith⟩)).1]
    have hright : gR ρ_h - ρ_h ≤ 0 := by
      linarith only [(abs_le.mp (hgR_maps ρ_h ⟨by linarith,le_rfl⟩)).2]
    obtain ⟨h,hh_mem,hh_zero⟩ := intermediate_value_Icc' (by linarith : -ρ_h ≤ ρ_h) hcont ⟨hright,hleft⟩
    refine ⟨h,⟨hh_mem,by dsimp only [gR] at hh_zero; linarith only [hh_zero]⟩,fun h' ⟨hh'_mem,hh'_sd⟩ => ?_⟩
    have hfix1 : gR h = h := by dsimp only [gR] at hh_zero ⊢; linarith only [hh_zero]
    have hfix2 : gR h' = h' := by dsimp only [gR]; linarith only [hh'_sd]
    have hlip := hgR_lip h' hh'_mem h hh_mem
    rw [hfix1,hfix2] at hlip
    have h0 : |h' - h| = 0 := by linarith only [hlip,abs_nonneg (h' - h)]
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  let hR : V (d - 1) → ℝ := fun ξ =>
    if h : ‖ξ‖ < 2 * δ_ch then (hhR_ex ξ h).choose else 0
  have hhR_spec : ∀ ξ : V (d - 1), ‖ξ‖ < 2 * δ_ch →
      hR ξ ∈ Icc (-ρ_h) ρ_h ∧ sd Ω (y₀ + embedTang hd Qy ξ + hR ξ • N₀) = 0 := fun ξ hξ => by
    simp only [hR,hξ,↓reduceDIte]
    exact (hhR_ex ξ hξ).choose_spec.1
  have hhR_uniq : ∀ ξ : V (d - 1), ‖ξ‖ < 2 * δ_ch → ∀ h : ℝ, h ∈ Icc (-ρ_h) ρ_h →
      sd Ω (y₀ + embedTang hd Qy ξ + h • N₀) = 0 → h = hR ξ := fun ξ hξ h hm hs => by
    simp only [hR,hξ,↓reduceDIte]
    exact (hhR_ex ξ hξ).choose_spec.2 h ⟨hm,hs⟩
  have hhR_zero : hR 0 = 0 := by
    symm; refine hhR_uniq 0 (by simp [hδ_ch]) 0 ⟨by linarith,by linarith⟩ ?_
    rw [embedTang_zero,add_zero,zero_smul,add_zero,sd_boundary hy₀]
  -- Lipschitz bound on `hR`: `|hR ξ₁ - hR ξ₂| ≤ (1 / 4) * ‖ξ₁ - ξ₂‖` for `‖ξ₁‖, ‖ξ₂‖ < δ_ch`
  have hhR_lip : ∀ ξ₁ ξ₂ : V (d - 1), ‖ξ₁‖ < δ_ch → ‖ξ₂‖ < δ_ch →
      |hR ξ₁ - hR ξ₂| ≤ (1 / 4) * ‖ξ₁ - ξ₂‖ := by
    intro ξ₁ ξ₂ hξ1 hξ2
    have hξ1' : ‖ξ₁‖ < 2 * δ_ch := by linarith
    have hξ2' : ‖ξ₂‖ < 2 * δ_ch := by linarith
    have hs1 := hhR_spec ξ₁ hξ1'
    have hs2 := hhR_spec ξ₂ hξ2'
    set p₁ := y₀ + embedTang hd Qy ξ₁ + hR ξ₁ • N₀
    set p₂ := y₀ + embedTang hd Qy ξ₂ + hR ξ₂ • N₀
    set q := y₀ + embedTang hd Qy ξ₁ + hR ξ₂ • N₀
    have hmem_ball : ∀ ξ : V (d - 1), ‖ξ‖ < 2 * δ_ch → ∀ h ∈ Icc (-ρ_h) ρ_h,
        r2c (y₀ + embedTang hd Qy ξ + h • N₀) ∈ ball (r2c y₀) δ ∧
        ‖(y₀ + embedTang hd Qy ξ + h • N₀) - y₀‖ < δ := fun ξ hξ h hm => by
      have htC : (h : ℂ) ∈ closedBall (0 : ℂ) ρ_h := by
        rw [mem_closedBall,dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_le]; exact hm
      have h1 := hpt_in (r2c ξ) ((norm_r2c_le ξ).trans_lt hξ) (h : ℂ) htC
      rw [embedTangC_r2c,← r2c_smul,← r2c_add] at h1
      refine ⟨by simpa [r2c_add] using h1.2,?_⟩
      rw [show (y₀ + embedTang hd Qy ξ + h • N₀) - y₀ = embedTang hd Qy ξ + h • N₀ by abel]
      calc _ ≤ Real.sqrt d * ‖r2c (embedTang hd Qy ξ + h • N₀)‖ := norm_le_sqrt_mul_norm_r2c _
        _ < Real.sqrt d * (δ / (2 * Real.sqrt d)) := mul_lt_mul_of_pos_left h1.1 (by positivity)
        _ = δ / 2 := by field_simp [show Real.sqrt d ≠ 0 by positivity]
        _ < δ := by linarith only [hδ]
    have h1 := hmem_ball ξ₁ hξ1' (hR ξ₁) hs1.1
    have h2 := hmem_ball ξ₂ hξ2' (hR ξ₂) hs2.1
    have hq := hmem_ball ξ₁ hξ1' (hR ξ₂) hs2.1
    have hsd_q : (sd Ω q : ℂ) = cd.rC (r2c q) := (cd.real_rC q ⟨y₀,hy₀,hq.2⟩).symm
    have hsd_p2 : cd.rC (r2c p₂) = 0 := by rw [cd.real_rC p₂ ⟨y₀,hy₀,h2.2⟩,hs2.2,Complex.ofReal_zero]
    -- Step A: `|hR ξ₁ - hR ξ₂| ≤ 2 * |sd Ω q|` from `hGC_lip`
    have hA : |hR ξ₁ - hR ξ₂| ≤ 2 * |sd Ω q| := by
      have ht1C : (hR ξ₁ : ℂ) ∈ closedBall (0 : ℂ) ρ_h := by
        rw [mem_closedBall,dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_le]; exact hs1.1
      have ht2C : (hR ξ₂ : ℂ) ∈ closedBall (0 : ℂ) ρ_h := by
        rw [mem_closedBall,dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_le]; exact hs2.1
      have hlip := hGC_lip (r2c ξ₁) ((norm_r2c_le ξ₁).trans_lt hξ1') (hR ξ₁ : ℂ) ht1C (hR ξ₂ : ℂ) ht2C
      have hG1 : GC (r2c ξ₁) (hR ξ₁ : ℂ) = (hR ξ₁ : ℂ) := by
        dsimp only [GC]
        rw [embedTangC_r2c,← r2c_smul,← r2c_add,← r2c_add,cd.real_rC p₁ ⟨y₀,hy₀,h1.2⟩,hs1.2,
          Complex.ofReal_zero,add_zero]
      have hG2 : GC (r2c ξ₁) (hR ξ₂ : ℂ) = (hR ξ₂ : ℂ) + (sd Ω q : ℂ) := by
        dsimp only [GC]
        rw [embedTangC_r2c,← r2c_smul,← r2c_add,← r2c_add,cd.real_rC q ⟨y₀,hy₀,hq.2⟩]
      rw [hG1,hG2] at hlip
      have hsub : (hR ξ₁ : ℂ) - ((hR ξ₂ : ℂ) + (sd Ω q : ℂ)) = ((hR ξ₁ - hR ξ₂ - sd Ω q : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hlip
      have hrev : |hR ξ₁ - hR ξ₂| - |sd Ω q| ≤ |hR ξ₁ - hR ξ₂ - sd Ω q| := abs_sub_abs_le_abs_sub _ _
      linarith only [hlip,hrev]
    -- Step B: `|sd Ω q| = |cd.rC (r2c q) - cd.rC (r2c p₂)| ≤ (1 / 8) * ‖ξ₁ - ξ₂‖` since `q - p₂ ⊥ N₀`!
    have hB : |sd Ω q| ≤ (1 / 8) * ‖ξ₁ - ξ₂‖ := by
      have hdiff_qp2 : q - p₂ = embedTang hd Qy (ξ₁ - ξ₂) := by
        dsimp only [q,p₂]; rw [embedTang_sub]; abel
      have hnorm_qp2 : ‖q - p₂‖ = ‖ξ₁ - ξ₂‖ := by rw [hdiff_qp2,embedTang_norm]
      have hdot0 : cdot (cd.gC (r2c y₀)) (r2c (q - p₂)) = 0 := by
        rw [cd.real_gC y₀ ⟨y₀,hy₀,by simpa using hδ⟩,cdot_r2c,hdiff_qp2]
        have : ⟪gradient (sd Ω) y₀, embedTang hd Qy (ξ₁ - ξ₂)⟫ = 0 := by
          rw [show gradient (sd Ω) y₀ = -N₀ by dsimp only [N₀,normal]; abel,inner_neg_left,
            real_inner_comm,← hQy_last,embedTang_orth,neg_zero]
        rw [this,Complex.ofReal_zero]
      have hsplit : cd.rC (r2c q) - cd.rC (r2c p₂) =
          (cd.rC (r2c q) - cd.rC (r2c p₂) - cdot (cd.gC (r2c p₂)) (r2c q - r2c p₂)) +
            cdot (cd.gC (r2c p₂) - cd.gC (r2c y₀)) (r2c (q - p₂)) := by
        rw [← r2c_sub,cdot_sub_left,hdot0]; ring
      have hnorm_sd : |sd Ω q| = ‖cd.rC (r2c q) - cd.rC (r2c p₂)‖ := by
        rw [hsd_p2,sub_zero,← hsd_q,Complex.norm_real,Real.norm_eq_abs]
      rw [hnorm_sd,hsplit]
      have htay := rC_taylor_err cd hy₀ h2.1 hq.1
      rw [← r2c_sub] at htay
      have hξ12_le : ‖ξ₁ - ξ₂‖ ≤ 2 * δ_ch := (norm_sub_le _ _).trans (by linarith only [hξ1,hξ2])
      have hterm1 : ‖cd.rC (r2c q) - cd.rC (r2c p₂) - cdot (cd.gC (r2c p₂)) (r2c q - r2c p₂)‖ ≤
          (1 / 16) * ‖ξ₁ - ξ₂‖ := by
        have h1 : ‖r2c (q - p₂)‖ ^ 2 ≤ (2 * δ_ch) * ‖ξ₁ - ξ₂‖ := by
          have ha : ‖r2c (q - p₂)‖ ≤ ‖ξ₁ - ξ₂‖ := (norm_r2c_le _).trans_eq hnorm_qp2
          calc ‖r2c (q - p₂)‖ ^ 2 ≤ ‖ξ₁ - ξ₂‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (r2c (q - p₂)),norm_nonneg (ξ₁ - ξ₂)]) ha
            _ = ‖ξ₁ - ξ₂‖ * ‖ξ₁ - ξ₂‖ := sq _
            _ ≤ (2 * δ_ch) * ‖ξ₁ - ξ₂‖ := mul_le_mul_of_nonneg_right hξ12_le (norm_nonneg _)
        have hpos : 0 ≤ (d : ℝ) * M * δ_ch := by positivity
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have hdM : 2 * (d : ℝ) * M * δ_ch ≤ 2 * (d : ℝ) ^ 2 * M * δ_ch := by
          have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd1]
          have h1 : 2 * (d : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by linarith only [hdd]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith only [hM])) hδ_ch.le
        have htay' : ‖cd.rC (r2c q) - cd.rC (r2c p₂) - cdot (cd.gC (r2c p₂)) (r2c q - r2c p₂)‖ ≤
            (d : ℝ) * M * ‖r2c (q - p₂)‖ ^ 2 := by rw [← r2c_sub]; exact htay
        calc _ ≤ (d : ℝ) * M * ((2 * δ_ch) * ‖ξ₁ - ξ₂‖) :=
              htay'.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          _ = (2 * (d : ℝ) * M * δ_ch) * ‖ξ₁ - ξ₂‖ := by ring
          _ ≤ (1 / 16) * ‖ξ₁ - ξ₂‖ := mul_le_mul_of_nonneg_right (by linarith only [hdM,hδch_d2M,hpos]) (norm_nonneg _)
      have hterm2 : ‖cdot (cd.gC (r2c p₂) - cd.gC (r2c y₀)) (r2c (q - p₂))‖ ≤ (1 / 16) * ‖ξ₁ - ξ₂‖ := by
        have hglip := cd.gC_lip y₀ hy₀ (r2c p₂) h2.1 (r2c y₀) (mem_ball_self hδ)
        have hp2_d : ‖r2c p₂ - r2c y₀‖ ≤ δ_ch + ρ_h := by
          rw [← r2c_sub,show p₂ - y₀ = embedTang hd Qy ξ₂ + hR ξ₂ • N₀ by dsimp only [p₂]; abel]
          have h1 : ‖embedTang hd Qy ξ₂ + hR ξ₂ • N₀‖ ≤ δ_ch + ρ_h := by
            calc _ ≤ ‖embedTang hd Qy ξ₂‖ + ‖hR ξ₂ • N₀‖ := norm_add_le _ _
              _ = ‖ξ₂‖ + |hR ξ₂| := by rw [embedTang_norm,norm_smul,Real.norm_eq_abs,hN₀,mul_one]
              _ ≤ δ_ch + ρ_h := add_le_add hξ2.le (abs_le.mpr hs2.1)
          exact (norm_r2c_le _).trans h1
        have hpos1 : 0 ≤ (d : ℝ) * M * δ_ch := by positivity
        have hpos2 : 0 ≤ (d : ℝ) * M * ρ_h := by positivity
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have hdM : (d : ℝ) * M * δ_ch ≤ (d : ℝ) ^ 2 * M * δ_ch := by
          have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdd (by linarith only [hM])) hδ_ch.le
        calc _ ≤ (d : ℝ) * ‖cd.gC (r2c p₂) - cd.gC (r2c y₀)‖ * ‖r2c (q - p₂)‖ := norm_cdot_le _ _
          _ ≤ (d : ℝ) * (M * (δ_ch + ρ_h)) * ‖ξ₁ - ξ₂‖ := by
              have h1 := hglip.trans (mul_le_mul_of_nonneg_left hp2_d (by linarith only [hM]))
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hd_pos.le) ((norm_r2c_le _).trans_eq hnorm_qp2)
                (norm_nonneg _) (by positivity)
          _ = ((d : ℝ) * M * δ_ch + (d : ℝ) * M * ρ_h) * ‖ξ₁ - ξ₂‖ := by ring
          _ ≤ (1 / 16) * ‖ξ₁ - ξ₂‖ :=
              mul_le_mul_of_nonneg_right (by linarith only [hdM,hδch_d2M,hρh_dM,hpos1,hpos2]) (norm_nonneg _)
      exact (norm_add_le _ _).trans (by linarith only [hterm1,hterm2])
    linarith only [hA,hB]
  exact ⟨⟨hd,Qy,hQy_last,hR,hpt_in,hGC_lip,hGC_0,hhR_spec,hhR_uniq,hhR_zero,hhR_lip⟩⟩

private lemma build_chart_lift {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (cd : ComplexBoundaryData d Ω) {p₀ : V d × V d} (hy₀ : p₀.1 ∈ frontier Ω) (hu₀ : ‖p₀.2‖ = 1)
    {ρ_h δ_ch C_ch : ℝ} (hρ_h : 0 < ρ_h) (hδ_ch : 0 < δ_ch) (hδ_ch_le : δ_ch ≤ 1 / 4)
    (hδ_ax : δ_ch ≤ 1 / (4 * Real.sqrt d))
    (hC_ch_def : C_ch = 24 * (d : ℝ) * (1 + 2 * (d : ℝ) * cd.M_c))
    (hg : HeightGraphData d Ω cd p₀.1 ρ_h δ_ch)
    (Qu : V d ≃ₗᵢ[ℝ] V d) :
    let yChart : V (d - 1) → V d := fun ξ => p₀.1 + embedTang hg.hd hg.Qy ξ + hg.hR ξ • normal Ω p₀.1
    let uChart : V (d - 1) → V d := fun η => Real.sqrt (1 - ‖η‖ ^ 2) • p₀.2 + embedTang hg.hd Qu η
    let Ψ : V (2 * (d - 1)) → V d × V d := fun x => (yChart (splitLeft x), uChart (splitRight x))
    ∀ (x₀ e : V (2 * (d - 1))), x₀ ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 2) → ‖e‖ = 1 →
      ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ δ_ch / 16 →
        ∃ y_hol u_hol : ℂ → CV d,
          DifferentiableOn ℂ y_hol (ball (0 : ℂ) 6) ∧
          DifferentiableOn ℂ u_hol (ball (0 : ℂ) 6) ∧
          (∀ z ∈ ball (0 : ℂ) 6, cd.rC (y_hol z) = 0) ∧
          (∀ z ∈ ball (0 : ℂ) 6, ‖y_hol z - r2c (Ψ x₀).1‖ ≤ C_ch * ϱ ∧
            ‖u_hol z - r2c (Ψ x₀).2‖ ≤ C_ch * ϱ) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            y_hol (t : ℂ) = r2c (Ψ (x₀ + (ϱ * t) • e)).1 ∧
            u_hol (t : ℂ) = r2c (Ψ (x₀ + (ϱ * t) • e)).2) := by
  dsimp only
  have hd : 2 ≤ d := hg.hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let M := cd.M_c
  let δ := cd.δ_c
  have hM : 1 ≤ M := cd.hM_c
  have hδ : 0 < δ := cd.hδ_c
  let y₀ : V d := p₀.1
  let u₀ : V d := p₀.2
  let N₀ : V d := normal Ω y₀
  have hN₀ : ‖N₀‖ = 1 := normal_norm hΩ hy₀
  let Qy := hg.Qy
  let hR := hg.hR
  let GC : CV (d - 1) → ℂ → ℂ := fun w_ξ t => t + cd.rC (r2c y₀ + embedTangC hd Qy w_ξ + t • r2c N₀)
  have hpt_in := hg.pt_in
  have hGC_lip := hg.GC_lip
  have hGC_0 := hg.GC_0
  have hhR_spec := hg.hR_spec
  let yChart : V (d - 1) → V d := fun ξ => y₀ + embedTang hd Qy ξ + hR ξ • N₀
  let uChart : V (d - 1) → V d := fun η => Real.sqrt (1 - ‖η‖ ^ 2) • u₀ + embedTang hd Qu η
  let Ψ : V (2 * (d - 1)) → V d × V d := fun x => (yChart (splitLeft x), uChart (splitRight x))
  change ∀ (x₀ e : V (2 * (d - 1))), x₀ ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 2) → ‖e‖ = 1 →
      ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ δ_ch / 16 →
        ∃ y_hol u_hol : ℂ → CV d,
          DifferentiableOn ℂ y_hol (ball (0 : ℂ) 6) ∧
          DifferentiableOn ℂ u_hol (ball (0 : ℂ) 6) ∧
          (∀ z ∈ ball (0 : ℂ) 6, cd.rC (y_hol z) = 0) ∧
          (∀ z ∈ ball (0 : ℂ) 6, ‖y_hol z - r2c (Ψ x₀).1‖ ≤ C_ch * ϱ ∧
            ‖u_hol z - r2c (Ψ x₀).2‖ ≤ C_ch * ϱ) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            y_hol (t : ℂ) = r2c (Ψ (x₀ + (ϱ * t) • e)).1 ∧
            u_hol (t : ℂ) = r2c (Ψ (x₀ + (ϱ * t) • e)).2)
  intro x₀ e hx₀ he ϱ hϱ hϱ_le
  have hx0n : ‖x₀‖ < δ_ch / 2 := by simpa [mem_ball,dist_eq_norm] using hx₀
  let ξC : ℂ → CV (d - 1) := fun z => r2c (splitLeft x₀) + ((ϱ : ℂ) * z) • r2c (splitLeft e)
  let ηC : ℂ → CV (d - 1) := fun z => r2c (splitRight x₀) + ((ϱ : ℂ) * z) • r2c (splitRight e)
  have hξC_hol : DifferentiableOn ℂ ξC (ball (0 : ℂ) 6) :=
    (differentiableOn_const _).add
      (differentiableOn_cv_smul ((differentiableOn_const _).mul differentiableOn_id) (differentiableOn_const _))
  have hηC_hol : DifferentiableOn ℂ ηC (ball (0 : ℂ) 6) :=
    (differentiableOn_const _).add
      (differentiableOn_cv_smul ((differentiableOn_const _).mul differentiableOn_id) (differentiableOn_const _))
  have hξC_bd : ∀ z ∈ ball (0 : ℂ) 6, ‖ξC z‖ < 2 * δ_ch ∧ ‖ξC z - r2c (splitLeft x₀)‖ ≤ 6 * ϱ := fun z hz => by
    have hzn : ‖z‖ < 6 := by simpa [mem_ball,dist_eq_norm] using hz
    have hdiff : ‖ξC z - r2c (splitLeft x₀)‖ ≤ 6 * ϱ := by
      dsimp only [ξC]; rw [add_sub_cancel_left,norm_smul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hϱ]
      have he1 : ‖r2c (splitLeft e)‖ ≤ 1 := (norm_r2c_le _).trans ((norm_splitLeft_le e).trans he.le)
      calc ϱ * ‖z‖ * ‖r2c (splitLeft e)‖ ≤ ϱ * 6 * 1 := by gcongr
        _ = 6 * ϱ := by ring
    have h0 : ‖r2c (splitLeft x₀)‖ < δ_ch / 2 := (norm_r2c_le _).trans_lt ((norm_splitLeft_le x₀).trans_lt hx0n)
    have hnorm : ‖ξC z‖ < 2 * δ_ch := by
      calc ‖ξC z‖ ≤ ‖r2c (splitLeft x₀)‖ + ‖ξC z - r2c (splitLeft x₀)‖ := by
            simpa [add_sub_cancel] using norm_add_le (r2c (splitLeft x₀)) (ξC z - r2c (splitLeft x₀))
        _ < δ_ch / 2 + 6 * (δ_ch / 16) := by linarith only [h0,hdiff,hϱ_le]
        _ < 2 * δ_ch := by linarith only [hδ_ch]
    exact ⟨hnorm,hdiff⟩
  have hηC_bd : ∀ z ∈ ball (0 : ℂ) 6, ‖ηC z‖ < δ_ch ∧ ‖ηC z - r2c (splitRight x₀)‖ ≤ 6 * ϱ := fun z hz => by
    have hzn : ‖z‖ < 6 := by simpa [mem_ball,dist_eq_norm] using hz
    have hdiff : ‖ηC z - r2c (splitRight x₀)‖ ≤ 6 * ϱ := by
      dsimp only [ηC]; rw [add_sub_cancel_left,norm_smul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hϱ]
      have he1 : ‖r2c (splitRight e)‖ ≤ 1 := (norm_r2c_le _).trans ((norm_splitRight_le e).trans he.le)
      calc ϱ * ‖z‖ * ‖r2c (splitRight e)‖ ≤ ϱ * 6 * 1 := by gcongr
        _ = 6 * ϱ := by ring
    have h0 : ‖r2c (splitRight x₀)‖ < δ_ch / 2 := (norm_r2c_le _).trans_lt ((norm_splitRight_le x₀).trans_lt hx0n)
    have hnorm : ‖ηC z‖ < δ_ch := by
      calc ‖ηC z‖ ≤ ‖r2c (splitRight x₀)‖ + ‖ηC z - r2c (splitRight x₀)‖ := by
            simpa [add_sub_cancel] using norm_add_le (r2c (splitRight x₀)) (ηC z - r2c (splitRight x₀))
        _ < δ_ch / 2 + 6 * (δ_ch / 16) := by linarith only [h0,hdiff,hϱ_le]
        _ < δ_ch := by linarith only [hδ_ch]
    exact ⟨hnorm,hdiff⟩
  let G_ray : ℂ → ℂ → ℂ := fun z t => GC (ξC z) t
  have hGray_hol : ∀ τ : ℂ → ℂ, DifferentiableOn ℂ τ (ball (0 : ℂ) 6) →
      (∀ z ∈ ball (0 : ℂ) 6, τ z ∈ closedBall (0 : ℂ) ρ_h) →
      DifferentiableOn ℂ (fun z => G_ray z (τ z)) (ball (0 : ℂ) 6) := by
    intro τ hτ_hol hτ_mem
    have hγ_hol : DifferentiableOn ℂ (fun z => r2c y₀ + embedTangC hd Qy (ξC z) + τ z • r2c N₀) (ball (0 : ℂ) 6) :=
      ((differentiableOn_const _).add (differentiableOn_embedTangC hd Qy hξC_hol)).add
        (differentiableOn_cv_smul hτ_hol (differentiableOn_const _))
    have hr_hol := cd_rC_hol cd isOpen_ball
      (fun z hz => ⟨y₀,hy₀,(hpt_in (ξC z) (hξC_bd z hz).1 (τ z) (hτ_mem z hz)).2⟩) hγ_hol
    exact hτ_hol.add hr_hol
  obtain ⟨H,hH_hol,hH_mem,hH_fix,_,hH_uniq⟩ :=
    holomorphic_banach_fixed_point isOpen_ball hρ_h hGray_hol
      (fun z hz => (hGC_0 (ξC z) (hξC_bd z hz).1).2)
      (fun z hz => hGC_lip (ξC z) (hξC_bd z hz).1)
  let y_hol : ℂ → CV d := fun z => r2c y₀ + embedTangC hd Qy (ξC z) + H z • r2c N₀
  have hy_hol : DifferentiableOn ℂ y_hol (ball (0 : ℂ) 6) :=
    ((differentiableOn_const _).add (differentiableOn_embedTangC hd Qy hξC_hol)).add
      (differentiableOn_cv_smul hH_hol (differentiableOn_const _))
  have hr0_hol : ∀ z ∈ ball (0 : ℂ) 6, cd.rC (y_hol z) = 0 := fun z hz => by
    have hf := hH_fix z hz
    dsimp only [G_ray,GC] at hf
    have : H z + cd.rC (y_hol z) = H z + 0 := by simpa [y_hol] using hf
    exact add_left_cancel this
  have h1m_ball : ∀ z ∈ ball (0 : ℂ) 6, 1 - cdot (ηC z) (ηC z) ∈ ball (1 : ℂ) (1 / 2) := fun z hz => by
    rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg]
    have h1 : ‖ηC z‖ < δ_ch := (hηC_bd z hz).1
    have h2 : (d : ℝ) * δ_ch ^ 2 ≤ 1 / 16 := by
      have hpos : (0 : ℝ) < 1 / (4 * Real.sqrt d) := by positivity
      have hsq : δ_ch ^ 2 ≤ (1 / (4 * Real.sqrt d)) ^ 2 :=
        sq_le_sq' (by linarith only [hδ_ch,hpos]) hδ_ax
      have heq : (d : ℝ) * (1 / (4 * Real.sqrt d)) ^ 2 = 1 / 16 := by
        rw [div_pow,one_pow,mul_pow,Real.sq_sqrt hd_pos.le]
        field_simp [hd_pos.ne']; ring
      linarith only [mul_le_mul_of_nonneg_left hsq hd_pos.le,heq]
    calc ‖cdot (ηC z) (ηC z)‖ ≤ ((d - 1 : ℕ) : ℝ) * ‖ηC z‖ * ‖ηC z‖ := norm_cdot_le _ _
      _ ≤ (d : ℝ) * δ_ch * δ_ch := by
          have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show d - 1 ≤ d by omega)
          gcongr
      _ = (d : ℝ) * δ_ch ^ 2 := by ring
      _ < 1 / 2 := by linarith only [h2]
  let u_hol : ℂ → CV d := fun z => csqrt (1 - cdot (ηC z) (ηC z)) • r2c u₀ + embedTangC hd Qu (ηC z)
  have hu_hol : DifferentiableOn ℂ u_hol (ball (0 : ℂ) 6) := by
    have hsq_hol : DifferentiableOn ℂ (fun z => 1 - cdot (ηC z) (ηC z)) (ball (0 : ℂ) 6) :=
      (differentiableOn_const 1).sub (differentiableOn_cdot hηC_hol hηC_hol)
    have hcsq_hol : DifferentiableOn ℂ (fun z => csqrt (1 - cdot (ηC z) (ηC z))) (ball (0 : ℂ) 6) := by
      intro z hz
      have h1 : DifferentiableAt ℂ csqrt (1 - cdot (ηC z) (ηC z)) :=
        (hasDerivAt_csqrt (h1m_ball z hz)).differentiableAt
      have hcomp : DifferentiableAt ℂ (csqrt ∘ fun w => 1 - cdot (ηC w) (ηC w)) z :=
        h1.comp z (hsq_hol.differentiableAt (isOpen_ball.mem_nhds hz))
      exact hcomp.differentiableWithinAt
    exact (differentiableOn_cv_smul hcsq_hol (differentiableOn_const _)).add
      (differentiableOn_embedTangC hd Qu hηC_hol)
  have hreal_t : ∀ t ∈ Icc (0 : ℝ) 1,
      y_hol (t : ℂ) = r2c (Ψ (x₀ + (ϱ * t) • e)).1 ∧
      u_hol (t : ℂ) = r2c (Ψ (x₀ + (ϱ * t) • e)).2 := by
    intro t ht
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 6 := by
      rw [mem_ball,dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      linarith only [ht.2]
    have hξt : ξC (t : ℂ) = r2c (splitLeft (x₀ + (ϱ * t) • e)) := by
      dsimp only [ξC]; rw [splitLeft_add,splitLeft_smul,r2c_add,r2c_smul]; push_cast; rfl
    have hηt : ηC (t : ℂ) = r2c (splitRight (x₀ + (ϱ * t) • e)) := by
      dsimp only [ηC]; rw [splitRight_add,splitRight_smul,r2c_add,r2c_smul]; push_cast; rfl
    have hxt_norm : ‖x₀ + (ϱ * t) • e‖ < δ_ch := by
      have h1 : ‖(ϱ * t) • e‖ ≤ δ_ch / 16 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hϱ.le ht.1),he,mul_one]
        nlinarith only [ht.1,ht.2,hϱ,hϱ_le]
      exact (norm_add_le _ _).trans_lt (by linarith only [hx0n,h1,hδ_ch])
    have hξt_norm : ‖splitLeft (x₀ + (ϱ * t) • e)‖ < 2 * δ_ch :=
      (norm_splitLeft_le _).trans_lt (by linarith only [hxt_norm,hδ_ch])
    have hHt_eq : H (t : ℂ) = (hR (splitLeft (x₀ + (ϱ * t) • e)) : ℂ) := by
      symm
      have hsp := hhR_spec (splitLeft (x₀ + (ϱ * t) • e)) hξt_norm
      have hcb : (hR (splitLeft (x₀ + (ϱ * t) • e)) : ℂ) ∈ closedBall (0 : ℂ) ρ_h := by
        rw [mem_closedBall,dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_le]; exact hsp.1
      refine hH_uniq (t : ℂ) ht_ball _ hcb ?_
      dsimp only [G_ray,GC]
      rw [hξt,embedTangC_r2c,← r2c_smul,← r2c_add,← r2c_add]
      have hdistC := (hpt_in (r2c (splitLeft (x₀ + (ϱ * t) • e)))
        ((norm_r2c_le _).trans_lt hξt_norm) _ hcb).1
      rw [embedTangC_r2c,← r2c_smul,← r2c_add] at hdistC
      have hdistR : ‖(y₀ + embedTang hd Qy (splitLeft (x₀ + (ϱ * t) • e)) +
          hR (splitLeft (x₀ + (ϱ * t) • e)) • N₀) - y₀‖ < δ := by
        rw [show (y₀ + embedTang hd Qy (splitLeft (x₀ + (ϱ * t) • e)) +
            hR (splitLeft (x₀ + (ϱ * t) • e)) • N₀) - y₀ =
          embedTang hd Qy (splitLeft (x₀ + (ϱ * t) • e)) +
            hR (splitLeft (x₀ + (ϱ * t) • e)) • N₀ by abel]
        calc _ ≤ Real.sqrt d * ‖r2c (embedTang hd Qy (splitLeft (x₀ + (ϱ * t) • e)) +
              hR (splitLeft (x₀ + (ϱ * t) • e)) • N₀)‖ := norm_le_sqrt_mul_norm_r2c _
          _ < Real.sqrt d * (δ / (2 * Real.sqrt d)) := mul_lt_mul_of_pos_left hdistC (by positivity)
          _ = δ / 2 := by field_simp [show Real.sqrt d ≠ 0 by positivity]
          _ < δ := by linarith only [hδ]
      rw [cd.real_rC _ ⟨y₀,hy₀,hdistR⟩,hsp.2,Complex.ofReal_zero,add_zero]
    refine ⟨?_,?_⟩
    · dsimp only [y_hol,Ψ,yChart]; rw [hξt,hHt_eq,embedTangC_r2c,← r2c_smul,← r2c_add,← r2c_add]
    · dsimp only [u_hol,Ψ,uChart]
      rw [hηt,embedTangC_r2c,cdot_r2c,real_inner_self_eq_norm_sq,← Complex.ofReal_one,← Complex.ofReal_sub]
      have hpos1 : 0 < 1 - ‖splitRight (x₀ + (ϱ * t) • e)‖ ^ 2 := by
        have h1 : ‖splitRight (x₀ + (ϱ * t) • e)‖ < 1 / 4 :=
          (norm_splitRight_le _).trans_lt (hxt_norm.trans_le hδ_ch_le)
        nlinarith only [h1,norm_nonneg (splitRight (x₀ + (ϱ * t) • e))]
      rw [csqrt_ofReal hpos1,← r2c_smul,← r2c_add]
  have hdev : ∀ z ∈ ball (0 : ℂ) 6,
      ‖y_hol z - r2c (Ψ x₀).1‖ ≤ C_ch * ϱ ∧ ‖u_hol z - r2c (Ψ x₀).2‖ ≤ C_ch * ϱ := by
    intro z hz
    have h0_eq := hreal_t 0 (left_mem_Icc.mpr zero_le_one)
    simp only [mul_zero,zero_smul,add_zero,Complex.ofReal_zero] at h0_eq
    have hH_diff : ‖H z - H 0‖ ≤ 12 * (d : ℝ) * M * ϱ := by
      have h1 : ‖H z - H 0‖ ≤ ‖GC (ξC z) (H z) - GC (ξC z) (H 0)‖ + ‖GC (ξC z) (H 0) - GC (ξC 0) (H 0)‖ := by
        have hfz := hH_fix z hz
        have hf0 := hH_fix 0 (mem_ball_self (by norm_num))
        dsimp only [G_ray] at hfz hf0
        conv_lhs => rw [← hfz,← hf0]
        simpa [sub_add_sub_cancel] using
          norm_add_le (GC (ξC z) (H z) - GC (ξC z) (H 0)) (GC (ξC z) (H 0) - GC (ξC 0) (H 0))
      have h2 := hGC_lip (ξC z) (hξC_bd z hz).1 (H z) (hH_mem z hz) (H 0) (hH_mem 0 (mem_ball_self (by norm_num)))
      have h3 : ‖GC (ξC z) (H 0) - GC (ξC 0) (H 0)‖ ≤ 6 * (d : ℝ) * M * ϱ := by
        dsimp only [GC]
        rw [add_sub_add_left_eq_sub]
        have hpz := (hpt_in (ξC z) (hξC_bd z hz).1 (H 0) (hH_mem 0 (mem_ball_self (by norm_num)))).2
        have hp0 := (hpt_in (ξC 0) (hξC_bd 0 (mem_ball_self (by norm_num))).1 (H 0)
          (hH_mem 0 (mem_ball_self (by norm_num)))).2
        have hlip := cd.rC_lip y₀ hy₀ _ hpz _ hp0
        have hsub_p : (r2c y₀ + embedTangC hd Qy (ξC z) + H 0 • r2c N₀) -
            (r2c y₀ + embedTangC hd Qy (ξC 0) + H 0 • r2c N₀) = embedTangC hd Qy (ξC z - r2c (splitLeft x₀)) := by
          rw [embedTangC_sub]; dsimp only [ξC]; simp only [mul_zero,zero_smul,add_zero]; abel
        rw [hsub_p] at hlip
        calc _ ≤ M * ‖embedTangC hd Qy (ξC z - r2c (splitLeft x₀))‖ := hlip
          _ ≤ M * ((d : ℝ) * ‖ξC z - r2c (splitLeft x₀)‖) :=
              mul_le_mul_of_nonneg_left (norm_embedTangC_le hd Qy _) (by linarith only [hM])
          _ ≤ M * ((d : ℝ) * (6 * ϱ)) := by gcongr; exact (hξC_bd z hz).2
          _ = 6 * (d : ℝ) * M * ϱ := by ring
      linarith only [h1,h2,h3]
    refine ⟨?_,?_⟩
    · rw [← h0_eq.1]
      have hsub : y_hol z - y_hol 0 =
          embedTangC hd Qy (ξC z - r2c (splitLeft x₀)) + (H z - H 0) • r2c N₀ := by
        dsimp only [y_hol]; rw [embedTangC_sub]; dsimp only [ξC]
        simp only [mul_zero,zero_smul,add_zero]; funext i
        simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
      rw [hsub]
      have ha : ‖embedTangC hd Qy (ξC z - r2c (splitLeft x₀))‖ ≤ 6 * (d : ℝ) * ϱ :=
        (norm_embedTangC_le hd Qy _).trans (by
          have := (hξC_bd z hz).2; nlinarith only [this,hd_pos])
      have hb : ‖(H z - H 0) • r2c N₀‖ ≤ 12 * (d : ℝ) * M * ϱ := by
        rw [norm_smul]
        exact (mul_le_mul hH_diff ((norm_r2c_le N₀).trans hN₀.le) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hC : 6 * (d : ℝ) + 12 * (d : ℝ) * M ≤ C_ch := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have hdM : (d : ℝ) * M ≤ (d : ℝ) ^ 2 * M :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hd1]) (by linarith only [hM])
        have hdM_nn : 0 ≤ (d : ℝ) * M := by positivity
        rw [hC_ch_def]
        have heq : 24 * (d : ℝ) * (1 + 2 * (d : ℝ) * M) = 24 * (d : ℝ) + 48 * ((d : ℝ) ^ 2 * M) := by ring
        change 6 * (d : ℝ) + 12 * (d : ℝ) * M ≤ 24 * (d : ℝ) * (1 + 2 * (d : ℝ) * M)
        linarith only [heq,hd1,hdM,hdM_nn]
      exact (norm_add_le _ _).trans (by nlinarith only [ha,hb,hC,hϱ])
    · rw [← h0_eq.2]
      have hsub : u_hol z - u_hol 0 =
          (csqrt (1 - cdot (ηC z) (ηC z)) - csqrt (1 - cdot (ηC 0) (ηC 0))) • r2c u₀ +
            embedTangC hd Qu (ηC z - r2c (splitRight x₀)) := by
        dsimp only [u_hol]; rw [embedTangC_sub]; dsimp only [ηC]
        simp only [mul_zero,zero_smul,add_zero]; funext i
        simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
      rw [hsub]
      have hcsq_diff : ‖csqrt (1 - cdot (ηC z) (ηC z)) - csqrt (1 - cdot (ηC 0) (ηC 0))‖ ≤ 12 * (d : ℝ) * ϱ := by
        have hlip := csqrt_lipschitz (h1m_ball z hz) (h1m_ball 0 (mem_ball_self (by norm_num)))
        have heq : (1 - cdot (ηC z) (ηC z)) - (1 - cdot (ηC 0) (ηC 0)) =
            cdot (ηC 0 - ηC z) (ηC 0 + ηC z) := by
          generalize ηC 0 = a; generalize ηC z = b
          rw [cdot_sub_left,cdot_add_right,cdot_add_right,cdot_comm b a]; ring
        rw [heq] at hlip
        have hsum_le : ‖ηC 0 + ηC z‖ ≤ 2 := by
          have h0 := (hηC_bd 0 (mem_ball_self (by norm_num))).1
          have hz1 := (hηC_bd z hz).1
          exact (norm_add_le _ _).trans (by linarith only [h0,hz1,hδ_ch_le])
        have hdif : ‖ηC 0 - ηC z‖ ≤ 6 * ϱ := by
          rw [norm_sub_rev]
          have h0eq : ηC 0 = r2c (splitRight x₀) := by dsimp only [ηC]; simp
          rw [h0eq]; exact (hηC_bd z hz).2
        have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show d - 1 ≤ d by omega)
        calc _ ≤ ‖cdot (ηC 0 - ηC z) (ηC 0 + ηC z)‖ := hlip
          _ ≤ ((d - 1 : ℕ) : ℝ) * ‖ηC 0 - ηC z‖ * ‖ηC 0 + ηC z‖ := norm_cdot_le _ _
          _ ≤ (d : ℝ) * (6 * ϱ) * 2 := by gcongr
          _ = 12 * (d : ℝ) * ϱ := by ring
      have ha : ‖(csqrt (1 - cdot (ηC z) (ηC z)) - csqrt (1 - cdot (ηC 0) (ηC 0))) • r2c u₀‖ ≤ 12 * (d : ℝ) * ϱ := by
        rw [norm_smul]
        exact (mul_le_mul hcsq_diff ((norm_r2c_le u₀).trans hu₀.le) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hb : ‖embedTangC hd Qu (ηC z - r2c (splitRight x₀))‖ ≤ 6 * (d : ℝ) * ϱ :=
        (norm_embedTangC_le hd Qu _).trans (by
          have := (hηC_bd z hz).2; nlinarith only [this,hd_pos])
      have hC : 18 * (d : ℝ) ≤ C_ch := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have h1 : (1 : ℝ) ≤ 1 + 2 * (d : ℝ) * M := by nlinarith only [hd1,hM]
        rw [hC_ch_def]
        change 18 * (d : ℝ) ≤ 24 * (d : ℝ) * (1 + 2 * (d : ℝ) * M)
        nlinarith only [hd1,h1]
      exact (norm_add_le _ _).trans (by nlinarith only [ha,hb,hC,hϱ])
  exact ⟨y_hol,u_hol,hy_hol,hu_hol,hr0_hol,hdev,hreal_t⟩

/-- Construct uniform analytic boundary/sphere charts around every `(y₀, u₀) ∈ frontier Ω × S^{d-1}`. -/
theorem exists_uniform_boundary_charts {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (cd : ComplexBoundaryData d Ω) :
    ∃ (δ_ch C_ch : ℝ), 0 < δ_ch ∧ δ_ch ≤ 1 / 4 ∧ 1 ≤ C_ch ∧
      ∀ p₀ : V d × V d, p₀.1 ∈ frontier Ω → ‖p₀.2‖ = 1 →
        Nonempty (BoundaryChart d Ω cd δ_ch C_ch p₀) := by
  have hd : 2 ≤ d := hΩ.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let M := cd.M_c
  let δ := cd.δ_c
  have hM : 1 ≤ M := cd.hM_c
  have hδ : 0 < δ := cd.hδ_c
  let ρ_h : ℝ := min (δ / (8 * Real.sqrt d)) (1 / (32 * (d : ℝ) * M))
  have hρ_h : 0 < ρ_h := lt_min (by positivity) (by positivity)
  let δ_ch : ℝ := min (1 / 8) (min (1 / (4 * Real.sqrt d))
    (min (ρ_h / (8 * (d : ℝ) * M)) (min (δ / (32 * (d : ℝ) * Real.sqrt d))
      (1 / (64 * (d : ℝ) ^ 2 * M)))))
  have hδ_ch : 0 < δ_ch := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hδ_ch_le : δ_ch ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hδ_ax : δ_ch ≤ 1 / (4 * Real.sqrt d) := (min_le_right _ _).trans (min_le_left _ _)
  have hδch_ρh : 8 * (d : ℝ) * M * δ_ch ≤ ρ_h := by
    have h1 : δ_ch ≤ ρ_h / (8 * (d : ℝ) * M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * (d : ℝ) * M)
    have hrhs : 8 * (d : ℝ) * M * (ρ_h / (8 * (d : ℝ) * M)) = ρ_h := by
      field_simp [hd_pos.ne',show M ≠ 0 by linarith]
    linarith only [h2,hrhs]
  let C_ch : ℝ := 24 * (d : ℝ) * (1 + 2 * (d : ℝ) * M)
  have hC_ch : 1 ≤ C_ch := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have h1 : (1 : ℝ) ≤ 1 + 2 * (d : ℝ) * M := by nlinarith only [hd1,hM]
    dsimp only [C_ch]; nlinarith only [hd1,h1]
  refine ⟨δ_ch,C_ch,hδ_ch,hδ_ch_le,hC_ch,fun p₀ hy₀ hu₀ => ?_⟩
  obtain ⟨hg⟩ := build_height_graph_data hΩ cd hy₀
  let y₀ : V d := p₀.1
  let u₀ : V d := p₀.2
  let N₀ : V d := normal Ω y₀
  have hN₀ : ‖N₀‖ = 1 := normal_norm hΩ hy₀
  let Qy := hg.Qy
  have hQy_last : Qy (axis ⟨d - 1,by omega⟩) = N₀ := hg.hQy_last
  let hR := hg.hR
  have hhR_spec := hg.hR_spec
  have hhR_uniq := hg.hR_uniq
  have hhR_zero := hg.hR_zero
  have hhR_lip := hg.hR_lip
  let Qu : V d ≃ₗᵢ[ℝ] V d := householderIso hd u₀ hu₀
  have hQu_last : Qu (axis ⟨d - 1,by omega⟩) = u₀ := householderIso_last hd u₀ hu₀
  obtain ⟨k_ax,neg_ax,hk_pos⟩ := exists_axisPerm_pos hd ⟨u₀,by simpa [mem_sphere_zero_iff_norm] using hu₀⟩
  -- Define chart `Ψ(x) = (y₀ + embedTang Qy (splitLeft x) + hR (splitLeft x) • N₀, √(1 - ‖splitRight x‖^2) • u₀ + embedTang Qu (splitRight x))`
  let yChart : V (d - 1) → V d := fun ξ => y₀ + embedTang hd Qy ξ + hR ξ • N₀
  let uChart : V (d - 1) → V d := fun η => Real.sqrt (1 - ‖η‖ ^ 2) • u₀ + embedTang hd Qu η
  let Ψ : V (2 * (d - 1)) → V d × V d := fun x => (yChart (splitLeft x), uChart (splitRight x))
  have hΨ_zero : Ψ 0 = p₀ := by
    apply Prod.ext
    · dsimp only [Ψ,yChart,hR]
      have h0 : splitLeft (0 : V (2 * (d - 1))) = 0 := by ext j; simp [splitLeft]
      rw [h0,embedTang_zero,hhR_zero,zero_smul,add_zero,add_zero]
    · dsimp only [Ψ,uChart]
      have h0 : splitRight (0 : V (2 * (d - 1))) = 0 := by ext j; simp [splitRight]
      rw [h0,embedTang_zero,norm_zero,sq,mul_zero,sub_zero,Real.sqrt_one,one_smul,add_zero]
  have hy_lip : ∀ ξ₁ ξ₂ : V (d - 1), ‖ξ₁‖ < δ_ch → ‖ξ₂‖ < δ_ch →
      ‖ξ₁ - ξ₂‖ ≤ ‖yChart ξ₁ - yChart ξ₂‖ ∧ ‖yChart ξ₁ - yChart ξ₂‖ ≤ 2 * ‖ξ₁ - ξ₂‖ := by
    intro ξ₁ ξ₂ hξ1 hξ2
    have hsub : yChart ξ₁ - yChart ξ₂ = embedTang hd Qy (ξ₁ - ξ₂) + (hR ξ₁ - hR ξ₂) • N₀ := by
      dsimp only [yChart]; rw [embedTang_sub]; module
    have horth : ⟪embedTang hd Qy (ξ₁ - ξ₂), (hR ξ₁ - hR ξ₂) • N₀⟫ = 0 := by
      rw [real_inner_smul_right,← hQy_last,embedTang_orth,mul_zero]
    have hsq : ‖yChart ξ₁ - yChart ξ₂‖ ^ 2 = ‖ξ₁ - ξ₂‖ ^ 2 + (hR ξ₁ - hR ξ₂) ^ 2 := by
      rw [hsub,norm_add_sq_real,embedTang_norm,horth,norm_smul,Real.norm_eq_abs,hN₀,mul_one,sq_abs]; ring
    have hl := hhR_lip ξ₁ ξ₂ hξ1 hξ2
    have hl2 : (hR ξ₁ - hR ξ₂) ^ 2 ≤ ‖ξ₁ - ξ₂‖ ^ 2 := by
      have : |hR ξ₁ - hR ξ₂| ≤ ‖ξ₁ - ξ₂‖ := hl.trans (by linarith [norm_nonneg (ξ₁ - ξ₂)])
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (hR ξ₁ - hR ξ₂),norm_nonneg (ξ₁ - ξ₂)]) this
    exact ⟨by nlinarith [norm_nonneg (ξ₁ - ξ₂),norm_nonneg (yChart ξ₁ - yChart ξ₂),sq_nonneg (hR ξ₁ - hR ξ₂)],
      by nlinarith [norm_nonneg (ξ₁ - ξ₂),norm_nonneg (yChart ξ₁ - yChart ξ₂)]⟩
  have hu_lip : ∀ η₁ η₂ : V (d - 1), ‖η₁‖ < δ_ch → ‖η₂‖ < δ_ch →
      ‖η₁ - η₂‖ ≤ ‖uChart η₁ - uChart η₂‖ ∧ ‖uChart η₁ - uChart η₂‖ ≤ 2 * ‖η₁ - η₂‖ := by
    intro η₁ η₂ hη1 hη2
    have hδ8 : δ_ch ≤ 1 / 8 := min_le_left _ _
    have hη1_le : ‖η₁‖ ≤ 1 / 8 := hη1.le.trans hδ8
    have hη2_le : ‖η₂‖ ≤ 1 / 8 := hη2.le.trans hδ8
    have hsub : uChart η₁ - uChart η₂ =
        (Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2)) • u₀ + embedTang hd Qu (η₁ - η₂) := by
      dsimp only [uChart]; rw [embedTang_sub]; module
    have horth : ⟪(Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2)) • u₀, embedTang hd Qu (η₁ - η₂)⟫ = 0 := by
      rw [real_inner_smul_left,real_inner_comm,← hQu_last,embedTang_orth,mul_zero]
    have hsq : ‖uChart η₁ - uChart η₂‖ ^ 2 =
        (Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2)) ^ 2 + ‖η₁ - η₂‖ ^ 2 := by
      rw [hsub,norm_add_sq_real,embedTang_norm,horth,norm_smul,Real.norm_eq_abs,hu₀,mul_one,sq_abs]; ring
    have hs_ge1 : 1 / 2 ≤ Real.sqrt (1 - ‖η₁‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [norm_nonneg η₁,hη1_le])
    have hs_ge2 : 1 / 2 ≤ Real.sqrt (1 - ‖η₂‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [norm_nonneg η₂,hη2_le])
    have hdiff_s : |Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2)| ≤ ‖η₁ - η₂‖ := by
      have hprod : (Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2)) *
          (Real.sqrt (1 - ‖η₁‖ ^ 2) + Real.sqrt (1 - ‖η₂‖ ^ 2)) = ‖η₂‖ ^ 2 - ‖η₁‖ ^ 2 := by
        have h1 : Real.sqrt (1 - ‖η₁‖ ^ 2) ^ 2 = 1 - ‖η₁‖ ^ 2 :=
          Real.sq_sqrt (by nlinarith only [norm_nonneg η₁,hη1_le])
        have h2 : Real.sqrt (1 - ‖η₂‖ ^ 2) ^ 2 = 1 - ‖η₂‖ ^ 2 :=
          Real.sq_sqrt (by nlinarith only [norm_nonneg η₂,hη2_le])
        nlinarith only [h1,h2]
      have hsum_ge : (1 : ℝ) ≤ Real.sqrt (1 - ‖η₁‖ ^ 2) + Real.sqrt (1 - ‖η₂‖ ^ 2) := by
        linarith only [hs_ge1,hs_ge2]
      have habs_p := congrArg abs hprod
      rw [abs_mul,abs_of_pos (by linarith only [hsum_ge] : 0 < Real.sqrt (1 - ‖η₁‖ ^ 2) + Real.sqrt (1 - ‖η₂‖ ^ 2))] at habs_p
      have hsq_diff : |‖η₂‖ ^ 2 - ‖η₁‖ ^ 2| ≤ ‖η₁ - η₂‖ := by
        have heq : ‖η₂‖ ^ 2 - ‖η₁‖ ^ 2 = (‖η₂‖ - ‖η₁‖) * (‖η₂‖ + ‖η₁‖) := by ring
        rw [heq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg η₂) (norm_nonneg η₁))]
        have hrev : |‖η₂‖ - ‖η₁‖| ≤ ‖η₁ - η₂‖ := by
          rw [norm_sub_rev]; exact abs_norm_sub_norm_le η₂ η₁
        have hsum_le : ‖η₂‖ + ‖η₁‖ ≤ 1 := by linarith only [hη1_le,hη2_le]
        exact (mul_le_mul hrev hsum_le (add_nonneg (norm_nonneg η₂) (norm_nonneg η₁)) (norm_nonneg _)).trans_eq (mul_one _)
      nlinarith only [habs_p,hsum_ge,hsq_diff,abs_nonneg (Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2))]
    have hs2 : (Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2)) ^ 2 ≤ ‖η₁ - η₂‖ ^ 2 := by
      have ha : 0 ≤ |Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2)| := abs_nonneg _
      have hb : 0 ≤ ‖η₁ - η₂‖ := norm_nonneg _
      have h1 := sq_le_sq' (by linarith only [ha,hb]) hdiff_s
      simpa [sq_abs] using h1
    have hlo_u : ‖η₁ - η₂‖ ≤ ‖uChart η₁ - uChart η₂‖ := by
      have hnn := sq_nonneg (Real.sqrt (1 - ‖η₁‖ ^ 2) - Real.sqrt (1 - ‖η₂‖ ^ 2))
      nlinarith only [hsq,hnn,norm_nonneg (η₁ - η₂),norm_nonneg (uChart η₁ - uChart η₂)]
    have hhi_u : ‖uChart η₁ - uChart η₂‖ ≤ 2 * ‖η₁ - η₂‖ := by
      nlinarith only [hsq,hs2,norm_nonneg (η₁ - η₂),norm_nonneg (uChart η₁ - uChart η₂)]
    exact ⟨hlo_u,hhi_u⟩
  have hmem_bdry : ∀ x ∈ ball (0 : V (2 * (d - 1))) δ_ch, (Ψ x).1 ∈ frontier Ω ∧ ‖(Ψ x).2‖ = 1 := by
    intro x hx
    have hxn : ‖x‖ < δ_ch := by simpa [mem_ball,dist_eq_norm] using hx
    have hξ : ‖splitLeft x‖ < 2 * δ_ch := (norm_splitLeft_le x).trans_lt (by linarith)
    have hη : ‖splitRight x‖ < 1 / 8 := (norm_splitRight_le x).trans_lt (hxn.trans_le (min_le_left _ _))
    refine ⟨(sd_eq_zero_iff hΩ).mp (hhR_spec (splitLeft x) hξ).2,?_⟩
    have hsq : ‖uChart (splitRight x)‖ ^ 2 = 1 := by
      dsimp only [uChart]
      have horth : ⟪Real.sqrt (1 - ‖splitRight x‖ ^ 2) • u₀, embedTang hd Qu (splitRight x)⟫ = 0 := by
        rw [real_inner_smul_left,real_inner_comm,← hQu_last,embedTang_orth,mul_zero]
      rw [norm_add_sq_real,horth,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        hu₀,mul_one,Real.sq_sqrt (by nlinarith [norm_nonneg (splitRight x),hη]),embedTang_norm]
      ring
    nlinarith [norm_nonneg (uChart (splitRight x))]
  have hhemi : ∀ x ∈ ball (0 : V (2 * (d - 1))) δ_ch,
      (2 * Real.sqrt d)⁻¹ ≤ (axisPerm hd k_ax neg_ax (Ψ x).2) ⟨d - 1,by omega⟩ := by
    intro x hx
    have hxn : ‖x‖ < δ_ch := by simpa [mem_ball,dist_eq_norm] using hx
    have hη : ‖splitRight x‖ < δ_ch := (norm_splitRight_le x).trans_lt hxn
    have hdist : ‖(Ψ x).2 - u₀‖ ≤ 2 * δ_ch := by
      have h0 : uChart 0 = u₀ := by dsimp only [uChart]; rw [embedTang_zero,norm_zero]; simp
      have hl := (hu_lip (splitRight x) 0 hη (by simp [hδ_ch])).2
      rw [h0,sub_zero] at hl
      exact hl.trans (by linarith only [hη])
    have hdiff : |(axisPerm hd k_ax neg_ax (Ψ x).2) ⟨d - 1,by omega⟩ -
        (axisPerm hd k_ax neg_ax u₀) ⟨d - 1,by omega⟩| ≤ 2 * δ_ch := by
      have h1 : |(axisPerm hd k_ax neg_ax ((Ψ x).2 - u₀)) ⟨d - 1,by omega⟩| ≤ ‖axisPerm hd k_ax neg_ax ((Ψ x).2 - u₀)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (axisPerm hd k_ax neg_ax ((Ψ x).2 - u₀)) ⟨d - 1,by omega⟩
      rw [(axisPerm hd k_ax neg_ax).norm_map,map_sub] at h1
      exact h1.trans hdist
    have hδ_ax : δ_ch ≤ 1 / (4 * Real.sqrt d) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 2 * δ_ch ≤ (2 * Real.sqrt d)⁻¹ := by
      have heq : 2 * (1 / (4 * Real.sqrt d)) = (2 * Real.sqrt d)⁻¹ := by
        field_simp [show Real.sqrt d ≠ 0 by positivity]; ring
      linarith only [hδ_ax,heq]
    have h3 : (Real.sqrt d)⁻¹ - (2 * Real.sqrt d)⁻¹ = (2 * Real.sqrt d)⁻¹ := by
      field_simp [show Real.sqrt d ≠ 0 by positivity]; ring
    linarith only [(abs_le.mp hdiff).1,hk_pos,h2,h3]
  have hlip_hi : ∀ x₁ ∈ ball (0 : V (2 * (d - 1))) δ_ch, ∀ x₂ ∈ ball (0 : V (2 * (d - 1))) δ_ch,
      dist (Ψ x₁) (Ψ x₂) ≤ 2 * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    have hx1 : ‖x₁‖ < δ_ch := by simpa [mem_ball,dist_eq_norm] using hx₁
    have hx2 : ‖x₂‖ < δ_ch := by simpa [mem_ball,dist_eq_norm] using hx₂
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    have hy1 := (hy_lip _ _ ((norm_splitLeft_le x₁).trans_lt hx1) ((norm_splitLeft_le x₂).trans_lt hx2)).2
    have hu1 := (hu_lip _ _ ((norm_splitRight_le x₁).trans_lt hx1) ((norm_splitRight_le x₂).trans_lt hx2)).2
    rw [← splitLeft_sub] at hy1
    rw [← splitRight_sub] at hu1
    exact max_le (hy1.trans (by have := norm_splitLeft_le (x₁ - x₂); linarith only [this]))
      (hu1.trans (by have := norm_splitRight_le (x₁ - x₂); linarith only [this]))
  have hlip_lo : ∀ x₁ ∈ ball (0 : V (2 * (d - 1))) δ_ch, ∀ x₂ ∈ ball (0 : V (2 * (d - 1))) δ_ch,
      (1 / 2) * ‖x₁ - x₂‖ ≤ dist (Ψ x₁) (Ψ x₂) := by
    intro x₁ hx₁ x₂ hx₂
    have hx1 : ‖x₁‖ < δ_ch := by simpa [mem_ball,dist_eq_norm] using hx₁
    have hx2 : ‖x₂‖ < δ_ch := by simpa [mem_ball,dist_eq_norm] using hx₂
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    have hy1 := (hy_lip _ _ ((norm_splitLeft_le x₁).trans_lt hx1) ((norm_splitLeft_le x₂).trans_lt hx2)).1
    have hu1 := (hu_lip _ _ ((norm_splitRight_le x₁).trans_lt hx1) ((norm_splitRight_le x₂).trans_lt hx2)).1
    rw [← splitLeft_sub] at hy1
    rw [← splitRight_sub] at hu1
    have hmax : max ‖splitLeft (x₁ - x₂)‖ ‖splitRight (x₁ - x₂)‖ ≤ max ‖(Ψ x₁).1 - (Ψ x₂).1‖ ‖(Ψ x₁).2 - (Ψ x₂).2‖ :=
      max_le (hy1.trans (le_max_left _ _)) (hu1.trans (le_max_right _ _))
    have hsplit_norm := norm_le_two_mul_max_split (x₁ - x₂)
    linarith only [hmax,hsplit_norm]
  have hsurj : ∀ w : V d × V d, w.1 ∈ frontier Ω → ‖w.2‖ = 1 → dist w p₀ < δ_ch / 4 →
      ∃ x ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 2), Ψ x = w := by
    intro w hwy hwu hdist
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hdist
    have hdy : ‖w.1 - y₀‖ < δ_ch / 4 := (le_max_left _ _).trans_lt hdist
    have hdu : ‖w.2 - u₀‖ < δ_ch / 4 := (le_max_right _ _).trans_lt hdist
    let ξ : V (d - 1) := projTang hd Qy (w.1 - y₀)
    let η : V (d - 1) := projTang hd Qu w.2
    have hξ_le : ‖ξ‖ < δ_ch / 4 := (projTang_norm_le hd Qy (w.1 - y₀)).trans_lt hdy
    have hη_le : ‖η‖ < δ_ch / 4 := by
      have heq : η = projTang hd Qu (w.2 - u₀) := by
        dsimp only [η]; rw [projTang_sub,← hQu_last,projTang_last,sub_zero]
      rw [heq]; exact (projTang_norm_le hd Qu (w.2 - u₀)).trans_lt hdu
    let x : V (2 * (d - 1)) := joinPair ξ η
    have hx_mem : x ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 2) := by
      rw [mem_ball,dist_eq_norm,sub_zero]
      have h1 := norm_le_two_mul_max_split x
      rw [splitLeft_joinPair,splitRight_joinPair] at h1
      have h2 : max ‖ξ‖ ‖η‖ < δ_ch / 4 := max_lt hξ_le hη_le
      linarith only [h1,h2]
    refine ⟨x,hx_mem,?_⟩
    apply Prod.ext
    · dsimp only [Ψ,yChart]; rw [splitLeft_joinPair]
      have hdec := decomp_along_frame hd Qy (w.1 - y₀)
      rw [hQy_last] at hdec
      have hh_abs : |⟪w.1 - y₀, N₀⟫| ≤ ρ_h := by
        have h1 : |⟪w.1 - y₀, N₀⟫| ≤ ‖w.1 - y₀‖ := by
          have := abs_real_inner_le_norm (w.1 - y₀) N₀; rwa [hN₀,mul_one] at this
        have h2 : δ_ch ≤ ρ_h := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
          have h8 : (1 : ℝ) ≤ 8 * (d : ℝ) * M := by nlinarith only [hd1,hM]
          nlinarith only [h8,hδch_ρh,hδ_ch]
        linarith only [h1,hdy,h2,hδ_ch]
      have hh_eq : ⟪w.1 - y₀, N₀⟫ = hR ξ := by
        refine hhR_uniq ξ (by linarith only [hξ_le,hδ_ch]) ⟪w.1 - y₀, N₀⟫ (abs_le.mp hh_abs) ?_
        have hw1 : y₀ + embedTang hd Qy ξ + ⟪w.1 - y₀, N₀⟫ • N₀ = w.1 := by
          dsimp only [ξ]; rw [add_assoc,← hdec]; abel
        rw [hw1,sd_boundary hwy]
      rw [← hh_eq,add_assoc,← hdec]; abel
    · dsimp only [Ψ,uChart]; rw [splitRight_joinPair]
      have hdec := decomp_along_frame hd Qu w.2
      rw [hQu_last] at hdec
      have hdot_pos : 0 ≤ ⟪w.2, u₀⟫ := by
        have h1 : ‖w.2 - u₀‖ ^ 2 = 2 - 2 * ⟪w.2, u₀⟫ := by rw [norm_sub_sq_real,hwu,hu₀]; ring
        have h2 : ‖w.2 - u₀‖ < 1 := hdu.trans_le (by linarith only [hδ_ch_le,hδ_ch])
        nlinarith only [h1,h2,norm_nonneg (w.2 - u₀)]
      have hsq_dot : ⟪w.2, u₀⟫ ^ 2 = 1 - ‖η‖ ^ 2 := by
        have h1 : ‖w.2‖ ^ 2 = ‖embedTang hd Qu η‖ ^ 2 + ⟪w.2, u₀⟫ ^ 2 := by
          conv_lhs => rw [hdec]
          have horth : ⟪embedTang hd Qu η, ⟪w.2, u₀⟫ • u₀⟫ = 0 := by
            rw [real_inner_smul_right,← hQu_last,embedTang_orth,mul_zero]
          rw [norm_add_sq_real,horth,norm_smul,Real.norm_eq_abs,hu₀,mul_one,sq_abs]; ring
        rw [hwu,one_pow,embedTang_norm] at h1; linarith only [h1]
      have hsqrt_eq : Real.sqrt (1 - ‖η‖ ^ 2) = ⟪w.2, u₀⟫ := by
        rw [← hsq_dot,Real.sqrt_sq hdot_pos]
      rw [hsqrt_eq,add_comm]; exact hdec.symm
  have hlift := build_chart_lift hΩ cd hy₀ hu₀ hρ_h hδ_ch hδ_ch_le hδ_ax rfl hg Qu
  exact ⟨⟨hd,Ψ,k_ax,neg_ax,hΨ_zero,hmem_bdry,hhemi,hlip_hi,hlip_lo,hsurj,hlift⟩⟩

/-! ## Connectedness of the cap `Cap Ω b` and uniform cap-ball volume lower bound -/

/-- The compact incidence cap `C_b = {(y, u) ∈ frontier Ω × S^{d-1} | inc Ω (y, u) ≥ b}`. -/
def Cap {d : ℕ} (Ω : Set (V d)) (b : ℝ) : Set (V d × V d) :=
  {w | w.1 ∈ frontier Ω ∧ ‖w.2‖ = 1 ∧ b ≤ inc Ω w}

private lemma convex_combo_open_closure {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {x y : V d} (hx : x ∈ Ω) (hy : y ∈ closure Ω) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 - θ) • x + θ • y ∈ Ω := by
  by_cases h0 : θ = 0
  · subst h0; simpa using hx
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hΩ.2.2.1 x hx
  have hrad_pos : 0 < ((1 - θ) / θ) * r := mul_pos (div_pos (sub_pos.mpr hθ1) hθ_pos) hr
  obtain ⟨y',hy'Ω,hy'd⟩ := Metric.mem_closure_iff.mp hy (((1 - θ) / θ) * r) hrad_pos
  let x' : V d := x + (θ / (1 - θ)) • (y - y')
  have hx'_mem : x' ∈ Ω := by
    apply hball
    rw [mem_ball,dist_eq_norm]
    dsimp only [x']; rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hθ_pos (sub_pos.mpr hθ1))]
    rw [dist_eq_norm] at hy'd
    have hmul := mul_lt_mul_of_pos_left hy'd (div_pos hθ_pos (sub_pos.mpr hθ1))
    have hrhs : θ / (1 - θ) * ((1 - θ) / θ * r) = r := by
      field_simp [hθ_pos.ne',show (1 - θ) ≠ 0 by linarith]
    linarith only [hmul,hrhs]
  have hcomb : (1 - θ) • x + θ • y = (1 - θ) • x' + θ • y' := by
    dsimp only [x']
    rw [smul_add,smul_smul,mul_div_cancel₀ _ (show (1 - θ) ≠ 0 by linarith)]; module
  rw [hcomb]
  exact hconv hx'_mem hy'Ω (sub_nonneg.mpr hθ1.le) hθ0 (by ring)

/-- Radial projection from an interior point gives a homeomorphism `frontier Ω ≃ₜ S^{d-1}`,
so `frontier Ω` is connected for `d ≥ 2`. -/
theorem frontier_isConnected {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω) :
    IsConnected (frontier Ω) := by
  obtain ⟨x₀,hx₀⟩ := hΩ.2.1
  obtain ⟨r_in,hr_in,hball_in⟩ := Metric.isOpen_iff.mp hΩ.2.2.1 x₀ hx₀
  obtain ⟨R,hR⟩ := hΩ.2.2.2.1.subset_closedBall x₀
  have hcl_R : closure Ω ⊆ closedBall x₀ R := closure_minimal hR isClosed_closedBall
  have hfr_dist : ∀ y ∈ frontier Ω, r_in ≤ ‖y - x₀‖ := fun y hy => by
    by_contra hlt
    have hmem : y ∈ Ω := hball_in (by rw [mem_ball,dist_eq_norm]; linarith)
    exact hy.2 (by rw [hΩ.2.2.1.interior_eq]; exact hmem)
  let πFun : frontier Ω → sphere (0 : V d) 1 := fun y =>
    ⟨‖y.1 - x₀‖⁻¹ • (y.1 - x₀),by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs]
      have hpos : 0 < ‖y.1 - x₀‖ := lt_of_lt_of_le hr_in (hfr_dist y.1 y.2)
      rw [abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']⟩
  have hπ_cont : Continuous πFun := by
    refine Continuous.subtype_mk ?_ _
    have hsub : Continuous (fun y : frontier Ω => y.1 - x₀) := continuous_subtypeVal.sub continuous_const
    have hinv : Continuous (fun y : frontier Ω => ‖y.1 - x₀‖⁻¹) :=
      hsub.norm.inv₀ fun y => (lt_of_lt_of_le hr_in (hfr_dist y.1 y.2)).ne'
    exact hinv.smul hsub
  have hπ_inj : Function.Injective πFun := by
    intro y₁ y₂ heq
    have hv := congrArg Subtype.val heq
    dsimp only [πFun] at hv
    have hp1 : 0 < ‖y₁.1 - x₀‖ := lt_of_lt_of_le hr_in (hfr_dist y₁.1 y₁.2)
    have hp2 : 0 < ‖y₂.1 - x₀‖ := lt_of_lt_of_le hr_in (hfr_dist y₂.1 y₂.2)
    apply Subtype.ext
    rcases lt_trichotomy ‖y₁.1 - x₀‖ ‖y₂.1 - x₀‖ with hlt | heq_n | hgt
    · exfalso
      let θ : ℝ := ‖y₁.1 - x₀‖ / ‖y₂.1 - x₀‖
      have h1 : y₁.1 = (1 - θ) • x₀ + θ • y₂.1 := by
        have h2 : y₁.1 - x₀ = θ • (y₂.1 - x₀) := by
          have := congrArg (fun v : V d => ‖y₁.1 - x₀‖ • v) hv
          simp only [smul_smul,mul_inv_cancel₀ hp1.ne',one_smul] at this
          dsimp only [θ]; rw [div_eq_mul_inv]; exact this
        calc y₁.1 = x₀ + (y₁.1 - x₀) := by abel
          _ = x₀ + θ • (y₂.1 - x₀) := by rw [h2]
          _ = (1 - θ) • x₀ + θ • y₂.1 := by module
      have hmem : y₁.1 ∈ Ω := h1 ▸ convex_combo_open_closure hΩ hconv hx₀ y₂.2.1
        (div_nonneg hp1.le hp2.le) ((div_lt_one hp2).mpr hlt)
      exact y₁.2.2 (by rw [hΩ.2.2.1.interior_eq]; exact hmem)
    · have := congrArg (fun v : V d => ‖y₁.1 - x₀‖ • v) hv
      rw [heq_n] at this
      simp only [smul_smul,mul_inv_cancel₀ hp2.ne',one_smul] at this
      exact sub_left_inj.mp this
    · exfalso
      let θ : ℝ := ‖y₂.1 - x₀‖ / ‖y₁.1 - x₀‖
      have h1 : y₂.1 = (1 - θ) • x₀ + θ • y₁.1 := by
        have h2 : y₂.1 - x₀ = θ • (y₁.1 - x₀) := by
          have := congrArg (fun v : V d => ‖y₂.1 - x₀‖ • v) hv.symm
          simp only [smul_smul,mul_inv_cancel₀ hp2.ne',one_smul] at this
          dsimp only [θ]; rw [div_eq_mul_inv]; exact this
        calc y₂.1 = x₀ + (y₂.1 - x₀) := by abel
          _ = x₀ + θ • (y₁.1 - x₀) := by rw [h2]
          _ = (1 - θ) • x₀ + θ • y₁.1 := by module
      have hmem : y₂.1 ∈ Ω := h1 ▸ convex_combo_open_closure hΩ hconv hx₀ y₁.2.1
        (div_nonneg hp2.le hp1.le) ((div_lt_one hp1).mpr hgt)
      exact y₂.2.2 (by rw [hΩ.2.2.1.interior_eq]; exact hmem)
  have hπ_surj : Function.Surjective πFun := by
    intro e
    have he1 : ‖e.1‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x₀ + t • e.1 ∈ Ω}
    have hSne : S.Nonempty := ⟨0,le_rfl,by simpa using hx₀⟩
    have hSbdd : BddAbove S := ⟨R,fun t ⟨ht0,htΩ⟩ => by
      have h1 : ‖(x₀ + t • e.1) - x₀‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hR htΩ
      rwa [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,he1,mul_one] at h1⟩
    let ρ : ℝ := sSup S
    have hρ_pos : 0 < ρ := by
      have hmem : r_in / 2 ∈ S := ⟨by linarith,hball_in (by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
          abs_of_pos (by linarith),he1,mul_one]; linarith)⟩
      exact lt_of_lt_of_le (by linarith) (le_csSup hSbdd hmem)
    have hcl : x₀ + ρ • e.1 ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t,htS,ht_gt⟩ := exists_lt_of_lt_csSup hSne (show ρ - ε < ρ by linarith)
      have ht_le : t ≤ ρ := le_csSup hSbdd htS
      refine ⟨x₀ + t • e.1,htS.2,?_⟩
      rw [dist_eq_norm,show (x₀ + ρ • e.1) - (x₀ + t • e.1) = (ρ - t) • e.1 by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),he1,mul_one]
      linarith
    have hnot : x₀ + ρ • e.1 ∉ Ω := by
      intro hmem
      obtain ⟨ε,hε,hbe⟩ := Metric.isOpen_iff.mp hΩ.2.2.1 _ hmem
      have hmem' : ρ + ε / 2 ∈ S := ⟨by linarith,hbe (by
        rw [mem_ball,dist_eq_norm,show (x₀ + (ρ + ε / 2) • e.1) - (x₀ + ρ • e.1) = (ε / 2) • e.1 by module,
          norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),he1,mul_one]; linarith)⟩
      have := le_csSup hSbdd hmem'
      linarith
    have hfr : x₀ + ρ • e.1 ∈ frontier Ω := ⟨hcl,by rw [hΩ.2.2.1.interior_eq]; exact hnot⟩
    refine ⟨⟨x₀ + ρ • e.1,hfr⟩,?_⟩
    apply Subtype.ext
    dsimp only [πFun]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hρ_pos,he1,mul_one,
      smul_smul,inv_mul_cancel₀ hρ_pos.ne',one_smul]
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp (by
    exact (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hcl_R))
  let homeo : frontier Ω ≃ₜ sphere (0 : V d) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective πFun ⟨hπ_inj,hπ_surj⟩) hπ_cont
  have hrank : 1 < Module.rank ℝ (V d) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < d by have := hΩ.1; omega)
  have hsph : IsConnected (sphere (0 : V d) 1) := isConnected_sphere hrank (0 : V d) zero_le_one
  have : ConnectedSpace (sphere (0 : V d) 1) := isConnected_iff_connectedSpace.mp hsph
  have : ConnectedSpace (frontier Ω) := homeo.symm.surjective.connectedSpace homeo.symm.continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

/-- The incidence cap `Cap Ω b` is connected for `0 < b ≤ 1 / 2`. -/
theorem cap_isPreconnected {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) : IsPreconnected (Cap Ω b) := by
  have hfr_conn : IsConnected (frontier Ω) := frontier_isConnected hΩ hconv
  have hnorm_cont : ContinuousOn (normal Ω) (frontier Ω) := fun y hy => by
    have hcd : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy
    have hgr : ContDiffAt ℝ ∞ (gradient (sd Ω)) y :=
      (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp y
        (hcd.fderiv_right (m := ∞) (by simp))
    exact hgr.neg.continuousAt.continuousWithinAt
  -- The inward-normal section `Sec := {(y, -normal Ω y) | y ∈ frontier Ω}` is connected and contained in `Cap Ω b`
  let secMap : V d → V d × V d := fun y => (y, -normal Ω y)
  have hsec_cont : ContinuousOn secMap (frontier Ω) := continuousOn_id.prodMk hnorm_cont.neg
  have hsec_conn : IsPreconnected (secMap '' frontier Ω) :=
    hfr_conn.isPreconnected.image secMap hsec_cont
  have hsec_sub : secMap '' frontier Ω ⊆ Cap Ω b := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨hy,by dsimp only [secMap]; rw [norm_neg]; exact normal_norm hΩ hy,?_⟩
    unfold inc
    rw [inner_neg_left,real_inner_self_eq_norm_sq,normal_norm hΩ hy,one_pow,neg_neg]
    exact hb1
  -- Every point `w = (y, u) ∈ Cap Ω b` joins continuously inside `Cap Ω b` to `secMap y`
  have hfiber_conn : ∀ w ∈ Cap Ω b, ∃ F : Set (V d × V d),
      IsPreconnected F ∧ w ∈ F ∧ secMap w.1 ∈ F ∧ F ⊆ Cap Ω b := by
    intro w hw
    let N := normal Ω w.1
    have hN : ‖N‖ = 1 := normal_norm hΩ hw.1
    let v : ℝ → V d := fun s => (1 - s) • w.2 + s • (-N)
    have hv_norm : ∀ s ∈ Icc (0 : ℝ) 1, b ≤ ‖v s‖ ∧ ‖v s‖ ≤ 1 := fun s hs => by
      have hdot : b ≤ ⟪v s, -N⟫ := by
        dsimp only [v]
        rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_neg_right,
          real_inner_self_eq_norm_sq,norm_neg,hN,one_pow,mul_one]
        have hinc : b ≤ -⟪w.2, N⟫ := hw.2.2
        nlinarith only [hs.1,hs.2,hinc,hb1]
      have hlo : b ≤ ‖v s‖ := hdot.trans (by
        have := real_inner_le_norm (v s) (-N); rwa [norm_neg,hN,mul_one] at this)
      have hhi : ‖v s‖ ≤ 1 := by
        dsimp only [v]
        calc _ ≤ ‖(1 - s) • w.2‖ + ‖s • (-N)‖ := norm_add_le _ _
          _ = (1 - s) * 1 + s * 1 := by
              rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1,hw.2.1,norm_neg,hN]
          _ = 1 := by ring
      exact ⟨hlo,hhi⟩
    let γ : ℝ → V d × V d := fun s => (w.1, ‖v s‖⁻¹ • v s)
    have hγ_cont : ContinuousOn γ (Icc 0 1) := by
      have hv_c : Continuous v :=
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      refine continuousOn_const.prodMk ?_
      exact (hv_c.norm.continuousOn.inv₀ fun s hs => (lt_of_lt_of_le hb0 (hv_norm s hs).1).ne').smul hv_c.continuousOn
    refine ⟨γ '' Icc 0 1,(isPreconnected_Icc).image γ hγ_cont,?_ ,?_ ,?_⟩
    · refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
      apply Prod.ext
      · rfl
      · simp [γ,v,hw.2.1]
    · refine ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
      apply Prod.ext
      · rfl
      · simp [γ,v,secMap,N,hN]
    · rintro _ ⟨s,hs,rfl⟩
      have hpos : 0 < ‖v s‖ := lt_of_lt_of_le hb0 (hv_norm s hs).1
      refine ⟨hw.1,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne'],?_⟩
      unfold inc
      rw [real_inner_smul_left]
      have hdot : b ≤ -(⟪v s, N⟫) := by
        dsimp only [v]
        rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_neg_left,
          real_inner_self_eq_norm_sq,hN,one_pow]
        have hinc : b ≤ -⟪w.2, N⟫ := hw.2.2
        nlinarith only [hs.1,hs.2,hinc,hb1]
      have h1 : b ≤ ‖v s‖⁻¹ * (-⟪v s, N⟫) := by
        rw [mul_comm,le_mul_inv_iff₀ hpos]
        calc b * ‖v s‖ ≤ b * 1 := mul_le_mul_of_nonneg_left (hv_norm s hs).2 hb0.le
          _ = b := mul_one _
          _ ≤ -⟪v s, N⟫ := hdot
      linarith
  -- Combine: `Cap Ω b` is covered by connected fibers each meeting the connected section `secMap '' frontier Ω`
  intro U V hU hV hcov hneU hneV
  obtain ⟨w₁,hw₁C,hw₁U⟩ := hneU
  obtain ⟨w₂,hw₂C,hw₂V⟩ := hneV
  obtain ⟨F₁,hF₁_conn,hw₁F₁,hs₁F₁,hF₁_sub⟩ := hfiber_conn w₁ hw₁C
  obtain ⟨F₂,hF₂_conn,hw₂F₂,hs₂F₂,hF₂_sub⟩ := hfiber_conn w₂ hw₂C
  by_contra hdisj
  have hdisj' : ∀ w ∈ Cap Ω b, ¬ (w ∈ U ∧ w ∈ V) := fun w hw hUV => hdisj ⟨w,hw,hUV⟩
  have h1_in_U : secMap w₁.1 ∈ U := by
    rcases hcov (hF₁_sub hs₁F₁) with hU1 | hV1
    · exact hU1
    · exfalso
      obtain ⟨w,hwF,hwUV⟩ := hF₁_conn U V hU hV (hF₁_sub.trans hcov) ⟨w₁,hw₁F₁,hw₁U⟩ ⟨secMap w₁.1,hs₁F₁,hV1⟩
      exact hdisj' w (hF₁_sub hwF) hwUV
  have h2_in_V : secMap w₂.1 ∈ V := by
    rcases hcov (hF₂_sub hs₂F₂) with hU2 | hV2
    · exfalso
      obtain ⟨w,hwF,hwUV⟩ := hF₂_conn U V hU hV (hF₂_sub.trans hcov) ⟨secMap w₂.1,hs₂F₂,hU2⟩ ⟨w₂,hw₂F₂,hw₂V⟩
      exact hdisj' w (hF₂_sub hwF) hwUV
    · exact hV2
  obtain ⟨w,hwS,hwUV⟩ := hsec_conn U V hU hV (hsec_sub.trans hcov)
    ⟨secMap w₁.1,⟨w₁.1,hw₁C.1,rfl⟩,h1_in_U⟩ ⟨secMap w₂.1,⟨w₂.1,hw₂C.1,rfl⟩,h2_in_V⟩
  exact hdisj' w (hsec_sub hwS) hwUV

/-- Uniform cap-ball volume lower bound in chart coordinates: around any `x₀ ∈ ball 0 (δ_ch / 2)`
mapping into `Cap Ω b` (`0 < b ≤ 1 / 4`), every ball `ball x₀ r` (`r` small) contains a sub-ball
of radius `c_sub * r` mapping completely inside `Cap Ω b`! -/
theorem cap_ball_subball {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (cd : ComplexBoundaryData d Ω) {δ_ch C_ch : ℝ} (hδ_ch : 0 < δ_ch) (hδ_ch1 : δ_ch ≤ 1 / 4) :
    ∃ (c_sub r_cap : ℝ), 0 < c_sub ∧ c_sub ≤ 1 / 4 ∧ 0 < r_cap ∧
      ∀ {p₀ : V d × V d} (ch : BoundaryChart d Ω cd δ_ch C_ch p₀),
        ∀ {b : ℝ}, 0 < b → b ≤ 1 / 4 →
        ∀ {x₀ : V (2 * (d - 1))}, x₀ ∈ ball (0 : V (2 * (d - 1))) (δ_ch / 16) →
          ch.Ψ x₀ ∈ Cap Ω b →
        ∀ {r : ℝ}, 0 < r → r ≤ min (δ_ch / 8) r_cap →
          ∃ x₁ : V (2 * (d - 1)),
            ball x₁ (c_sub * r) ⊆ ball x₀ r ∩ ch.Ψ ⁻¹' Cap Ω b := by
  let M := cd.M_c
  let δ := cd.δ_c
  have hM : 1 ≤ M := cd.hM_c
  have hδ : 0 < δ := cd.hδ_c
  let L_inc : ℝ := 2 * Real.sqrt d * M + 2
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by have := hΩ.1; omega))
  have hL_inc : 4 ≤ L_inc := by dsimp only [L_inc]; nlinarith only [hsqd,hM]
  let c_sub : ℝ := min (1 / 4) (1 / (64 * L_inc))
  have hc_sub : 0 < c_sub := lt_min (by norm_num) (by positivity)
  have hc_sub_le : c_sub ≤ 1 / 4 := min_le_left _ _
  let r_cap : ℝ := min (δ / 8) (min (1 / (8 * L_inc)) (δ_ch / 8))
  have hr_cap : 0 < r_cap := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c_sub,r_cap,hc_sub,hc_sub_le,hr_cap,?_⟩
  intro p₀ ch b hb0 hb4 x₀ hx₀ hcap0 r hr hr_le
  have hx0n : ‖x₀‖ < δ_ch / 16 := by simpa [mem_ball,dist_eq_norm] using hx₀
  have hr_δ4 : r ≤ δ_ch / 8 := hr_le.trans (min_le_left _ _)
  have hr_rcap : r ≤ r_cap := hr_le.trans (min_le_right _ _)
  have hr_δ8 : r ≤ δ / 8 := hr_rcap.trans (min_le_left _ _)
  have hr_L : r ≤ 1 / (8 * L_inc) := hr_rcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_ch8 : r ≤ δ_ch / 8 := hr_rcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hball_in_ch : ball x₀ r ⊆ ball (0 : V (2 * (d - 1))) δ_ch := fun x hx => by
    rw [mem_ball,dist_eq_norm,sub_zero]
    have hx' : ‖x - x₀‖ < r := by simpa [mem_ball,dist_eq_norm] using hx
    calc ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
      _ < r + δ_ch / 16 := add_lt_add hx' hx0n
      _ ≤ δ_ch := by linarith only [hr_δ4,hδ_ch]
  -- Lipschitz bound for `x ↦ inc Ω (ch.Ψ x)` on `ball x₀ r`
  have hinc_lip : ∀ x₁ ∈ ball x₀ r, ∀ x₂ ∈ ball x₀ r,
      |inc Ω (ch.Ψ x₁) - inc Ω (ch.Ψ x₂)| ≤ L_inc * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    have hm1 := ch.mem_bdry x₁ (hball_in_ch hx₁)
    have hm2 := ch.mem_bdry x₂ (hball_in_ch hx₂)
    have hdist12 := ch.lip_hi x₁ (hball_in_ch hx₁) x₂ (hball_in_ch hx₂)
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hdist12
    have hdy : ‖(ch.Ψ x₁).1 - (ch.Ψ x₂).1‖ ≤ 2 * ‖x₁ - x₂‖ := (le_max_left _ _).trans hdist12
    have hdu : ‖(ch.Ψ x₁).2 - (ch.Ψ x₂).2‖ ≤ 2 * ‖x₁ - x₂‖ := (le_max_right _ _).trans hdist12
    have hdy_δ : ‖(ch.Ψ x₁).1 - (ch.Ψ x₂).1‖ < δ := by
      have h12 : ‖x₁ - x₂‖ < 2 * r := by
        have ha : ‖x₁ - x₀‖ < r := by simpa [mem_ball,dist_eq_norm] using hx₁
        have hb : ‖x₂ - x₀‖ < r := by simpa [mem_ball,dist_eq_norm] using hx₂
        have : x₁ - x₂ = (x₁ - x₀) - (x₂ - x₀) := by abel
        rw [this]; exact (norm_sub_le _ _).trans_lt (by linarith only [ha,hb])
      linarith only [hdy,h12,hr_δ8,hδ]
    have hn_lip : ‖normal Ω (ch.Ψ x₁).1 - normal Ω (ch.Ψ x₂).1‖ ≤
        Real.sqrt d * M * ‖(ch.Ψ x₁).1 - (ch.Ψ x₂).1‖ := by
      have h1 := cd.nC_lip (ch.Ψ x₂).1 hm2.1 (r2c (ch.Ψ x₁).1) (by
        rw [mem_ball,dist_eq_norm,← r2c_sub]; exact (norm_r2c_le _).trans_lt hdy_δ)
        (r2c (ch.Ψ x₂).1) (mem_ball_self hδ)
      rw [cd.real_nC _ hm1.1,cd.real_nC _ hm2.1,← r2c_sub,← r2c_sub] at h1
      calc _ ≤ Real.sqrt d * ‖r2c (normal Ω (ch.Ψ x₁).1 - normal Ω (ch.Ψ x₂).1)‖ := norm_le_sqrt_mul_norm_r2c _
        _ ≤ Real.sqrt d * (M * ‖r2c ((ch.Ψ x₁).1 - (ch.Ψ x₂).1)‖) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg d)
        _ ≤ Real.sqrt d * (M * ‖(ch.Ψ x₁).1 - (ch.Ψ x₂).1‖) := by gcongr; exact norm_r2c_le _
        _ = Real.sqrt d * M * ‖(ch.Ψ x₁).1 - (ch.Ψ x₂).1‖ := by ring
    have hsplit : inc Ω (ch.Ψ x₁) - inc Ω (ch.Ψ x₂) =
        -(⟪(ch.Ψ x₁).2 - (ch.Ψ x₂).2, normal Ω (ch.Ψ x₁).1⟫ +
          ⟪(ch.Ψ x₂).2, normal Ω (ch.Ψ x₁).1 - normal Ω (ch.Ψ x₂).1⟫) := by
      unfold inc; rw [inner_sub_left,inner_sub_right]; ring
    rw [hsplit,abs_neg]
    have ha : |⟪(ch.Ψ x₁).2 - (ch.Ψ x₂).2, normal Ω (ch.Ψ x₁).1⟫| ≤ 2 * ‖x₁ - x₂‖ := by
      have h1 := abs_real_inner_le_norm ((ch.Ψ x₁).2 - (ch.Ψ x₂).2) (normal Ω (ch.Ψ x₁).1)
      rw [normal_norm hΩ hm1.1,mul_one] at h1; exact h1.trans hdu
    have hb : |⟪(ch.Ψ x₂).2, normal Ω (ch.Ψ x₁).1 - normal Ω (ch.Ψ x₂).1⟫| ≤
        2 * Real.sqrt d * M * ‖x₁ - x₂‖ := by
      have h1 := abs_real_inner_le_norm (ch.Ψ x₂).2 (normal Ω (ch.Ψ x₁).1 - normal Ω (ch.Ψ x₂).1)
      rw [hm2.2,one_mul] at h1
      exact h1.trans (hn_lip.trans ((mul_le_mul_of_nonneg_left hdy (by positivity)).trans_eq (by ring)))
    exact (abs_add_le _ _).trans (by dsimp only [L_inc]; linarith only [ha,hb])
  -- Case split: `inc Ω (ch.Ψ x₀) ≥ 1 / 2` vs `b ≤ inc Ω (ch.Ψ x₀) < 1 / 2`
  by_cases hhigh : (1 / 2 : ℝ) ≤ inc Ω (ch.Ψ x₀)
  · refine ⟨x₀,fun x hx => ?_⟩
    have hx_r : x ∈ ball x₀ r := ball_subset_ball (by nlinarith only [hc_sub_le,hr]) hx
    refine ⟨hx_r,(ch.mem_bdry x (hball_in_ch hx_r)).1,(ch.mem_bdry x (hball_in_ch hx_r)).2,?_⟩
    have hdx : ‖x - x₀‖ < r := by simpa [mem_ball,dist_eq_norm] using hx_r
    have hl := (abs_le.mp (hinc_lip x hx_r x₀ (mem_ball_self hr))).1
    have hLr : L_inc * r ≤ 1 / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hr_L (by linarith only [hL_inc] : 0 ≤ L_inc)
      have hrhs : L_inc * (1 / (8 * L_inc)) = 1 / 8 := by field_simp [show L_inc ≠ 0 by linarith]
      linarith only [h1,hrhs]
    have hLdx : L_inc * ‖x - x₀‖ ≤ 1 / 8 := by
      have : L_inc * ‖x - x₀‖ ≤ L_inc * r := mul_le_mul_of_nonneg_left hdx.le (by linarith only [hL_inc])
      linarith only [this,hLr]
    linarith only [hl,hLdx,hhigh,hb4]
  · -- Near grazing (`b ≤ α₀ < 1 / 2`): nudge `u₀` inward along `T_{u₀} S^{d-1}` toward `-N₀`
    have hα_lt : inc Ω (ch.Ψ x₀) < 1 / 2 := not_le.mp hhigh
    let y₀ := (ch.Ψ x₀).1
    let u₀ := (ch.Ψ x₀).2
    let N₀ := normal Ω y₀
    let α₀ := inc Ω (ch.Ψ x₀)
    have hy₀ : y₀ ∈ frontier Ω := hcap0.1
    have hu₀ : ‖u₀‖ = 1 := hcap0.2.1
    have hN₀ : ‖N₀‖ = 1 := normal_norm hΩ hy₀
    have hα₀_ge : b ≤ α₀ := hcap0.2.2
    have hα₀_pos : 0 < α₀ := lt_of_lt_of_le hb0 hα₀_ge
    let v_in : V d := -N₀ - α₀ • u₀
    have hv_orth : ⟪v_in, u₀⟫ = 0 := by
      dsimp only [v_in]
      rw [inner_sub_left,inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu₀,one_pow,mul_one,
        real_inner_comm]
      have : ⟪u₀, N₀⟫ = -α₀ := by dsimp only [α₀,inc,y₀,u₀,N₀]; ring
      rw [this]; ring
    have hv_sq : ‖v_in‖ ^ 2 = 1 - α₀ ^ 2 := by
      dsimp only [v_in]
      rw [norm_sub_sq_real,norm_neg,hN₀,one_pow,norm_smul,Real.norm_eq_abs,abs_of_pos hα₀_pos,hu₀,mul_one,
        real_inner_smul_right,inner_neg_left,real_inner_comm]
      have : ⟪u₀, N₀⟫ = -α₀ := by dsimp only [α₀,inc,y₀,u₀,N₀]; ring
      rw [this]; ring
    have hv_ge : 1 / 2 ≤ ‖v_in‖ := by nlinarith [norm_nonneg v_in,hα₀_pos,hα_lt]
    let e_in : V d := ‖v_in‖⁻¹ • v_in
    have he_in1 : ‖e_in‖ = 1 := by
      dsimp only [e_in]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith)]
    have he_orth : ⟪e_in, u₀⟫ = 0 := by dsimp only [e_in]; rw [real_inner_smul_left,hv_orth,mul_zero]
    have he_dot : 1 / 2 ≤ -⟪e_in, N₀⟫ := by
      have hdot_v : -⟪v_in, N₀⟫ = 1 - α₀ ^ 2 := by
        dsimp only [v_in]; rw [inner_sub_left,inner_neg_left,real_inner_self_eq_norm_sq,hN₀,one_pow,
          real_inner_smul_left]
        have : ⟪u₀, N₀⟫ = -α₀ := by dsimp only [α₀,inc,y₀,u₀,N₀]; ring
        rw [this]; ring
      have h1 : -⟪e_in, N₀⟫ = ‖v_in‖ := by
        dsimp only [e_in]; rw [real_inner_smul_left,show -(‖v_in‖⁻¹ * ⟪v_in, N₀⟫) = ‖v_in‖⁻¹ * (-⟪v_in, N₀⟫) by ring,
          hdot_v,← hv_sq,sq,← mul_assoc,inv_mul_cancel₀ (by linarith),one_mul]
      linarith only [h1,hv_ge]
    let t : ℝ := r / 8
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_le : t ≤ 1 / 16 := by dsimp only [t]; linarith only [hr_δ4,hδ_ch1]
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith only [ht_pos,ht_le]
    have h1mt : 0 ≤ 1 - t ^ 2 := by linarith only [ht2_le]
    let u₁ : V d := Real.sqrt (1 - t ^ 2) • u₀ + t • e_in
    have hu₁1 : ‖u₁‖ = 1 := by
      have hsq : ‖u₁‖ ^ 2 = 1 := by
        dsimp only [u₁]
        rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hu₀,mul_one,
          Real.sq_sqrt h1mt,norm_smul,Real.norm_eq_abs,abs_of_pos ht_pos,he_in1,mul_one,
          real_inner_smul_left,real_inner_smul_right,real_inner_comm,he_orth]; ring
      nlinarith [norm_nonneg u₁]
    have hsqrt_ge : 1 - t ^ 2 ≤ Real.sqrt (1 - t ^ 2) := by
      have hsq : (1 - t ^ 2) ^ 2 ≤ 1 - t ^ 2 := by nlinarith only [sq_nonneg t,ht2_le]
      exact Real.le_sqrt_of_sq_le hsq
    have hu₁_dist : ‖u₁ - u₀‖ ≤ 2 * t := by
      have hsq : ‖u₁ - u₀‖ ^ 2 ≤ (2 * t) ^ 2 := by
        have hdot : ⟪u₁, u₀⟫ = Real.sqrt (1 - t ^ 2) := by
          dsimp only [u₁]; rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu₀,one_pow,mul_one,
            real_inner_smul_left,he_orth,mul_zero,add_zero]
        rw [norm_sub_sq_real,hu₁1,hu₀,hdot]; nlinarith only [hsqrt_ge,ht_pos,ht_le]
      nlinarith [norm_nonneg (u₁ - u₀),ht_pos]
    have hu₁_inc : α₀ + r / 32 ≤ inc Ω (y₀, u₁) := by
      unfold inc; dsimp only [u₁]
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      have h1 : -(Real.sqrt (1 - t ^ 2) * ⟪u₀, N₀⟫ + t * ⟪e_in, N₀⟫) =
          Real.sqrt (1 - t ^ 2) * α₀ + t * (-⟪e_in, N₀⟫) := by
        have : ⟪u₀, N₀⟫ = -α₀ := by dsimp only [α₀,inc,y₀,u₀,N₀]; ring
        rw [this]; ring
      rw [h1]
      have ha : (1 - t ^ 2) * α₀ ≤ Real.sqrt (1 - t ^ 2) * α₀ := mul_le_mul_of_nonneg_right hsqrt_ge hα₀_pos.le
      have hb : t * (1 / 2) ≤ t * (-⟪e_in, N₀⟫) := mul_le_mul_of_nonneg_left he_dot ht_pos.le
      have hquad : t ^ 2 * α₀ ≤ t / 4 := by nlinarith only [ht_pos,ht_le,hα₀_pos,hα_lt]
      have hcomb : α₀ + t / 4 ≤ Real.sqrt (1 - t ^ 2) * α₀ + t * (-⟪e_in, N₀⟫) := by
        linarith only [ha,hb,hquad]
      dsimp only [t] at hcomb ⊢
      linarith only [hcomb]
    have hdist_p0 : dist (y₀, u₁) p₀ < δ_ch / 4 := by
      have htri : dist (y₀, u₁) p₀ ≤ dist (y₀, u₁) (y₀, u₀) + dist (y₀, u₀) p₀ := dist_triangle _ _ _
      have hd1 : dist (y₀, u₁) (y₀, u₀) ≤ r / 4 := by
        rw [Prod.dist_eq,dist_self,dist_eq_norm,max_eq_right (norm_nonneg _)]
        dsimp only [t] at hu₁_dist; linarith only [hu₁_dist]
      have hd2 : dist (y₀, u₀) p₀ < δ_ch / 8 := by
        have h0 := ch.lip_hi x₀ (ball_subset_ball (by linarith only [hδ_ch]) hx₀) 0 (mem_ball_self hδ_ch)
        rw [ch.map_zero,sub_zero] at h0
        change dist (ch.Ψ x₀) p₀ < δ_ch / 8
        linarith only [h0,hx0n]
      linarith only [htri,hd1,hd2,hr_ch8,hδ_ch]
    obtain ⟨x₁,hx₁_mem,hx₁_eq⟩ := ch.surj (y₀, u₁) hy₀ hu₁1 hdist_p0
    have hx₁_dist : ‖x₁ - x₀‖ ≤ r / 2 := by
      have hlo := ch.lip_lo x₁ (ball_subset_ball (by linarith only [hδ_ch]) hx₁_mem) x₀
        (ball_subset_ball (by linarith only [hδ_ch]) hx₀)
      rw [hx₁_eq,Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hlo
      change (1 / 2) * ‖x₁ - x₀‖ ≤ max ‖y₀ - y₀‖ ‖u₁ - u₀‖ at hlo
      rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)] at hlo
      dsimp only [t] at hu₁_dist
      linarith only [hlo,hu₁_dist]
    refine ⟨x₁,fun x hx => ?_⟩
    have hdx1 : ‖x - x₁‖ < c_sub * r := by simpa [mem_ball,dist_eq_norm] using hx
    have hx_r : x ∈ ball x₀ r := by
      rw [mem_ball,dist_eq_norm]
      calc ‖x - x₀‖ ≤ ‖x - x₁‖ + ‖x₁ - x₀‖ := by simpa [sub_add_sub_cancel] using norm_add_le (x - x₁) (x₁ - x₀)
        _ < c_sub * r + r / 2 := add_lt_add_of_lt_of_le hdx1 hx₁_dist
        _ ≤ r := by nlinarith only [hc_sub_le,hr]
    have hx₁_r : x₁ ∈ ball x₀ r := by rw [mem_ball,dist_eq_norm]; linarith only [hx₁_dist,hr]
    refine ⟨hx_r,(ch.mem_bdry x (hball_in_ch hx_r)).1,(ch.mem_bdry x (hball_in_ch hx_r)).2,?_⟩
    have hl := (abs_le.mp (hinc_lip x hx_r x₁ hx₁_r)).1
    rw [hx₁_eq] at hl
    have hcL : L_inc * (c_sub * r) ≤ r / 64 := by
      have h1 : c_sub ≤ 1 / (64 * L_inc) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hr.le) (by linarith only [hL_inc] : 0 ≤ L_inc)
      have hrhs : L_inc * (1 / (64 * L_inc) * r) = r / 64 := by field_simp [show L_inc ≠ 0 by linarith]
      linarith only [h2,hrhs]
    have hLdx1 : L_inc * ‖x - x₁‖ ≤ r / 64 :=
      (mul_le_mul_of_nonneg_left hdx1.le (by linarith only [hL_inc])).trans hcL
    linarith only [hl,hLdx1,hu₁_inc,hα₀_ge,hr]

/-! ## Continuity of `billiardIter Ω q` on `Inward Ω` -/

/-- `billiardNext Ω` is continuous on the set of inward boundary states (immediate from `one_step_complex_general`). -/
theorem billiardNext_continuousOn_inward {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (cd : ComplexBoundaryData d Ω) :
    ContinuousOn (billiardNext Ω) {w : V d × V d | Inward Ω w} := by
  obtain ⟨c_in,C_step,hc_in,hC_step,hgen⟩ := one_step_complex_general hΩ hconv hana cd
  intro w₀ hw₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let α'₀ : ℝ := inc Ω (billiardNext Ω w₀)
  have hα'₀_pos : 0 < α'₀ := inc_pos_of_inward (inward_billiardNext hΩ hconv hw₀).1
  let K : ℝ := Real.sqrt d * (C_step / α'₀)
  have hK_pos : 0 < K := by
    have hsqd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by have := hΩ.1; omega))
    dsimp only [K]; positivity
  let δ_c : ℝ := min (c_in * α'₀ ^ 2) (ε / (2 * K))
  refine ⟨δ_c,lt_min (mul_pos hc_in (pow_pos hα'₀_pos 2)) (div_pos hε (by positivity)),fun w hw hdist => ?_⟩
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hdist
  have hdy : ‖w.1 - w₀.1‖ < δ_c := (le_max_left _ _).trans_lt hdist
  have hdu : ‖w.2 - w₀.2‖ < δ_c := (le_max_right _ _).trans_lt hdist
  have hdyC : ‖r2c w.1 - r2c w₀.1‖ < c_in * α'₀ ^ 2 := by
    rw [← r2c_sub]; exact (norm_r2c_le _).trans_lt (hdy.trans_le (min_le_left _ _))
  have hduC : ‖r2c w.2 - r2c w₀.2‖ < c_in * α'₀ ^ 2 := by
    rw [← r2c_sub]; exact (norm_r2c_le _).trans_lt (hdu.trans_le (min_le_left _ _))
  obtain ⟨y',v',_,_,_,hdev,hreal⟩ := hgen hw₀ isOpen_univ
    (differentiableOn_const (r2c w.1)) (differentiableOn_const (r2c w.2))
    (fun _ _ => hdyC) (fun _ _ => hduC)
  obtain ⟨hy'eq,hv'eq⟩ := hreal 0 (mem_univ 0) w hw rfl rfl
  obtain ⟨hy'bd,hv'bd⟩ := hdev 0 (mem_univ 0)
  rw [hy'eq,← r2c_sub] at hy'bd
  rw [hv'eq,← r2c_sub] at hv'bd
  have hm_lt : max ‖r2c w.1 - r2c w₀.1‖ ‖r2c w.2 - r2c w₀.2‖ < ε / (2 * K) := by
    refine max_lt ?_ ?_
    · rw [← r2c_sub]; exact (norm_r2c_le _).trans_lt (hdy.trans_le (min_le_right _ _))
    · rw [← r2c_sub]; exact (norm_r2c_le _).trans_lt (hdu.trans_le (min_le_right _ _))
  have hbd_comp : ∀ v : V d, ‖r2c v‖ ≤ (C_step / α'₀) * max ‖r2c w.1 - r2c w₀.1‖ ‖r2c w.2 - r2c w₀.2‖ → ‖v‖ < ε := by
    intro v hv
    calc ‖v‖ ≤ Real.sqrt d * ‖r2c v‖ := norm_le_sqrt_mul_norm_r2c v
      _ ≤ Real.sqrt d * ((C_step / α'₀) * max ‖r2c w.1 - r2c w₀.1‖ ‖r2c w.2 - r2c w₀.2‖) :=
          mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg d)
      _ = K * max ‖r2c w.1 - r2c w₀.1‖ ‖r2c w.2 - r2c w₀.2‖ := by dsimp only [K]; ring
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hm_lt hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := by linarith
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact max_lt (hbd_comp _ hy'bd) (hbd_comp _ hv'bd)

theorem billiardIter_continuousOn_inward {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (cd : ComplexBoundaryData d Ω) (q : ℕ) :
    ContinuousOn (billiardIter Ω q) {w : V d × V d | Inward Ω w} := by
  induction q with
  | zero => exact continuousOn_id
  | succ q ih =>
    have heq : billiardIter Ω (q + 1) = billiardNext Ω ∘ billiardIter Ω q := by
      funext w; simp [billiardIter,Function.iterate_succ_apply']
    rw [heq]
    exact (billiardNext_continuousOn_inward hΩ hconv hana cd).comp ih fun w hw =>
      inward_billiardIter hΩ hconv hw q

end Analytic
end Weyl
