module

public import TwoTermWeylLawLean.JetCalculus

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Weyl.Variation

variable {k d m : ℕ} {x : V k} {f g : V k → ℝ} {B B₁ B₂ c : ℝ}

theorem partialAt_zero (f : V k → ℝ) (x : V k) (I : Fin 0 → Fin k) :
    partialAt f x 0 I = f x := by
  simp [partialAt,iteratedFDeriv_zero_apply]

theorem partialAt_succ (hf : ContDiffAt ℝ ∞ f x) (h : ℕ) (I : Fin (h+1) → Fin k) :
    partialAt f x (h+1) I =
      partialAt (fun w => fderiv ℝ f w (axis (I (Fin.last h)))) x h (Fin.init I) := by
  unfold partialAt
  rw [iteratedFDeriv_succ_apply_right]
  let L : (V k →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (axis (I (Fin.last h)))
  have hd : ContDiffAt ℝ h (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).of_le (by simp)
  have hcomp := congrArg (fun M : V k [×h]→L[ℝ] ℝ => M (fun i : Fin h => axis (Fin.init I i)))
    (L.iteratedFDeriv_comp_left hd le_rfl)
  exact hcomp.symm

theorem bounded_zero_iff : bounded f x 0 B ↔ |f x| ≤ B := by
  constructor
  · intro h
    simpa [partialAt_zero] using h 0 le_rfl Fin.elim0
  · intro h j hj I
    have : j = 0 := Nat.le_zero.mp hj
    subst j
    simpa [partialAt_zero] using h

theorem bounded_succ_iff (hf : ContDiffAt ℝ ∞ f x) :
    bounded f x (m+1) B ↔ |f x| ≤ B ∧
      ∀ a : Fin k, bounded (fun w => fderiv ℝ f w (axis a)) x m B := by
  constructor
  · intro hb
    refine ⟨bounded_zero_iff.mp (fun h hh => hb h (hh.trans (Nat.zero_le _))),fun a h hh I => ?_⟩
    let J : Fin (h+1) → Fin k := Fin.snoc I a
    have hinit : Fin.init J = I := by
      funext i; simp [J,Fin.init]
    have hlast : J (Fin.last h) = a := by simp [J]
    have hp := partialAt_succ hf h J
    rw [hinit,hlast] at hp
    rw [← hp]
    exact hb (h+1) (Nat.succ_le_succ hh) J
  · rintro ⟨h0,hder⟩ h hh I
    cases h with
    | zero => simpa [partialAt_zero] using h0
    | succ j =>
      rw [partialAt_succ hf j I]
      exact hder (I (Fin.last j)) j (Nat.le_of_succ_le_succ hh) (Fin.init I)

theorem bounded_congr (heq : f =ᶠ[𝓝 x] g) : bounded f x m B ↔ bounded g x m B := by
  constructor <;> intro hb h hh I
  · have h1 := (heq.iteratedFDeriv ℝ h).eq_of_nhds
    simpa [partialAt,h1] using hb h hh I
  · have h1 := (heq.symm.iteratedFDeriv ℝ h).eq_of_nhds
    simpa [partialAt,h1] using hb h hh I

theorem bounded_mono (hB : B₁ ≤ B₂) (hb : bounded f x m B₁) : bounded f x m B₂ :=
  fun h hh I => (hb h hh I).trans hB

theorem bounded_le_order {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hb : bounded f x m₂ B) :
    bounded f x m₁ B :=
  fun h hh I => hb h (hh.trans hm) I

theorem bounded_nonneg (hb : bounded f x m B) : 0 ≤ B :=
  (abs_nonneg _).trans (bounded_zero_iff.mp (bounded_le_order (Nat.zero_le m) hb))

theorem bounded_const {r : ℝ} (hr : |r| ≤ B) : bounded (fun _ : V k => r) x m B := by
  intro h _ I
  cases h with
  | zero => simpa [partialAt_zero] using hr
  | succ j =>
    rw [partialAt,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    simpa using (abs_nonneg r).trans hr

theorem eventually_diff1 (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ f w :=
  ((hf.of_le (m := (1 : ℕ)) (by simp)).eventually (by simp)).mono fun _ hw =>
    hw.differentiableAt one_ne_zero

theorem bounded_neg (hf : ContDiffAt ℝ ∞ f x) (hb : bounded f x m B) :
    bounded (fun w => -f w) x m B := by
  induction m generalizing f with
  | zero =>
    rw [bounded_zero_iff] at hb ⊢
    simpa [abs_neg] using hb
  | succ m ih =>
    rw [bounded_succ_iff hf.neg]
    rw [bounded_succ_iff hf] at hb
    refine ⟨by simpa [abs_neg] using hb.1,fun a => ?_⟩
    have hev : (fun w => fderiv ℝ (fun u => -f u) w (axis a)) =ᶠ[𝓝 x]
        fun w => -(fderiv ℝ f w (axis a)) :=
      (eventually_diff1 hf).mono fun w hw => by
        change fderiv ℝ (-f) w (axis a) = _
        rw [hw.hasFDerivAt.neg.fderiv]
        rfl
    exact (bounded_congr hev).mpr (ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const) (hb.2 a))

theorem bounded_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h1 : bounded f x m B₁) (h2 : bounded g x m B₂) :
    bounded (fun w => f w + g w) x m (B₁ + B₂) := by
  induction m generalizing f g with
  | zero =>
    rw [bounded_zero_iff] at h1 h2 ⊢
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  | succ m ih =>
    rw [bounded_succ_iff (hf.add hg)]
    rw [bounded_succ_iff hf] at h1
    rw [bounded_succ_iff hg] at h2
    refine ⟨(abs_add_le _ _).trans (add_le_add h1.1 h2.1),fun a => ?_⟩
    have hev : (fun w => fderiv ℝ (fun u => f u + g u) w (axis a)) =ᶠ[𝓝 x]
        fun w => fderiv ℝ f w (axis a) + fderiv ℝ g w (axis a) := by
      filter_upwards [eventually_diff1 hf,eventually_diff1 hg] with w hwf hwg
      change fderiv ℝ (f + g) w (axis a) = _
      rw [(hwf.hasFDerivAt.add hwg.hasFDerivAt).fderiv]
      rfl
    exact (bounded_congr hev).mpr (ih
      ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
      (h1.2 a) (h2.2 a))

theorem bounded_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h1 : bounded f x m B₁) (h2 : bounded g x m B₂) :
    bounded (fun w => f w - g w) x m (B₁ + B₂) := by
  simpa [sub_eq_add_neg] using bounded_add hf hg.neg h1 (bounded_neg hg h2)

theorem bounded_sum {ι : Type} (s : Finset ι) (F : ι → V k → ℝ) (B : ι → ℝ)
    (hF : ∀ i ∈ s, ContDiffAt ℝ ∞ (F i) x)
    (hB : ∀ i ∈ s, bounded (F i) x m (B i)) :
    bounded (fun w => ∑ i ∈ s, F i w) x m (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bounded_const (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ContDiffAt ℝ ∞ (fun w => ∑ i ∈ s, F i w) x :=
      ContDiffAt.sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    exact bounded_add hFa hFs (hB a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        (fun i hi => hB i (Finset.mem_insert_of_mem hi)))

theorem bounded_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h1 : bounded f x m B₁) (h2 : bounded g x m B₂) :
    bounded (fun w => f w * g w) x m (2 ^ m * B₁ * B₂) := by
  induction m generalizing f g with
  | zero =>
    rw [bounded_zero_iff] at h1 h2 ⊢
    rw [pow_zero,one_mul,abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (bounded_nonneg (m := 0) (bounded_zero_iff.mpr h1))
  | succ m ih =>
    rw [bounded_succ_iff (hf.mul hg)]
    rw [bounded_succ_iff hf] at h1
    rw [bounded_succ_iff hg] at h2
    have hB1 : 0 ≤ B₁ := (abs_nonneg _).trans h1.1
    have hB2 : 0 ≤ B₂ := (abs_nonneg _).trans h2.1
    refine ⟨?_,fun a => ?_⟩
    · rw [abs_mul]
      have hpow : (1 : ℝ) ≤ 2 ^ (m+1) := one_le_pow₀ (by norm_num)
      calc
        |f x| * |g x| ≤ B₁ * B₂ := mul_le_mul h1.1 h2.1 (abs_nonneg _) hB1
        _ = 1 * (B₁ * B₂) := (one_mul _).symm
        _ ≤ 2 ^ (m+1) * (B₁ * B₂) := mul_le_mul_of_nonneg_right hpow (mul_nonneg hB1 hB2)
        _ = 2 ^ (m+1) * B₁ * B₂ := by ring
    · have hev : (fun w => fderiv ℝ (fun u => f u * g u) w (axis a)) =ᶠ[𝓝 x]
          fun w => fderiv ℝ f w (axis a) * g w + f w * fderiv ℝ g w (axis a) := by
        filter_upwards [eventually_diff1 hf,eventually_diff1 hg] with w hwf hwg
        change fderiv ℝ (f * g) w (axis a) = _
        rw [(hwf.hasFDerivAt.mul hwg.hasFDerivAt).fderiv]
        change f w * fderiv ℝ g w (axis a) + g w * fderiv ℝ f w (axis a) = _
        ring
      have hfa : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w (axis a)) x :=
        (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      have hga : ContDiffAt ℝ ∞ (fun w => fderiv ℝ g w (axis a)) x :=
        (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      have h1m : bounded f x m B₁ :=
        bounded_le_order (Nat.le_succ m) ((bounded_succ_iff hf).mpr h1)
      have h2m : bounded g x m B₂ :=
        bounded_le_order (Nat.le_succ m) ((bounded_succ_iff hg).mpr h2)
      have hsum := bounded_add (hfa.mul hg) (hf.mul hga)
        (ih hfa hg (h1.2 a) h2m) (ih hf hga h1m (h2.2 a))
      have heq : 2 ^ m * B₁ * B₂ + 2 ^ m * B₁ * B₂ = 2 ^ (m+1) * B₁ * B₂ := by
        rw [pow_succ]; ring
      rw [heq] at hsum
      exact (bounded_congr hev).mpr hsum

def invBound : ℕ → ℝ → ℝ → ℝ
  | 0, c, _ => c
  | m + 1, c, B => 2 ^ (2 * m) * (invBound m c B) ^ 2 * B

theorem invBound_ge (hc : 1 ≤ c) (hB : 1 ≤ B) (m : ℕ) : c ≤ invBound m c B := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    unfold invBound
    have hi : 1 ≤ invBound m c B := hc.trans ih
    have h2 : (1 : ℝ) ≤ 2 ^ (2 * m) := one_le_pow₀ (by norm_num)
    have hsq : c ≤ (invBound m c B) ^ 2 := by nlinarith
    have hsq0 : 0 ≤ (invBound m c B) ^ 2 := sq_nonneg _
    calc
      c ≤ (invBound m c B) ^ 2 := hsq
      _ = 1 * (invBound m c B) ^ 2 * 1 := by ring
      _ ≤ 2 ^ (2 * m) * (invBound m c B) ^ 2 * B :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2 hsq0) hB zero_le_one
          (mul_nonneg (by positivity) hsq0)

theorem bounded_inv (hf : ContDiffAt ℝ ∞ f x) (hc : 1 ≤ c) (hB : 1 ≤ B)
    (hlo : c⁻¹ ≤ |f x|) (hb : bounded f x m B) :
    bounded (fun w => (f w)⁻¹) x m (invBound m c B) := by
  have hfx : f x ≠ 0 := by
    intro h0
    rw [h0,abs_zero] at hlo
    have : (0 : ℝ) < c⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hinv0 : |(f x)⁻¹| ≤ c := by
    rw [abs_inv]
    exact (inv_le_comm₀ (abs_pos.mpr hfx) (by linarith)).mpr hlo
  have hfinv : ContDiffAt ℝ ∞ (fun w => (f w)⁻¹) x := hf.inv hfx
  induction m with
  | zero =>
    rw [bounded_zero_iff]
    exact hinv0
  | succ m ih =>
    rw [bounded_succ_iff hfinv]
    have hbm : bounded f x m B := bounded_le_order (Nat.le_succ m) hb
    have hih : bounded (fun w => (f w)⁻¹) x m (invBound m c B) := ih hbm
    refine ⟨hinv0.trans (invBound_ge hc hB (m+1)),fun a => ?_⟩
    have hne : ∀ᶠ w in 𝓝 x, f w ≠ 0 := hf.continuousAt.eventually_ne hfx
    have hev : (fun w => fderiv ℝ (fun u => (f u)⁻¹) w (axis a)) =ᶠ[𝓝 x]
        fun w => -(((f w)⁻¹ * (f w)⁻¹) * fderiv ℝ f w (axis a)) := by
      filter_upwards [eventually_diff1 hf,hne] with w hwf hw0
      change fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ f) w (axis a) = _
      rw [((hasDerivAt_inv hw0).comp_hasFDerivAt w hwf.hasFDerivAt).fderiv]
      change (-(f w ^ 2)⁻¹) * fderiv ℝ f w (axis a) = _
      field_simp [hw0]
    have hfa : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w (axis a)) x :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hfa_b : bounded (fun w => fderiv ℝ f w (axis a)) x m B :=
      ((bounded_succ_iff hf).mp hb).2 a
    have hsq := bounded_mul hfinv hfinv hih hih
    have hprod := bounded_mul (hfinv.mul hfinv) hfa hsq hfa_b
    have hneg := bounded_neg ((hfinv.mul hfinv).mul hfa) hprod
    have heq : 2 ^ m * (2 ^ m * invBound m c B * invBound m c B) * B = invBound (m+1) c B := by
      change 2 ^ m * (2 ^ m * invBound m c B * invBound m c B) * B =
        2 ^ (2 * m) * (invBound m c B) ^ 2 * B
      rw [show 2 * m = m + m by ring,pow_add]
      ring
    rw [heq] at hneg
    exact (bounded_congr hev).mpr hneg

def compBound (d : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, Br, _ => Br
  | m + 1, Br, BP => (d : ℝ) * (2 ^ m * compBound d m Br BP * BP)

theorem compBound_ge (hd : 1 ≤ d) (hBr : 0 ≤ B₁) (hBP : 1 ≤ B₂) (m : ℕ) :
    B₁ ≤ compBound d m B₁ B₂ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    unfold compBound
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hih0 : 0 ≤ compBound d m B₁ B₂ := hBr.trans ih
    have h1 : compBound d m B₁ B₂ ≤ 2 ^ m * compBound d m B₁ B₂ * B₂ :=
      calc
        compBound d m B₁ B₂ = 1 * compBound d m B₁ B₂ * 1 := by ring
        _ ≤ 2 ^ m * compBound d m B₁ B₂ * B₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 hih0) hBP zero_le_one
            (mul_nonneg (by positivity) hih0)
    calc
      B₁ ≤ compBound d m B₁ B₂ := ih
      _ = 1 * compBound d m B₁ B₂ := (one_mul _).symm
      _ ≤ (d : ℝ) * (2 ^ m * compBound d m B₁ B₂ * B₂) :=
        mul_le_mul hd1 h1 hih0 (by positivity)

theorem bounded_comp (hd : 1 ≤ d) {r : V d → ℝ} {P : V k → V d}
    (hr : ContDiffAt ℝ ∞ r (P x)) (hP : ContDiffAt ℝ ∞ P x)
    (hBr : 0 ≤ B₁) (hBP : 1 ≤ B₂)
    (hbr : bounded r (P x) m B₁)
    (hbP : ∀ j : Fin d, bounded (fun w => P w j) x m B₂) :
    bounded (fun w => r (P w)) x m (compBound d m B₁ B₂) := by
  induction m generalizing r with
  | zero =>
    rw [bounded_zero_iff] at hbr ⊢
    exact hbr
  | succ m ih =>
    have hcomp_s : ContDiffAt ℝ ∞ (fun w => r (P w)) x := hr.comp x hP
    rw [bounded_succ_iff hcomp_s]
    rw [bounded_succ_iff hr] at hbr
    have h0 : |r (P x)| ≤ compBound d (m+1) B₁ B₂ :=
      hbr.1.trans (compBound_ge hd hBr hBP (m+1))
    refine ⟨h0,fun a => ?_⟩
    have hev : (fun w => fderiv ℝ (fun u => r (P u)) w (axis a)) =ᶠ[𝓝 x]
        fun w => ∑ j : Fin d,
          fderiv ℝ r (P w) (axis j) * fderiv ℝ (fun u => P u j) w (axis a) := by
      have hrc : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ r (P w) :=
        hP.continuousAt.eventually (eventually_diff1 hr)
      have hPc : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ P w :=
        ((hP.of_le (m := (1 : ℕ)) (by simp)).eventually (by simp)).mono fun _ hw =>
          hw.differentiableAt one_ne_zero
      filter_upwards [hrc,hPc] with w hwr hwP
      change fderiv ℝ (r ∘ P) w (axis a) = _
      rw [(hwr.hasFDerivAt.comp w hwP.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
      have hexp := axis_expansion (fderiv ℝ P w (axis a))
      conv_lhs => rw [← hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,smul_eq_mul,mul_comm]
      have hproj : HasFDerivAt (fun u => P u j)
          ((EuclideanSpace.proj j).comp (fderiv ℝ P w)) w := by
        change HasFDerivAt (EuclideanSpace.proj j ∘ P) _ w
        exact (EuclideanSpace.proj j).hasFDerivAt.comp w hwP.hasFDerivAt
      rw [hproj.fderiv]
      rfl
    have hterm_s : ∀ j : Fin d, ContDiffAt ℝ ∞
        (fun w => fderiv ℝ r (P w) (axis j) * fderiv ℝ (fun u => P u j) w (axis a)) x := by
      intro j
      have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ r (P w) (axis j)) x :=
        ((hr.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).comp x hP
      have hPj : ContDiffAt ℝ ∞ (fun u => P u j) x := by
        change ContDiffAt ℝ ∞ (EuclideanSpace.proj j ∘ P) x
        exact (EuclideanSpace.proj j).contDiff.contDiffAt.comp x hP
      have h2 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fun u => P u j) w (axis a)) x :=
        (hPj.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      exact h1.mul h2
    have hterm_b : ∀ j : Fin d, bounded
        (fun w => fderiv ℝ r (P w) (axis j) * fderiv ℝ (fun u => P u j) w (axis a)) x m
        (2 ^ m * compBound d m B₁ B₂ * B₂) := by
      intro j
      have h1s : ContDiffAt ℝ ∞ (fun y => fderiv ℝ r y (axis j)) (P x) :=
        (hr.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      have hPj : ContDiffAt ℝ ∞ (fun u => P u j) x := by
        change ContDiffAt ℝ ∞ (EuclideanSpace.proj j ∘ P) x
        exact (EuclideanSpace.proj j).contDiff.contDiffAt.comp x hP
      have h2s : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fun u => P u j) w (axis a)) x :=
        (hPj.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      have hbPm : ∀ i : Fin d, bounded (fun w => P w i) x m B₂ :=
        fun i => bounded_le_order (Nat.le_succ m) (hbP i)
      have hb1 := ih h1s (hbr.2 j) hbPm
      have hb2 := ((bounded_succ_iff hPj).mp (hbP j)).2 a
      exact bounded_mul (h1s.comp x hP) h2s hb1 hb2
    have hsum := bounded_sum Finset.univ
      (fun j w => fderiv ℝ r (P w) (axis j) * fderiv ℝ (fun u => P u j) w (axis a))
      (fun _ => 2 ^ m * compBound d m B₁ B₂ * B₂)
      (fun j _ => hterm_s j) (fun j _ => hterm_b j)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    exact (bounded_congr hev).mpr hsum

end Jet
end Weyl
