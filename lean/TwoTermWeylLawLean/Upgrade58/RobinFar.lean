module

public import TwoTermWeylLawLean.Upgrade58.RobinBandRealization
public import TwoTermWeylLawLean.TraceBound

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d n m : ℕ} {Ω D : Set (V d)} {T : Operator Ω}

theorem diagonal_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : Fin n → H} {w : Fin n → ℝ}
    (h : ∀ i j, ⟪x i,x j⟫ = if i = j then (w j : ℂ) else 0) (z : Fin n → ℂ) :
    ‖∑ i, z i • x i‖ ^ 2 = ∑ i, w i * ‖z i‖^2 := by
  apply Complex.ofReal_injective
  have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, z i • x i)
  rw [← RCLike.ofReal_pow] at he
  refine he.symm.trans ?_
  rw [Complex.ofReal_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left,inner_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [inner_smul_right,h]
    simp only [↓reduceIte]
    rw [← mul_assoc,Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  · intro j _ hj
    simp [inner_smul_right,h,hj.symm]

theorem reference_form {u v : Field d} {s : ℝ} (hu : ScalarMode Ω D 0 s u)
    (hv : Essential Ω D v) :
    ⟪liftData hv.1,liftData hu.1.1⟫ = ((s + 1 : ℝ) : ℂ) * pair Ω u.f v.f := by
  have he := hu.2.2 v hv
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero] at he
  rw [PiLp.inner_apply,Fintype.sum_option,Complex.ofReal_add,Complex.ofReal_one,
    add_mul,one_mul,add_comm,← he]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (field_inner hv.1 hu.1.1)
  rw [inner_pair]
  exact pair_congr (hu.1.1.2.2 i).1.coeFn_toLp (hv.1.2.2 i).1.coeFn_toLp

/-- On a reference spectral band, the multiplicative trace estimate gives
a square-root bound on the operator norm, independent of the band rank. -/
theorem reference_trace (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {D : Set (V d)} {g : Fin n → Field d}
      {s : Fin n → ℝ} {v : ℝ}, 1 ≤ v → (∀ i, (s i)^2 ≤ 9*v^2) →
      ∀ hg : ∀ i, ScalarMode Ω D 0 (s i ^ 2) (g i),
      (∀ i j, pair Ω (g i).f (g j).f = if i = j then 1 else 0) →
      ∀ z : Fin n → ℂ, ‖∑ i, z i • traceY (hg i).1.1‖ ≤
        C * Real.sqrt v * Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
  obtain ⟨A,hA,h⟩ := trace_bound hΩ
  refine ⟨Real.sqrt (11*A),by positivity,?_⟩
  intro n D g s v hv hs hg ho z
  let x := fun i => liftData (hg i).1.1
  let a := fun i => traceY (hg i).1.1
  let u : traceGraph Ω := ⟨∑ i, z i • (x i,a i),Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (mem_traceGraph hΩ (hg i).1.1)⟩
  have h1 : ‖u.val.1‖^2 = ∑ i, ((s i)^2+1) * ‖z i‖^2 := by
    simp only [u,Prod.fst_sum,Prod.smul_fst]
    apply diagonal_norm
    intro i j
    unfold x
    rw [reference_form (hg j) (hg i).1,ho]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij,Ne.symm hij]
  have h2 : ‖u.val.1 none‖^2 = ∑ i, ‖z i‖^2 := by
    have he : u.val.1 none = ∑ i, z i • fieldL2 (hg i).1.1 := by
      simp only [u,Prod.fst_sum,Prod.smul_fst]
      let L : Data Ω →L[ℂ] Space Ω := PiLp.proj 2 _ none
      change L (∑ j, z j • x j) = _
      rw [map_sum]
      rfl
    rw [he,diagonal_norm (w := fun _ => 1) (by
      simpa using (orthonormal_iff_ite.mp (field_orthonormal (fun i => (hg i).1.1) ho)))]
    simp
  have h3 : u.val.2 = ∑ i, z i • traceY (hg i).1.1 := by
    simp only [u,Prod.snd_sum,Prod.smul_snd]; rfl
  have hv' : 0 < v := by linarith
  have h4 : ‖u.val.1‖^2 ≤ 10*v^2 * (∑ i, ‖z i‖^2) := by
    rw [h1,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by nlinarith [hs i]) (sq_nonneg _)
  rw [← h3]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hv'.le,
    Real.sq_sqrt (by positivity)]
  refine (h u v hv).trans ?_
  rw [h2]
  refine (mul_le_mul_of_nonneg_left (add_le_add_left
    (div_le_div_of_nonneg_right h4 hv'.le) _) hA.le).trans_eq ?_
  field_simp
  ring

/-- The far-band estimate of §13.4 for the weak realizations. -/
theorem far_modes (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} {D : Set (V d)} {T : Operator Ω}
      {g : Fin n → Field d} {f : Fin m → Field d} {s : Fin n → ℝ} {ν : Fin m → ℝ}
      (hg : ∀ i, ScalarMode Ω D 0 (s i ^ 2) (g i)) (hf : ∀ j, Mode Ω D T (ν j) (f j)),
      (∀ i j, pair Ω (g i).f (g j).f = if i = j then 1 else 0) →
      (∀ i j, pair Ω (f i).f (f j).f = if i = j then 1 else 0) →
      ∀ {R v : ℝ}, 1 ≤ R → R ≤ v → (∀ i, R + v ≤ s i) → (∀ i, s i ≤ R + 2*v) →
      (∀ j, ν j ≤ R^2) →
      traceNorm (Compression.block (fun i => fieldL2 (hg i).1.1)
        (fun j => fieldL2 (hf j).choose.1)) ≤ ‖T‖ * C * Real.sqrt (m:ℝ) *
        Real.sqrt (∑ j, ‖traceY (hf j).choose.1‖ ^ 2) * v ^ (-(3:ℝ) / 2) := by
  obtain ⟨C,hC,h⟩ := reference_trace hΩ
  refine ⟨C,hC,?_⟩
  intro n m D T g f s ν hg hf ho ho' R v hR hv hs hu hν
  have hr : 0 < R := by linarith
  refine (separated_modes hΩ hg hf ho ho' hr (hr.trans_le hv) hs hν).2 C hC.le ?_
  apply h (hR.trans hv) _ hg ho
  intro i
  nlinarith [hs i,hu i]

end Weyl.Upgrade58.NonlocalRobinTraceNorm
