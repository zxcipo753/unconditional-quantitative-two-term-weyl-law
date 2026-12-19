module

public import TwoTermWeylLawLean.Upgrade58.InfiniteHeat

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- On the span of the two finite spectral ranges, strong convergence of
the truncated remainder implies trace norm convergence. -/
theorem traceNorm_tendsto_zero {T : ℕ → H →ₗ[ℂ] H}
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 0)) :
    Tendsto (fun n => traceNorm (T n)) atTop (𝓝 0) := by
  let e := stdOrthonormalBasis ℂ H
  have hsum := tendsto_finsetSum (f := fun i n => ‖T n (e i)‖ ^ 2)
    (a := fun _ => ‖(0 : H)‖ ^ 2) Finset.univ (fun i _ => (h (e i)).norm.pow 2)
  have hh : Tendsto (fun n => hsNorm (T n)) atTop (𝓝 0) := by
    simp_rw [hsNorm_eq_sqrt_sum_norm_sq e]
    simpa using hsum.sqrt
  have hu := hh.const_mul (Real.sqrt (Module.finrank ℂ H : ℝ))
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => traceNorm_nonneg _) (fun _ => traceNorm_le_sqrt_finrank_mul_hs _)

omit [FiniteDimensional ℂ H] in
/-- Compressing an ambient strong band expansion to the active space.
The ambient space Y need not be finite dimensional. -/
theorem compress_bands {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (Q : Y →L[ℂ] H) (ι : H →ₗ[ℂ] Y) (hq : ∀ x, Q (ι x) = x)
    (A : H →ₗ[ℂ] H) (F : ℕ → H →ₗ[ℂ] Y) (x : H)
    (hs : HasSum (fun j => F j x) (ι (A x))) :
    HasSum (fun j => (Q.toLinearMap ∘ₗ F j) x) (A x) := by
  have ht := hs.mapL Q
  rw [hq] at ht
  exact ht

/-- Equation (13.4) with infinitely many far bands, after compression to
the sum of the two spectral ranges. Only strong expansion on the perturbed
low modes is required. The constants are independent of their dimension. -/
theorem countable_projector_bound
    {d : ℕ} (hd : 2 ≤ d) {R E : ℝ} (hR : Real.exp 1 ≤ R)
    (hE : 1 / Real.log R ≤ E)
    {P₀ P₁ M : H →ₗ[ℂ] H} (h₀ : IsOrthProj P₀) (h₁ : IsOrthProj P₁)
    {k : ℕ} (N : Fin k → H →ₗ[ℂ] H) (F : ℕ → H →ₗ[ℂ] H)
    (hs : ∀ x, HasSum (fun j => F j (P₁ x))
      (((LinearMap.id : H →ₗ[ℂ] H) - P₀ - M - ∑ i, N i) (P₁ x)))
    {C₀ C₁ C₂ C₃ : ℝ} (hc₂ : 0 ≤ C₂) (hc₃ : 0 ≤ C₃)
    (hrank : |(Module.finrank ℂ (LinearMap.range P₁) : ℝ) -
        (Module.finrank ℂ (LinearMap.range P₀) : ℝ)| ≤ C₀ * R ^ (d - 1) * E)
    (hm : traceNorm (M ∘ₗ P₁) ≤ C₁ * R ^ (d - 1) * E)
    (hn : ∀ j : Fin k, traceNorm (N j ∘ₗ P₁) ≤
        C₂ * Real.sqrt (1 + (2 : ℝ) ^ (j : ℕ) * (1 / Real.log R)) *
          R ^ ((d : ℝ) - 3 / 2) / ((2 : ℝ) ^ (j : ℕ) * (1 / Real.log R)))
    (hf : ∀ j : ℕ, traceNorm (F j ∘ₗ P₁) ≤
        C₃ * R ^ (d : ℝ) * ((2 : ℝ) ^ j * R) ^ (-(3 : ℝ) / 2)) :
    traceNorm (P₁ - P₀) ≤
      (C₀ + 2 * C₁ + 224 * C₂ + 4 * C₃) * R ^ (d - 1) * E := by
  let T := fun n => (LinearMap.id : H →ₗ[ℂ] H) - P₀ - M - (∑ i, N i) - ∑ j ∈ Finset.range n, F j
  have ht : Tendsto (fun n => traceNorm (T n ∘ₗ P₁)) atTop (𝓝 0) := by
    apply traceNorm_tendsto_zero
    intro x
    have h := (hs x).tendsto_sum_nat
    have h' := tendsto_const_nhds (x := ((LinearMap.id : H →ₗ[ℂ] H) - P₀ - M - ∑ i, N i) (P₁ x))
      (f := (atTop : Filter ℕ))
    simpa only [T,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sum_apply,sub_self]
      using h'.sub h
  have hr : 0 < R := (Real.exp_pos _).trans_le hR
  have he : 0 < E := lt_of_lt_of_le
    (one_div_pos.mpr (Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans_le hR))) hE
  let D := fun n => traceNorm (T n ∘ₗ P₁) / (R ^ (d - 1) * E)
  have hd' : Tendsto D atTop (𝓝 0) := by
    simpa [D] using ht.div_const (R ^ (d - 1) * E)
  have hb : Tendsto (fun n => (C₀ + 2 * (C₁ + D n) + 224 * C₂ + 4 * C₃) *
      R ^ (d - 1) * E) atTop (𝓝 ((C₀ + 2 * C₁ + 224 * C₂ + 4 * C₃) *
      R ^ (d - 1) * E)) := by
    simpa using (((((hd'.const_add C₁).const_mul 2).const_add C₀).add_const
      (224*C₂) |>.add_const (4*C₃)).mul_const (R ^ (d-1))).mul_const E
  apply ge_of_tendsto hb
  filter_upwards with n
  apply nonlocal_robin_projector_traceNorm_bound hd hR hE (F_mid := M + T n)
    h₀ h₁ N (fun j : Fin n => F j.val) _ hc₂ hc₃ hrank _ hn (fun j => hf j)
  · ext x
    simp only [T,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun j => F j (P₁ x))]
    abel
  · rw [LinearMap.add_comp]
    apply (traceNorm_add_le _ _).trans
    apply (add_le_add hm le_rfl).trans
    unfold D
    rw [add_mul,add_mul,mul_assoc (_ / _),div_mul_cancel₀ _ (by positivity)]

end Weyl.Upgrade58.NonlocalRobinTraceNorm
