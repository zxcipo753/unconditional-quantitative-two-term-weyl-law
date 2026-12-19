module
public import TwoTermWeylLawLean.Upgrade58.DefectRank
public import TwoTermWeylLawLean.Upgrade58.BandGap
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Module

variable {H X Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {J : H →L[ℂ] X} {u v : ℕ → H}

variable {s : ℕ → ℝ} {r N C δ : ℝ} {Q : H →L[ℂ] Y}

theorem mass_outside {x w p : H} (he : w+p = x)
    (hn : 0 ≤ N) (ht : ‖Q w‖^2 ≤ C * ‖w‖ * ‖J w‖)
    (hgap : δ + (2*N*C)*‖w‖*‖J w‖ ≤ N*‖Q x‖^2) :
    δ ≤ 2*N*‖Q p‖^2 := by
  refine absorb_band hn (norm_nonneg (Q x)) (norm_nonneg (Q p)) (norm_nonneg (Q w)) ?_ hgap ?_
  · rw [← he,add_comm,map_add]; exact norm_add_le _ _
  · linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*N by positivity)]

theorem upper_band_deficit [CompleteSpace X]
    (h : Decomposition J (ContinuousLinearMap.id ℂ H) (fun i => s i + 1) u)
    (tr : ∀ x, ‖Q x‖^2 ≤ C * ‖x‖ * ‖J x‖) (hc : 0 ≤ C) (hn : 0 ≤ N)
    (hr : 1 ≤ r) (F : Finset ℕ)
    (hf : ∀ i, r^2 ≤ s i → s i < (r+(2*N*C+1))^2 → i ∈ F)
    {x : H} (hx : ‖J x‖ = 1) (ho : ∀ i, s i < r^2 → ⟪J (u i),J x⟫ = 0)
    (he : δ + ‖x‖^2 - (r^2+1) ≤ N*‖Q x‖^2) :
    δ ≤ 2*N*‖Q (truncation J u F x)‖^2 := by
  let p := truncation J u F x
  let w := x-p
  obtain ⟨h₁,h₂,hz⟩ := cut_band h F x
  have hp (y : H) : 0 ≤ ⟪y,ContinuousLinearMap.id ℂ H y⟫.re :=
    by simp only [ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow]; exact sq_nonneg _
  have lower (y : H) (b : ℝ) (hy : ∀ i, s i < b → ⟪J (u i),J y⟫ = 0) :
      (b+1)*‖J y‖^2 ≤ ‖y‖^2 := by
    have hl := high_trial h hp (fun _ _ => rfl) (E := b+1) (x := y)
      (fun i hi => hy i (lt_of_add_lt_add_right hi))
    rw [ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at hl
    exact hl
  have hw := lower w ((r+(2*N*C+1))^2) fun i hi => by
    rcases lt_or_ge (s i) (r^2) with hl|hl
    · exact hz i (Or.inr (ho i hl))
    exact hz i (Or.inl (hf i hl hi))
  have hp' := lower p (r^2) fun i hi => by
    have hh := hz i (Or.inr (ho i hi))
    rw [map_sub,inner_sub_right,ho i hi,zero_sub,neg_eq_zero] at hh
    exact hh
  have hg := above_gap hr (norm_nonneg _) (norm_nonneg _) (by positivity) hw
  apply mass_outside (w := w) (sub_add_cancel _ _) hn (tr w)
  rw [hx,one_pow] at h₂
  change 1 = ‖J w‖^2 + ‖J p‖^2 at h₂
  change ‖x‖^2 = ‖w‖^2 + ‖p‖^2 at h₁
  linarith [congrArg (fun t => (r^2+1)*t) h₂]

theorem lower_band_deficit
    (h : Decomposition J (ContinuousLinearMap.id ℂ H) (fun i => s i + 1) u)
    (tr : ∀ x, ‖Q x‖^2 ≤ C * ‖x‖ * ‖J x‖) (hc : 0 ≤ C) (hn : 0 ≤ N)
    (hr : 2*N*C+1 ≤ r) {I F : Finset ℕ} (hf : F ⊆ I)
    (hi : ∀ i ∈ I, s i ≤ r^2) (hl : ∀ i ∈ I, i ∉ F → s i ≤ (r-(2*N*C+1))^2)
    {x : H} (hx : ‖J x‖ = 1) (ho : x = truncation J u I x)
    (he : δ + (r^2+1) - ‖x‖^2 ≤ N*‖Q x‖^2) :
    δ ≤ 2*N*‖Q (truncation J u F x)‖^2 := by
  let p := truncation J u F x
  let w := x-p
  obtain ⟨h₁,h₂,_⟩ := cut_band h F x
  have upper (A : Finset ℕ) (b : ℝ) (ha : ∀ i ∈ A, s i ≤ b) :
      ‖truncation J u A x‖^2 ≤ (b+1)*‖J (truncation J u A x)‖^2 := by
    have hh := low_trial h (I := A) (E := b+1) (y := x)
      (fun i hi => add_le_add_left (ha i hi) _) rfl
    rw [ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at hh
    exact hh
  have hw : truncation J u (I \ F) x = w := by
    change truncation J u (I \ F) x = x - truncation J u F x
    rw [eq_sub_iff_add_eq]
    exact (Finset.sum_sdiff hf).trans ho.symm
  have hw' := upper (I \ F) ((r-(2*N*C+1))^2) fun i h =>
    hl i (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2
  rw [hw] at hw'
  have hp : ‖p‖^2 ≤ (r^2+1)*‖J p‖^2 := upper F _ fun i h => hi i (hf h)
  have hg := below_gap hr (norm_nonneg _) (norm_nonneg _) (by positivity) hw'
  apply mass_outside (w := w) (sub_add_cancel _ _) hn (tr w)
  rw [hx,one_pow] at h₂
  change 1 = ‖J w‖^2 + ‖J p‖^2 at h₂
  change ‖x‖^2 = ‖w‖^2 + ‖p‖^2 at h₁
  linarith [congrArg (fun t => (r^2+1)*t) h₂]

end Weyl.Upgrade58.NonlocalRobinTraceNorm
