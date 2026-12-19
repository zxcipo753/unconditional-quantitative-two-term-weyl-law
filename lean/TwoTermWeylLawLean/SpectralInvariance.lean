module

public import TwoTermWeylLawLean.SpectralJump

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

def spectralKernel (S : Spectrum d) (F : Finset ℕ) (x y : V d) :=
  ∑ i ∈ F, (S.φ i).f x * conj ((S.φ i).f y)

theorem kernel_change (ho : IsOpen Ω) (hS : BasisFor Ω D σ S) (hR : BasisFor Ω D σ R)
    (c : Cut) (t : ℝ) {x y : V d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    spectralKernel S (finite_below hS c t).toFinset x y =
      spectralKernel R (finite_below hR c t).toFinset x y := by
  let I := (finite_below hS c t).toFinset
  let J := (finite_below hR c t).toFinset
  have h₁ (i) (hi : i ∈ I) : (S.φ i).f x = expansion R J (coeff Ω R (S.φ i)) x := by
    refine mode_expansion ho hR (hS.1 i) J (fun j hj => ?_) hx
    apply (finite_below hR c t).mem_toFinset.mpr
    change c.test (R.μ j) (t^2)
    rw [hj]
    exact (finite_below hS c t).mem_toFinset.mp hi
  have h₂ (j) (hj : j ∈ J) : (R.φ j).f y = expansion S I (coeff Ω S (R.φ j)) y := by
    refine mode_expansion ho hS (hR.1 j) I (fun i hi => ?_) hy
    apply (finite_below hS c t).mem_toFinset.mpr
    change c.test (S.μ i) (t^2)
    rw [hi]
    exact (finite_below hR c t).mem_toFinset.mp hj
  unfold spectralKernel
  trans ∑ i ∈ I, ∑ j ∈ J, coeff Ω R (S.φ i) j * (R.φ j).f x * conj ((S.φ i).f y)
  · apply Finset.sum_congr rfl
    intro i hi
    rw [h₁ i hi,expansion,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h₂ j hj,expansion,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,coeff,coeff,pair_swap]
  ring

theorem diagonal_change (ho : IsOpen Ω) (hS : BasisFor Ω D σ S) (hR : BasisFor Ω D σ R)
    (c : Cut) (t : ℝ) {x : V d} (hx : x ∈ Ω) :
    diagonal S c t x = diagonal R c t x := by
  rw [diagonal_finite c t x (finite_below hS c t),diagonal_finite c t x (finite_below hR c t)]
  apply Complex.ofReal_injective
  simpa only [spectralKernel,Complex.ofReal_sum,Complex.mul_conj,Complex.sq_norm] using
    kernel_change ho hS hR c t hx hx

theorem count_change (ho : IsOpen Ω) (hS : BasisFor Ω D σ S) (hR : BasisFor Ω D σ R)
    (c : Cut) : count S.μ c 1 = count R.μ c 1 := by
  funext t
  rw [← trace_count hS,← trace_count hR]
  exact integral_congr_ae ((ae_restrict_mem ho.measurableSet).mono fun _ hx =>
    diagonal_change ho hS hR c t hx)

/-- The strict projector at t equals the closed projector on an entire
left neighborhood, uniformly in the base point. No ordering is required. -/
theorem below_left (hS : BasisFor Ω D σ S) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, below S .closed s = below S .strict t := by
  have h : ∀ᶠ s in 𝓝 t, ∀ i ∈ below S .strict t, S.μ i < s^2 := by
    apply (eventually_all_finite (finite_below hS _ _)).mpr
    intro i hi
    exact (continuousAt_id.pow 2).eventually (lt_mem_nhds (show S.μ i < t^2 from hi))
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs hh hp
  exact Subset.antisymm (below_subset S _ _ hp hs) (fun i hi => (hh i hi).le)

theorem diagonal_left (hS : BasisFor Ω D σ S) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, diagonal S .closed s = diagonal S .strict t := by
  filter_upwards [below_left hS ht] with s hs
  funext x
  rw [diagonal_finite _ _ _ (finite_below hS .closed s),
    diagonal_finite _ _ _ (finite_below hS .strict t)]
  congr 1
  ext i
  simp only [Set.Finite.mem_toFinset,hs]

end Weyl
