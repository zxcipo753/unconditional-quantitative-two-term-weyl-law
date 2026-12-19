module

public import TwoTermWeylLawLean.Critical

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

/-! The countable reduction for nonflat zeros in the presence of
arbitrary auxiliary variables. At successive stages remove the bad
first-order projections for the previous stage. This allows arbitrary
orders of vanishing and requires no countable selection of functions. -/

variable {X E F : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {π : X → E} {S : Set X} {x : X}

theorem Full.banach (h : Full π S x) {f : E → F}
    (hf : DifferentiableAt ℝ f (π x)) (hz : ∀ᶠ y in 𝓝[S] x, f (π y) = 0) :
    fderiv ℝ f (π x) = 0 := by
  ext1 v
  obtain ⟨g,_,hg⟩ := exists_dual_vector'' ℝ (fderiv ℝ f (π x) v)
  have he := h (g.hasFDerivAt.comp (π x) hf.hasFDerivAt) (by
    filter_upwards [hz] with y hy
    simp [hy])
  have hv : g (fderiv ℝ f (π x) v) = 0 := DFunLike.congr_fun he v
  exact norm_eq_zero.mp (hg.symm.trans hv)

def strata (π : X → E) (S : Set X) : ℕ → Set X
  | 0 => S
  | n+1 => {x ∈ strata π S n | Full π (strata π S n) x}

theorem strata_sub (π : X → E) (S : Set X) (n : ℕ) : strata π S n ⊆ S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact fun _ h => ih h.1

theorem zero_jet (hπ : Continuous π) {n : ℕ} (hx : x ∈ strata π S n)
    {f : E → F} (hf : ContDiffAt ℝ n f (π x)) (hz : ∀ᶠ y in 𝓝[S] x, f (π y) = 0) :
    iteratedFDeriv ℝ n f (π x) = 0 := by
  induction n generalizing x with
  | zero =>
    ext m
    exact hz.self_of_nhdsWithin hx
  | succ n ih =>
    have hh : ∀ᶠ y in 𝓝[strata π S n] x, iteratedFDeriv ℝ n f (π y) = 0 := by
      have hd : ContDiffAt ℝ n f (π x) := hf.of_le (by simp)
      filter_upwards [self_mem_nhdsWithin,hπ.continuousWithinAt.eventually
        (hd.eventually (by simp)),(eventually_eventually_nhdsWithin.mpr hz).filter_mono
          (nhdsWithin_mono x (strata_sub π S n))] with y hy hd' he
      exact ih hy hd' he
    have he := hx.2.banach (hf.differentiableAt_iteratedFDeriv (m := n) (by exact_mod_cast Nat.lt_succ_self n)) hh
    ext m
    rw [iteratedFDeriv_succ_apply_left,he]
    rfl

variable [SecondCountableTopology X] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem strata_exception (μ : Measure E) [μ.IsAddHaarMeasure] (π : X → E) (S : Set X)
    (n : ℕ) : μ (π '' (S \ strata π S n)) = 0 := by
  induction n with
  | zero => simp [strata]
  | succ n ih =>
    let A := strata π S n
    let D := {x ∈ A | ¬ Full π A x}
    have hd : μ (π '' D) = 0 := by
      apply projection_null
      intro x hx hh
      apply hx.2
      intro f df hf hz
      exact hh hf (hz.filter_mono (nhdsWithin_mono x (sep_subset _ _)))
    apply measure_mono_null _ (measure_union_null ih hd)
    rintro _ ⟨x,⟨hx,h₀⟩,rfl⟩
    by_cases ha : x ∈ A
    · exact Or.inr ⟨x,⟨ha,fun h => h₀ ⟨ha,h⟩⟩,rfl⟩
    · exact Or.inl ⟨x,⟨hx,ha⟩,rfl⟩

theorem nonflat_projection (μ : Measure E) [μ.IsAddHaarMeasure] (hπ : Continuous π)
    (h : ∀ x ∈ S, ∃ (f : E → F) (n : ℕ), ContDiffAt ℝ n f (π x) ∧
      (∀ᶠ y in 𝓝[S] x, f (π y) = 0) ∧ iteratedFDeriv ℝ n f (π x) ≠ 0) :
    μ (π '' S) = 0 := by
  refine measure_mono_null (t := ⋃ n, π '' (S \ strata π S n)) ?_
    (measure_iUnion_null (strata_exception μ π S))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨f,n,hf,hz,hn⟩ := h x hx
  exact mem_iUnion.mpr ⟨n,x,⟨hx,fun hs => hn (zero_jet hπ hs hf hz)⟩,rfl⟩

end Variation
end Weyl
