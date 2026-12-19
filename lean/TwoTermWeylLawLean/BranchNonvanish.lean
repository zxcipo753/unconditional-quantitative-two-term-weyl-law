module

public import TwoTermWeylLawLean.BranchTrial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d q n : ℕ} {U : ℝ} {T : Branch d}

theorem iteratedFDeriv_comp_affine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Lines d →L[ℝ] Input d) (z : Input d) (j : ℕ) :
    ∀ {g : Input d → F} {s : Lines d}, ContDiffAt ℝ (j : ℕ) g (z + L s) →
      ∀ v : Fin j → Lines d,
        iteratedFDeriv ℝ j (fun t => g (z + L t)) s v =
          iteratedFDeriv ℝ j g (z + L s) (fun i => L (v i)) := by
  induction j with
  | zero =>
    intro g s _ v
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro g s hg v
    have hc : ContinuousAt (fun t => z + L t) s :=
      continuousAt_const.add L.continuous.continuousAt
    have hev_g : ∀ᶠ w in 𝓝 (z + L s), ContDiffAt ℝ (j : ℕ) g w :=
      (hg.eventually (by simp)).mono fun w hw => hw.of_le (by exact_mod_cast Nat.le_succ j)
    have hev : (fun t => iteratedFDeriv ℝ j (fun u => g (z + L u)) t) =ᶠ[𝓝 s]
        fun t => (iteratedFDeriv ℝ j g (z + L t)).compContinuousLinearMap (fun _ => L) := by
      refine (hc.eventually hev_g).mono fun t ht => ?_
      ext u
      exact ih ht u
    let compL : (Input d [×j]→L[ℝ] F) →L[ℝ] (Lines d [×j]→L[ℝ] F) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => L)
    have hdiff_j : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) (z + L s) :=
      hg.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
    have hhas : HasFDerivAt
        (fun t => (iteratedFDeriv ℝ j g (z + L t)).compContinuousLinearMap (fun _ => L))
        (compL.comp ((fderiv ℝ (iteratedFDeriv ℝ j g) (z + L s)).comp L)) s := by
      have h1 : HasFDerivAt (fun t => z + L t) L s := L.hasFDerivAt.const_add z
      exact compL.hasFDerivAt.comp s (hdiff_j.hasFDerivAt.comp s h1)
    rw [iteratedFDeriv_succ_apply_left,iteratedFDeriv_succ_apply_left,
      hev.fderiv_eq,hhas.fderiv]
    rfl

theorem iteratedFDeriv_comp_branchSlice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Input d → F} (hg : ContDiffAt ℝ ∞ g T.z) (j : ℕ) (x : Lines d) :
    iteratedFDeriv ℝ j (fun s => g (branchSlice T s)) 0 (fun _ => x) =
      iteratedFDeriv ℝ j g T.z (fun _ => plane d x) := by
  have hg' : ContDiffAt ℝ (j : ℕ) g (T.z + plane d 0) := by
    simpa using hg.of_le (m := (j : ℕ)) (by simp)
  simpa [branchSlice] using iteratedFDeriv_comp_affine (plane d) T.z j hg' (fun _ => x)

theorem defect_zero_of_coords {p : Phase d} (h : ∀ i : Fin d, p.1 i = 0 ∧ p.2 i = 0) :
    p = 0 := by
  refine Prod.ext ?_ ?_
  · ext i; exact (h i).1
  · ext i; exact (h i).2

theorem branchSlice_defect_flat (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hB : box T q n U)
    (hz : ∀ j ≤ n, ∀ v, grid d n v → ∀ i : Fin d,
      let D := iteratedFDeriv ℝ j (T.defect q) T.z (fun _ => ‖v‖⁻¹ • v)
      D.1 i = 0 ∧ D.2 i = 0) :
    same n (fun s => T.defect q (branchSlice T s)) (fun _ => (0,0)) := by
  have hdef : ContDiffAt ℝ ∞ (T.defect q) T.z := hB.defect_smooth (by omega) hq
  have hF : ContDiffAt ℝ ∞ (fun s => T.defect q (branchSlice T s)) 0 :=
    comp_branchSlice_smooth hdef
  have h0 : T.defect q (branchSlice T 0) = 0 := by
    rw [branchSlice_zero]
    obtain ⟨v₀,hv₀⟩ := grid_nonempty hd hn
    apply defect_zero_of_coords
    intro i
    have h := hz 0 (Nat.zero_le n) v₀ hv₀ i
    simpa [iteratedFDeriv_zero_apply] using h
  refine ⟨h0,?_⟩
  intro j hj
  have hzero : iteratedFDeriv ℝ j (fun s => T.defect q (branchSlice T s)) 0 = 0 := by
    apply symmetric_grid _ hj (fun σ v => smooth_permute (hF.of_le (by simp)) σ v)
    intro x hx
    rw [iteratedFDeriv_comp_branchSlice hdef j x]
    cases j with
    | zero =>
      rw [iteratedFDeriv_zero_apply]
      simpa [branchSlice_zero] using h0
    | succ m =>
      by_cases hx0 : x = 0
      · subst hx0
        rw [map_zero]
        exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (m+1)) rfl
      · have hv : grid d n (plane d x) := plane_grid hx hx0
        have hvn : ‖plane d x‖ ≠ 0 := norm_ne_zero_iff.mpr hv.1
        have hD : iteratedFDeriv ℝ (m+1) (T.defect q) T.z (fun _ => ‖plane d x‖⁻¹ • plane d x) =
            0 := defect_zero_of_coords (hz (m+1) hj (plane d x) hv)
        have hsc : (fun _ : Fin (m+1) => plane d x) =
            fun _ => ‖plane d x‖ • (‖plane d x‖⁻¹ • plane d x) := by
          funext _
          rw [smul_smul,mul_inv_cancel₀ hvn,one_smul]
        rw [hsc,ContinuousMultilinearMap.map_smul_univ,hD,smul_zero]
  rw [hzero]
  by_cases hj0 : j = 0
  · subst j
    apply ContinuousMultilinearMap.ext
    intro v
    simp [iteratedFDeriv_zero_apply]
    rfl
  · rw [iteratedFDeriv_const_of_ne hj0]
    rfl

/-- If the polynomial test at order n is infeasible, then at every box
configuration with positive closing length some grid directional derivative
of the defect of order at most n is nonzero. -/
theorem box_nonvanish (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n) (hU : 0 < U)
    (hfail : ¬ feasible d q n) (hB : box T q n U) (hclose : U⁻¹ ≤ T.closing q T.z) :
    ∃ j ≤ n, ∃ v, grid d n v ∧ ∃ i : Fin d,
      let D := iteratedFDeriv ℝ j (T.defect q) T.z (fun _ => ‖v‖⁻¹ • v)
      D.1 i ≠ 0 ∨ D.2 i ≠ 0 := by
  by_contra! h
  have hz : ∀ j ≤ n, ∀ v, grid d n v → ∀ i : Fin d,
      let D := iteratedFDeriv ℝ j (T.defect q) T.z (fun _ => ‖v‖⁻¹ • v)
      D.1 i = 0 ∧ D.2 i = 0 := fun j hj v hv i => by
    have hi := h j hj v hv i
    exact ⟨not_not.mp fun h1 => hi (Or.inl h1),not_not.mp fun h2 => hi (Or.inr h2)⟩
  have hflat : same n (fun s => T.defect q (branchSlice T s)) (fun _ => (0,0)) :=
    branchSlice_defect_flat hd hq hn hB hz
  exact hfail (branchTrial_feasible hd hq hn hU hB hclose hflat)

end Jet
end Weyl
