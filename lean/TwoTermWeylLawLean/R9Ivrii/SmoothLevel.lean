module
public import TwoTermWeylLawLean.R9Ivrii.Submersion
public import TwoTermWeylLawLean.R9Ivrii.RegularMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! ## Smooth coordinates on a regular level

The parametrization and the ambient map supplying its inverse are
smooth on neighborhoods. Smoothness at a single point would not
suffice for a patch in the statement of Theorem A. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Ivrii

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x : X}

theorem smooth_local_inverse {G : X → X}
    (hd : HasStrictFDerivAt G (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) x)
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y) :
    ∃ H : X → X, (∀ᶠ y in 𝓝 x, H (G y) = y) ∧
      ∀ᶠ u in 𝓝 (G x), G (H u) = u ∧ ContDiffAt ℝ ∞ H u := by
  let e := hd.toOpenPartialHomeomorph G
  have hx : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have ht : G x ∈ e.target := e.map_source hx
  have hle : ∀ᶠ y in 𝓝 x, e.symm (G y) = y :=
    (e.open_source.eventually_mem hx).mono fun y hy => e.left_inv hy
  have hi : (fderiv ℝ G x).IsInvertible := ⟨_,hd.hasFDerivAt.fderiv.symm⟩
  have hv := (hs.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.eventually
    hi.eventually_nhds
  have hH : Tendsto e.symm (𝓝 (G x)) (𝓝 x) := by
    simpa only [hle.self_of_nhds] using (e.symm.continuousAt ht).tendsto
  refine ⟨e.symm, hle, ?_⟩
  filter_upwards [e.open_target.mem_nhds ht,hH.eventually hs,hH.eventually hv] with u hu hc hu'
  obtain ⟨A,hA⟩ := hu'
  refine ⟨e.right_inv hu,e.contDiffAt_symm (f₀' := A) hu ?_ hc⟩
  rw [hA]
  exact (hc.differentiableAt (by simp)).hasFDerivAt

theorem smooth_straighten {f : X → Y} {D : X →L[ℝ] Y} (hf : HasStrictFDerivAt f D x)
    (hs : Function.Surjective D) (hc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ G H : X → X, (∀ y, D (G y) = f y - f x) ∧
      (∀ᶠ y in 𝓝 x, H (G y) = y ∧ ContDiffAt ℝ ∞ G y) ∧
      ∀ᶠ u in 𝓝 (G x), G (H u) = u ∧ ContDiffAt ℝ ∞ H u := by
  obtain ⟨R,hR⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  let G : X → X := fun y => y + R (f y - f x - D y)
  have hg : HasStrictFDerivAt G (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) x := by
    have h0 : HasStrictFDerivAt (fun y => f y - f x - D y) (0 : X →L[ℝ] Y) x := by
      simpa only [sub_self, Pi.sub_def] using! (hf.sub_const (f x)).sub D.hasStrictFDerivAt
    simpa [G, Pi.add_def, Function.comp_def] using!
      (hasStrictFDerivAt_id (𝕜 := ℝ) x).add (R.hasStrictFDerivAt.comp x h0)
  have hgs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y := by
    filter_upwards [hc] with y hy
    exact contDiffAt_id.add (R.contDiff.contDiffAt.comp y
      ((hy.sub contDiffAt_const).sub D.contDiff.contDiffAt))
  obtain ⟨H,hH,hi⟩ := smooth_local_inverse hg hgs
  refine ⟨G,H,fun y => ?_,hH.and hgs,hi⟩
  unfold G
  rw [map_add,hR,add_sub_cancel]

omit [FiniteDimensional ℝ X] in
def SmoothPatch {k : ℕ} (U : Set (E k)) (p : E k → X) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ p U ∧
  ∃ a : X → E k, LeftInvOn a p U ∧ ∀ u ∈ U, ∃ W ∈ 𝓝 (p u), ContDiffOn ℝ ∞ a W

omit [FiniteDimensional ℝ X] in
theorem patch_of_germs {k : ℕ} {p : E k → X} {a : X → E k} {M : Set X}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y ∧ (y ∈ M → p (a y) = y))
    (hp : ∀ᶠ u in 𝓝 (a x), ContDiffAt ℝ ∞ p u ∧ p u ∈ M ∧ a (p u) = u) :
    ∃ U : Set (E k), ∃ V : Set X, SmoothPatch U p ∧ IsOpen V ∧ x ∈ V ∧ p '' U = M ∩ V := by
  let W := interior {u | ContDiffAt ℝ ∞ p u ∧ p u ∈ M ∧ a (p u) = u}
  have hw : a x ∈ W := mem_interior_iff_mem_nhds.mpr hp
  obtain ⟨V,hv,hvo,hxv⟩ := mem_nhds_iff.mp (h.and
    (h.self_of_nhds.1.continuousAt.eventually (isOpen_interior.eventually_mem hw)))
  let U := W ∩ p ⁻¹' V
  have hu (u : E k) (huw : u ∈ W) :
      ContDiffAt ℝ ∞ p u ∧ p u ∈ M ∧ a (p u) = u := by
    have hm := interior_subset (s := {v | ContDiffAt ℝ ∞ p v ∧ p v ∈ M ∧ a (p v) = v}) huw
    exact hm
  have hopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨huw,huv⟩
    exact inter_mem (isOpen_interior.mem_nhds huw)
      ((hu u huw).1.continuousAt.preimage_mem_nhds (hvo.mem_nhds huv))
  refine ⟨U,V,⟨hopen,fun u h' => (hu u h'.1).1.contDiffWithinAt,
    a,fun u h' => (hu u h'.1).2.2,fun u h' => ⟨V,hvo.mem_nhds h'.2,
      fun y hy => (hv hy).1.1.contDiffWithinAt⟩⟩,hvo,hxv,?_⟩
  ext y
  constructor
  · rintro ⟨u,hu',rfl⟩
    exact ⟨(hu u hu'.1).2.1,hu'.2⟩
  · rintro ⟨hym,hyv⟩
    have he := (hv hyv).1.2 hym
    exact ⟨a y,⟨(hv hyv).2,show p (a y) ∈ V from he.symm ▸ hyv⟩,he⟩

end Ivrii
