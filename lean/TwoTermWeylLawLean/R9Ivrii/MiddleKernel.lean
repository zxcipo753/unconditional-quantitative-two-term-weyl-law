module
public import TwoTermWeylLawLean.R9Ivrii.MiddleMark

/-! ## A two-sided kernel criterion with one unrestricted reflection -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q k l : ℕ} {P : Path n} {g : Motion n} {L : Type} [Field L] [Algebra ℝ L]
    {e : Axes n} {c : Vars n → R n} {F : Subfield L}

theorem formal_middle_kernel (hn : 1 ≤ n) (h : Valid q P)
    (hi : IdentityOnLines q P g) (hk : k+1+l = q)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (hc : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (ha : AlgebraicIndependent ℝ c) (m : Supports φ.toRingHom F P k)
    (m' : Supports φ.toRingHom F (P.back q) l)
    (hb : KernelBound (φ ∘ c) (lineField ℝ φ.toRingHom c).toSubfield F) :
    action q P g = 0 := by
  have hu := fun i => (hc i).1
  have hx : scale φ.toRingHom (P.u 0) e ≠ 0 :=
    left_ne_zero_of_mul ((scale_components (ι := φ.toRingHom) inj he hu).1.trans_ne one_ne_zero)
  have hs := scale_rational_direction (K := ℝ) (ι := φ.toRingHom) inj he hu
  apply formal_real_kernel hn h hi φ inj he hu ha _ hb
  apply Supports.middle hn h hi hk m m' inj hx (fun j => hb.1 (hs j))
  apply initial_anchor he hc
  intro i
  exact hb.1 (IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i))

theorem formal_planes_except_one (hn : 1 ≤ n) (h : Valid q P)
    (hi : IdentityOnLines q P g) (hk : k < q)
    (hp : ∀ i < q, i ≠ k → ∀ j, ∃ r : ℝ, (P.graph i).normal (P.p (i+1)) j = C r) :
    action q P g = 0 := by
  let L := FractionRing (R n)
  let φ : R n →ₐ[ℝ] L := IsScalarTower.toAlgHom ℝ (R n) L
  have inj : Function.Injective φ := IsFractionRing.injective (R n) L
  obtain ⟨e,c,he,hc,ha⟩ := h.full.independent
  let F := (lineField ℝ φ.toRingHom c).toSubfield
  have hreal (r : ℝ) : φ.toRingHom (C r) ∈ F := by
    change φ (C r) ∈ lineField ℝ φ.toRingHom c
    rw [c_eq_algebraMap,φ.commutes]
    exact (lineField ℝ φ.toRingHom c).algebraMap_mem _
  have hf : FixedNormals P k := fun i h' => hp i (by omega) (by omega)
  have hb : FixedNormals (P.back q) (q-(k+1)) := by
    intro i hi'
    rw [P.back_contact (show i < q by omega)]
    exact hp (q-(i+1)) (by omega) (by omega)
  exact formal_middle_kernel hn h hi (by omega : k+1+(q-(k+1)) = q) φ inj he hc ha
    (hf.supports (h.prefix hk.le) hreal) (hb.supports (h.back.prefix (by omega)) hreal)
    (KernelBound.of_preserves _ (PreservesSquares.refl F))

end Ivrii.Formal
