module
public import TwoTermWeylLawLean.R9Ivrii.IndividualConstants

/-! ## A frame differentiating one contact while fixing the other -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p r u : V n} {G H : Graph n} {t : R n}
    (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem chord_derivatives (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (hh : H.Incident r) (he : r = p + t • u)
    (hp : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hr : constantCoeff (u ⬝ᵥ H.normal r) ≠ 0) (ht : t ≠ 0) :
    let ι := algebraMap (R n) L
    let K := (algebraMap ℝ L).fieldRange
    ∃ D : Fin n → Derivation ℤ L L, H.Derivatives ι K r D ∧
      (G.markField ι K p).toSubfield ≤ stationary D := by
  intro ι K
  let _ : IsDomain (R n) := NoZeroDivisors.to_isDomain _
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hn : ι t ≠ 0 := fun h => ht (hinj (h.trans (map_zero ι).symm))
  choose W hw hv using chord_basis hf hu hg hh he hp hr
  choose δ hd using fun i => fraction_variation L (vary (W i))
  let D := fun i => (ι t)⁻¹ • δ i
  have hD (i) (f : R n) : D i (ι f) = (ι t)⁻¹ * ι (vary (W i) f) := by
    change (ι t)⁻¹ * δ i (ι f) = _
    rw [hd]
  have hk : K ≤ stationary D := by
    intro z hz i
    obtain ⟨x,rfl⟩ := RingHom.mem_fieldRange.mp hz
    rw [← phase_constants n L,hD,vary_const,map_zero,mul_zero]
  have hhor (i j) : D i (ι (r (H.axes (some j)))) = (Pi.single i 1 : Fin n → L) j := by
    rw [hD,hv,map_mul,inv_mul_cancel_left₀ hn]
    simp [Pi.single_apply,apply_ite ι]
  refine ⟨D,⟨hk,hhor,?_⟩,?_⟩
  · intro i is
    rw [hD,Graph.vary_jet hh,map_sum,Finset.mul_sum]
    simp_rw [map_mul,← mul_assoc,← hD,hhor]
    simp [Pi.single_apply]
  · apply generated_le hk
    rintro _ (⟨k,rfl⟩|⟨is,rfl⟩) i
    · rw [Function.comp_apply,hD,show vary (W i) (p k) = 0 from congrFun (hw i) k,
        map_zero,mul_zero]
    · rw [Function.comp_apply,hD,variation_jet_zero hg (hw i),map_zero,mul_zero]

end Ivrii.Formal
