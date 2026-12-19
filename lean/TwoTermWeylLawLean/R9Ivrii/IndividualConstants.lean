module
public import TwoTermWeylLawLean.R9Ivrii.IndividualDerivatives

/-! ## Common constants in a single mirror field -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p : V n} {G : Graph n} {L : Type} [Field L] [Algebra (R n) L]
    [IsFractionRing (R n) L] [Algebra ℝ L] [IsScalarTower ℝ (R n) L]
    {D : Fin n → Derivation ℤ L L}

theorem Graph.Derivatives.common (hg : G.Incident p)
    (h : G.Derivatives (algebraMap (R n) L) (algebraMap ℝ L).fieldRange p D)
    {x : L} (hx : x ∈ G.markField (algebraMap (R n) L) (algebraMap ℝ L).fieldRange p)
    (hz : ∀ i, D i x = 0) : x ∈ (algebraMap ℝ L).fieldRange := by
  let W := fun i : Vars n => (Pi.single i 1 : Weights n)
  have hw : TotalFrame W := by
    intro w
    refine ⟨w,fun f => ?_⟩
    simp [W,vary_apply,Pi.single_apply]
  let _ : IsDomain (R n) := NoZeroDivisors.to_isDomain _
  choose δ hd using fun i => fraction_variation L (vary (W i))
  have h0 : x ∈ stationary δ := by
    intro i
    have hk : ∀ z ∈ (algebraMap ℝ L).fieldRange, δ i z = 0 := by
      intro z hm
      obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hm
      rw [← phase_constants n L,hd,vary_const,map_zero]
    rw [h.chain hg (hd i) hk hx]
    simp [hz]
  obtain ⟨r,hr⟩ := frame_constants hw hd h0
  rw [phase_constants] at hr
  exact RingHom.mem_fieldRange.mpr ⟨r,hr.symm⟩

end Ivrii.Formal
