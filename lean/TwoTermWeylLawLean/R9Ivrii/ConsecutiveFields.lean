module
public import TwoTermWeylLawLean.R9Ivrii.ChordDerivatives

/-! ## Consecutive distinct contacts have independent individual fields (§2.1) -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p r u : V n} {G H : Graph n} {t : R n}
    (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem chord_disjoint (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (hh : H.Incident r) (he : r = p + t • u)
    (hp : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hr : constantCoeff (u ⬝ᵥ H.normal r) ≠ 0) (ht : t ≠ 0) :
    let ι := algebraMap (R n) L
    let K := (algebraMap ℝ L).fieldRange
    (G.markField ι K p).LinearDisjoint (H.markField ι K r) := by
  intro ι K
  obtain ⟨D,hH,hG⟩ := chord_derivatives L hf hu hg hh he hp hr ht
  let A := G.markField ι K p
  let B := H.markField ι K r
  let b := Module.Basis.ofVectorSpace K A
  apply IntermediateField.LinearDisjoint.of_basis_left b
  have hi := b.linearIndependent.map' A.val.toLinearMap (LinearMap.ker_eq_bot.mpr A.val.injective)
  exact independent_constants hi (hH.closed hh) (fun i => hG (b i).2)
    (fun _ hx => hH.common hh hx)

variable {q i : ℕ} {P : Path n}

theorem consecutive_disjoint (h : Valid q P) (hi : i+1 < q) (ht : P.travel (i+1) ≠ 0) :
    let ι := algebraMap (R n) L
    let K := (algebraMap ℝ L).fieldRange
    let A := (P.graph i).markField ι K (P.p (i+1))
    let B := (P.graph (i+1)).markField ι K (P.p (i+1+1))
    A.LinearDisjoint B ∧ Function.Injective (A.toSubalgebra.mulMap B.toSubalgebra) := by
  intro ι K A B
  have hi' := Nat.lt_trans (Nat.lt_succ_self i) hi
  have hn := eq_neg_of_add_eq_zero_right
    (reflection_pair (normal_sq_ne h hi') (h.reflection i hi'))
  have hp : constantCoeff (P.u (i+1) ⬝ᵥ (P.graph i).normal (P.p (i+1))) ≠ 0 := by
    rw [hn,map_neg]
    exact neg_ne_zero.mpr (h.transverse i hi')
  have hd : A.LinearDisjoint B :=
    chord_disjoint L (h.full_at (i+1) hi.le) (h.unit _ hi.le)
      (h.incidence i hi') (h.incidence _ hi) (h.line _ hi) hp (h.transverse _ hi) ht
  exact ⟨hd,Subalgebra.linearDisjoint_iff_injective.mp
    (IntermediateField.linearDisjoint_iff'.mp hd)⟩

end Ivrii.Formal
