module
public import TwoTermWeylLawLean.R9Ivrii.ProjectedChord
public import TwoTermWeylLawLean.R9Ivrii.AlignedFields

/-! ## The two independent tangent frames of a nontrivial transverse chord -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {L : Type} [Field L] {G H : Graph n} {p r u : V n} {t : R n}

structure RealChord (ι : R n →+* L) (E : Subfield L) (G H : Graph n) (p r : V n) : Prop where
  inj : Function.Injective ι
  real : ∀ x : L, x ^ 2 ≠ -1
  left : ∃ D, G.Derivatives ι E p D
  right : ∃ B, H.Derivatives ι E r B ∧ (G.markField ι E p).toSubfield ≤ stationary B ∧
    ∀ s ∈ H.markField ι E r, (∀ i, B i s = 0) → s ∈ E
  incident : H.Incident r

theorem real_chord (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]
    (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (hh : H.Incident r) (he : r = p + t • u)
    (hp : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hr : constantCoeff (u ⬝ᵥ H.normal r) ≠ 0) (ht : t ≠ 0) :
    RealChord (algebraMap (R n) L) (algebraMap ℝ L).fieldRange G H p r := by
  have hf' : Full r u := he.symm ▸ hf.shift t
  have he' : p = r + (-t) • u := by rw [he,neg_smul,add_neg_cancel_right]
  obtain ⟨D,hD,_⟩ := chord_derivatives L hf' hu hh hg he' hr hp (neg_ne_zero.mpr ht)
  obtain ⟨B,hB,hk⟩ := chord_derivatives L hf hu hg hh he hp hr ht
  exact ⟨IsFractionRing.injective _ _,phase_real n,⟨D,hD⟩,⟨B,hB,hk,fun _ => hB.common hh⟩,hh⟩

variable {ι : R n →+* L} {E : Subfield L} {a b : Axis n}

theorem projection_axes (hn : 1 ≤ n) (G H : Graph n) :
    ∃ a b, a ≠ b ∧ (G.axes none = a ∨ G.axes none = b) ∧
      (H.axes none = a ∨ H.axes none = b) := by
  by_cases h : G.axes none = H.axes none
  · refine ⟨G.axes none,G.axes (some ⟨0,hn⟩),?_,Or.inl rfl,Or.inl h.symm⟩
    simp
  · exact ⟨_,_,h,Or.inl rfl,Or.inr rfl⟩

theorem RealChord.project [CharZero L] {M : Type} [Field M] [CharZero M]
    [Algebra L M] [Algebra.IsSeparable L M] (h : RealChord ι E G H p r)
    (hab : a ≠ b) (hg : G.axes none = a ∨ G.axes none = b)
    (hh : H.axes none = a ∨ H.axes none = b) {z : M} (hz : z ^ 2 = -1) :
    let j := algebraMap L M
    let F := imaginaryBase E j z
    AlgebraicIndependent F (lightFront z a b (fun k => j (ι (r k)))) ∧
    AlgebraicIndependent F (lightFront z a b (fun k => j (ι (p k)))) := by
  obtain ⟨D,hD⟩ := h.left
  obtain ⟨B,hB,_⟩ := h.right
  exact ⟨hB.project hab hh hz h.real,hD.project hab hg hz h.real⟩

theorem RealChord.square_dimension [CharZero L] (h : RealChord ι E G H p r)
    (hs : ChordSquare ι E G H p r) : n ≤ 1 := by
  by_contra! hn
  obtain ⟨a,b,hab,hg,hh⟩ := projection_axes hn.le G H
  let M := AlgebraicClosure L
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : M) (by decide : 0 < 2)
  obtain ⟨hr,hp⟩ := h.project hab hg hh hz
  obtain ⟨N,_,_,f,g,he,hfg⟩ := align hr hp
  obtain ⟨B,hB,hk,hc⟩ := h.right
  exact (not_le.mpr hn) (hs.projected h.inj h.incident hB hk hc (algebraMap L M) hab hz
    f g he hfg).2

end Ivrii.Formal
