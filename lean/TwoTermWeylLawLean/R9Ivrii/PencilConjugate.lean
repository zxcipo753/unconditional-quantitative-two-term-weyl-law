module
public import TwoTermWeylLawLean.R9Ivrii.LineClosure

/-! ## An algebraic conjugate on the same ray cannot be a different free contact -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.LineSystem

variable {n : ℕ} {L : Type} [Field L] [CharZero L]
    {D : Vars n → Derivation ℤ L L} {c : Vars n → L}
    {E K : Subfield L} {T : IntermediateField K L} [FiniteDimensional K T]
    {y : T} {σ : T →ₐ[K] AlgebraicClosure L}

theorem conjugate (h : LineSystem D c E) (hk : DiffClosed D K)
    (ht : Transcendental E (y : L)) (hz : Transcendental E (σ y))
    (hy : ∀ i, pencilOp D (y : L) i y = 0)
    {S : Set L} (hS : ∀ v ∈ S, ∀ i, pencilOp D (y : L) i v = 0)
    (ha : IsAlgebraic (generated E S) (σ y)) :
    σ y = algebraMap L (AlgebraicClosure L) (y : L) := by
  let M := AlgebraicClosure L
  let ι := algebraMap L (AlgebraicClosure L)
  let F := (algebraicClosure E M).toSubfield
  obtain ⟨W,hw,hW⟩ := h.extend
  have hp (i) (v : L) : pencilOp W (ι y) i (ι v) = ι (pencilOp D (y : L) i v) := by
    change W (.inl i) (ι v) - ι y * W (.inr i) (ι v) = ι (D (.inl i) v - (y : L) * D (.inr i) v)
    simp only [ι,hw,map_sub,map_mul]
  have hp' (i) : pencilOp W (ι y) i (ι y) = 0 := by rw [hp,hy,map_zero]
  have hσ (i) : pencilOp W (σ y) i (σ y) = 0 := by
    obtain ⟨a,ha',ha''⟩ := embedding_derivative hk (.inl i) (hw _) σ y
    obtain ⟨b,hb',hb''⟩ := embedding_derivative hk (.inr i) (hw _) σ y
    have he : a = y * b := by
      apply Subtype.ext
      rw [ha',IntermediateField.coe_mul,hb']
      exact sub_eq_zero.mp (hy i)
    change W (.inl i) (σ y) - σ y * W (.inr i) (σ y) = 0
    rw [← ha'',← hb'',he,map_mul,sub_self]
  obtain ⟨i,hi⟩ := h.active ht hy
  have h1 : W (.inr i) (ι y) ≠ 0 := by
    rw [show W (.inr i) (ι y) = _ from hw _ _]
    exact fun hh => hi (ι.injective (hh.trans (map_zero _).symm))
  have h2 : W (.inr i) (σ y) ≠ 0 := by
    obtain ⟨b,hb',hb''⟩ := embedding_derivative hk (.inr i) (hw _) σ y
    rw [← hb'']
    intro he
    have hb := σ.injective (he.trans (map_zero _).symm)
    exact hi (hb'.symm.trans (congrArg Subtype.val hb))
  have ht' : Transcendental E (ι y) := by
    let f := IsScalarTower.toAlgHom E L (AlgebraicClosure L)
    exact fun he => ht ((isAlgebraic_algHom_iff f f.injective).mp he)
  by_contra hn
  have hx := hW.distinct (trans_algebraicClosure ht') (trans_algebraicClosure hz)
    hn hp' hσ h1 h2
  apply hx
  apply enlarge_scalars _ ha
  let P := generated F (stationary (pencilOp W (ι y)) : Set M)
  have hl : generated E S ≤ P.comap ι := by
    apply generated_le
    · intro z ht0
      exact Subfield.mem_comap.mpr
        (le_generated _ _ ((algebraicClosure E M).algebraMap_mem ⟨z,ht0⟩))
    · intro z hz'
      apply Subfield.mem_comap.mpr
      apply generated_mem
      intro j
      rw [hp,hS _ hz',map_zero]
  intro r
  exact Subfield.mem_comap.mp (hl r.2)

end Ivrii.Formal.LineSystem
