module
public import TwoTermWeylLawLean.R9Ivrii.PreimageBound

/-! ## Distinct conjugate heights force finite transcendence degree of the incidence -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n} {e : Axes n}
    {c : Vars n → R n} {W : Vars n → Weights n}
    {L : Type} [Field L] [CharZero L] {ι : R n →+* L}
    {E K : Subfield L} {D : Vars n → Derivation ℤ L L}
    {T : IntermediateField K L} [FiniteDimensional K T]

theorem conjugate_rank (inj : Function.Injective ι) (hu : u ⬝ᵥ u = 1) (hg : G.Incident p)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (he : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hW : TotalFrame W) (hD : ∀ i f, D i (ι f) = ι (vary (W i) f))
    (hd : ∀ i j, D i (ι (c j)) = (Pi.single i 1 : Vars n → L) j)
    (hE : DiffClosed D E) (hK : DiffClosed D K) (hle : E ≤ K)
    (hm : ∀ i, ι (c i) ∈ E) {y : T} (hy : (y : L) = ι (p (e none)))
    (σ : T →ₐ[K] AlgebraicClosure L) (hne : σ y ≠ algebraMap L (AlgebraicClosure L) (y : L)) :
    let B := (G.markField ι E p).toSubfield
    B ≤ T.toSubfield → (∀ x ∈ K, IsAlgebraic B x) → IsAlgebraic B (σ y) →
    ∃ U : Set L, U.Finite ∧ U ⊆ B ∧ ∀ z ∈ B, IsAlgebraic (generated E U) z := by
  intro B hbt hbk hz
  let S := range (ι ∘ p) ∪ range (ι ∘ G.jet p)
  obtain ⟨hp,hj⟩ := pencilOp_fixes inj hg ht he ha hD hd
  have hyS : (y : L) ∈ S := Or.inl ⟨e none,hy.symm⟩
  have hs : ∀ t ∈ S, ∀ i, pencilOp D (y : L) i t = 0 := by
    rw [hy]
    rintro _ (⟨j,rfl⟩|⟨is,rfl⟩)
    · exact hp j
    · exact hj is
  obtain ⟨U,hf,hus,huy,hz',hstable⟩ := finite_pencil_base hE hyS hs hz
  let H := generated E U
  let F := preimageField H σ
  have hef : E ≤ F := preimage_base hle (le_generated _ _)
  have hfp : CoordsIn ι F p := by
    have hf0 : ι (p (e none)) ∈ F := hy ▸ (preimage_iff.mpr hz' : (y : L) ∈ F)
    intro j
    obtain ⟨(_|i),rfl⟩ := e.surjective j
    · exact hf0
    · rw [(ha i).2,map_add,map_mul]
      exact F.add_mem (hef (hm _)) (F.mul_mem (hef (hm _)) hf0)
  have hδ : ∀ x ∈ F, (∀ j, pencilOp D (ι (p (e none))) j x = 0) → ∀ i, D i x ∈ F := by
    rw [← hy]
    exact fun _ hx hx' => pencil_preimage_derivative hK hstable huy hz' hne hx hx'
  have hfj := stationary_jet_recovery (p := p) ⟨e,c,he,ha,hc⟩ hu hg ht hW hD hδ hp hj hfp
  have hbf : B ≤ F := by
    apply generated_le hef
    rintro _ (⟨j,rfl⟩|⟨is,rfl⟩)
    · exact hfp _
    · exact hfj _
  exact ⟨U,hf,fun _ h => generated_mem E (hus h),preimage_bound hbt hbk hbf⟩

end Ivrii.Formal
