module
public import TwoTermWeylLawLean.R9Ivrii.ChordMotion

/-! ## Total derivatives of an individual mirror field (§2.1) -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {L : Type} [Field L] {ι : R n →+* L} {K : Subfield L} {p : V n}
    {G : Graph n} {D : Fin n → Derivation ℤ L L}

structure Graph.Derivatives (G : Graph n) (ι : R n →+* L) (K : Subfield L)
    (p : V n) (D : Fin n → Derivation ℤ L L) : Prop where
  constants : K ≤ stationary D
  horizontal : ∀ i j, D i (ι (p (G.axes (some j)))) = (Pi.single i 1 : Fin n → L) j
  jets : ∀ i is, D i (ι (G.jet p is)) = ι (G.jet p (i :: is))

theorem Graph.height_eq (hg : G.Incident p) : p (G.axes none) = G.jet p [] := hg.2

theorem Graph.jet_mem (G : Graph n) (ι : R n →+* L) (K : Subfield L) (p : V n)
    (is : List (Fin n)) : ι (G.jet p is) ∈ G.markField ι K p :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨is,rfl⟩)

theorem Graph.Derivatives.closed (h : G.Derivatives ι K p D) (hg : G.Incident p) :
    DiffClosed D (G.markField ι K p).toSubfield := by
  let E := G.markField ι K p
  apply diffClosed_adjoin
  · intro i c
    change D i (c : L) ∈ E
    rw [h.constants c.2 i]
    exact E.zero_mem
  rintro i _ (⟨k,rfl⟩|⟨is,rfl⟩)
  · obtain ⟨j,rfl⟩ := G.axes.surjective k
    rw [Function.comp_apply]
    cases j with
    | none => rw [Graph.height_eq hg,h.jets]; exact G.jet_mem _ _ _ _
    | some j =>
      rw [h.horizontal,Pi.single_apply]
      split
      · exact E.one_mem
      · exact E.zero_mem
  · rw [Function.comp_apply,h.jets]
    exact G.jet_mem _ _ _ _

theorem Graph.Derivatives.chain (h : G.Derivatives ι K p D) (hg : G.Incident p)
    {w : Weights n} {δ : Derivation ℤ L L} (hd : ∀ f, δ (ι f) = ι (vary w f))
    (hk : ∀ z ∈ K, δ z = 0) {x : L} (hx : x ∈ G.markField ι K p) :
    δ x = ∑ i, δ (ι (p (G.axes (some i)))) * D i x := by
  let B : Fin n → L := fun i => δ (ι (p (G.axes (some i))))
  let A : Derivation ℤ L L := ∑ i, B i • D i
  have he (t : L) : A t = ∑ i, B i * D i t := by
    change (A : L →ₗ[ℤ] L) t = _
    unfold A
    rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply]
    rfl
  have hj (is) : δ (ι (G.jet p is)) = A (ι (G.jet p is)) := by
    rw [he,hd,Graph.vary_jet hg,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.jets,map_mul,← hd]
  let d := fun _ : Unit => δ-A
  have hl : (G.markField ι K p).toSubfield ≤ stationary d := by
    apply generated_le
    · intro z hz _
      change δ z - A z = 0
      have h0 (i) : D i z = 0 := h.constants hz i
      simp only [he,h0,hk _ hz,mul_zero,Finset.sum_const_zero,sub_zero]
    rintro _ (⟨k,rfl⟩|⟨is,rfl⟩) _
    · obtain ⟨j,rfl⟩ := G.axes.surjective k
      change δ (ι (p (G.axes j))) - A (ι (p (G.axes j))) = 0
      apply sub_eq_zero.mpr
      cases j with
      | none => rw [Graph.height_eq hg,hj]
      | some j => simp [he,h.horizontal,Pi.single_apply,B]
    · exact sub_eq_zero.mpr (hj is)
  exact (sub_eq_zero.mp (show δ x - A x = 0 from hl hx ())).trans (he x)

end Ivrii.Formal
