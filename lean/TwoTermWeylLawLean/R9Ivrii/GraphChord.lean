module
public import TwoTermWeylLawLean.R9Ivrii.ChordGram
public import TwoTermWeylLawLean.R9Ivrii.GraphCommutation
import Mathlib.Tactic.Linarith

/-! ## The diagonal is the only possible isotropic chord in a square class

This is a necessary condition at arbitrary field embeddings agreeing on
the reals. Coincidence forces the ambient dimension to be two. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {L K : Type} [Field L] [Field K]
    {G H : Graph n} {p r : V n} {ι : R n →+* L} {E : Subfield L}

def jointMarks (ι : R n →+* L) (E : Subfield L) (G H : Graph n) (p r : V n) :=
  generated (H.markField ι E r).toSubfield ((G.markField ι E p).toSubfield : Set L)

def ChordSquare (ι : R n →+* L) (E : Subfield L) (G H : Graph n) (p r : V n) : Prop :=
  ∃ u ∈ jointMarks ι E G H p r, u ^ 2 = ∑ k, (ι (r k) - ι (p k)) ^ 2

theorem ChordSquare.test [CharZero K] {D : Fin n → Derivation ℤ L L}
    (h : ChordSquare ι E G H p r) (hh : H.Incident r)
    (hd : H.Derivatives ι E r D) (hk : (G.markField ι E p).toSubfield ≤ stationary D)
    (hc : ∀ z ∈ H.markField ι E r, (∀ i, D i z = 0) → z ∈ E)
    (f g : L →+* K) (he : ∀ z ∈ E, f z = g z) :
    ChordTest (fun k => f (ι (r k)) - g (ι (p k))) (fun i k => f (D i (ι (r k)))) := by
  obtain ⟨u,hu,hs⟩ := h
  have h0 : E ≤ (G.markField ι E p).toSubfield := le_generated _ _
  exact chord_specialization f g (hd.closed hh) (fun i j _ => hd.commute hh i j)
    hk (fun z hz h => h0 (hc z hz h)) (fun z hz h => he _ (hc z hz (hk h)))
    (fun k => generated_mem _ (Or.inl ⟨k,rfl⟩)) (fun k => generated_mem _ (Or.inl ⟨k,rfl⟩))
    hu hs

theorem real_graph_test {D : Fin n → Derivation ℤ L L} (hinj : Function.Injective ι)
    (hh : H.Incident r) (hd : H.Derivatives ι E r D) (f : L →+* K) {v : Axis n → K}
    (ht : ChordTest v (fun i k => f (D i (ι (r k)))))
    (hz : ∑ k, v k ^ 2 = 0) : (∀ k, v k = 0) ∧ n ≤ 1 := by
  let a := fun i => H.jet r [i]
  let b := fun i => f (ι (a i))
  have hv (i) : f (D i (ι (r (H.axes none)))) = b i := by
    rw [Graph.height_eq hh,hd.jets]
  have hx (i j) : f (D i (ι (r (H.axes (some j))))) = (Pi.single i 1 : Fin n → K) j := by
    simp [hd.horizontal,Pi.single_apply,apply_ite f]
  have hn : 1 + ∑ i, b i ^ 2 ≠ 0 := by
    have h0 : (1 : ℝ) + ∑ i, constantCoeff (a i) ^ 2 ≠ 0 := by
      exact (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)).ne'
    intro he
    apply h0
    have h1 : 1 + ∑ i, a i ^ 2 = 0 := by
      apply hinj
      apply f.injective
      simpa only [map_add,map_one,map_sum,map_pow,map_zero] using he
    simpa only [map_add,map_one,map_sum,map_pow,map_zero] using congrArg constantCoeff h1
  have hn' (i j) : 1 + b i ^ 2 + b j ^ 2 ≠ 0 := by
    intro he
    have h1 : 1 + a i ^ 2 + a j ^ 2 = 0 := by
      apply hinj
      apply f.injective
      simpa only [map_add,map_one,map_pow,map_zero] using he
    have h0 := congrArg constantCoeff h1
    simp only [map_add,map_one,map_pow,map_zero] at h0
    nlinarith [sq_nonneg (constantCoeff (a i)),sq_nonneg (constantCoeff (a j))]
  have h := ht.coincide hv hx hn hz
  exact ⟨h,ht.dimension hv hx hn' h⟩

end Ivrii.Formal
