module
public import TwoTermWeylLawLean.R9Ivrii.SectionDegree

/-! ## Extending a prefix embedding by a conjugate of the next height -/

@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace Ivrii.Formal.NullArc

variable {L T : Type} [Field L] [Field T] {E D : Subfield L}
    {f : E →+* T} {g : D →+* T} {y : L}

structure Extends (f : E →+* T) (g : D →+* T) : Prop where
  le : E ≤ D
  eq : ∀ x (hx : x ∈ E), g ⟨x,le hx⟩ = f ⟨x,hx⟩

theorem extend_root (hy : IsAlgebraic E y) (hd : D = (adjoin E ({y} : Set L)).toSubfield)
    {z : T} (hz : ((minpoly E y).map f).IsRoot z) :
    ∃ g : D →+* T, Extends f g ∧ ∃ hm : y ∈ D, g ⟨y,hm⟩ = z := by
  subst D
  let _ : Algebra E T := f.toAlgebra
  have hi := hy.isIntegral
  have hz' : z ∈ (minpoly E y).aroots T := by
    rw [aroots_def,mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hi))]
    exact hz
  let g := (algHomAdjoinIntegralEquiv E hi).symm ⟨z,hz'⟩
  refine ⟨g.toRingHom,⟨fun x hx => (adjoin E ({y} : Set L)).algebraMap_mem ⟨x,hx⟩,
    fun x hx => g.commutes ⟨x,hx⟩⟩,subset_adjoin E _ (Set.mem_singleton y),?_⟩
  exact algHomAdjoinIntegralEquiv_symm_apply_gen E hi ⟨z,hz'⟩

variable {n : ℕ} {K : Type} [Field K] [Algebra ℝ K] [IsAlgClosed K]
    [Algebra ℝ L] [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T]
    {e : Axes n} {q : Axis n → L} {u : Fin n → L} {A B : Fin n → PowerSeries K}
    {P : MvPolynomial (Axis n) ℝ}

theorem extend_finite (hn : 1 ≤ n) (hr : ∀ x : L, x ^ 2 ≠ -1)
    (hc : ∀ r, algebraMap ℝ L r ∈ E)
    (hm : ∀ i, u i ∈ E) (hb : ∀ i, offset e q u i ∈ E)
    (hf : ∀ r, f ⟨_,hc r⟩ = algebraMap (PowerSeries K) T (algebraMap ℝ (PowerSeries K) r))
    (ha : ∀ i, f ⟨_,hm i⟩ = algebraMap (PowerSeries K) T (A i))
    (ht : ∀ i, f ⟨_,hb i⟩ = algebraMap (PowerSeries K) T (B i))
    (hg : Generic (PowerSeries.constantCoeff ∘ A) (PowerSeries.constantCoeff ∘ B))
    (hp : MvPolynomial.aeval q P = 0) (hd : gradient P q ≠ 0)
    (hy : IsAlgebraic E (q (e none)))
    (he : D = (adjoin E ({q (e none)} : Set L)).toSubfield)
    (hfit : Fits P (minpoly E (q (e none))).natDegree) :
    ∃ g : D →+* T, Extends f g ∧ ∃ (h : q (e none) ∈ D) (x : PowerSeries K),
      g ⟨_,h⟩ = algebraMap (PowerSeries K) T x := by
  obtain ⟨hpos,hroom⟩ := hg.degree_room hn e hd (minpoly.natDegree_pos hy.isIntegral) hfit
  let p := (minpoly E (q (e none))).map f
  have hne : p ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hy.isIntegral)
  obtain ⟨x,hx⟩ := selected_branch hn hr hg hp hd hne
    (fun _ h => line_factor hc hm hb hf ha ht h) hpos (by
      rw [show p.natDegree = _ from natDegree_map f]
      exact hroom)
  obtain ⟨g,he',hy',hg'⟩ := extend_root hy he hx
  exact ⟨g,he',hy',x,hg'⟩

end Ivrii.Formal.NullArc
