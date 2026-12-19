module
public import TwoTermWeylLawLean.R9Ivrii.PositionDimension

/-! ## A free isotropic pencil through an arbitrary full mark gives generic lines

An algebraic position uses the transversality test. An algebraically
independent position has one more free coordinate, which can be retained
while the others are exchanged for intercepts. -/

public section
noncomputable section
open Set MvPolynomial
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K I J : Type} [Field K] [Algebra ℝ K] {T : Subfield K} {u : I → K}
    {v : J → K} {a : Fin n → K} {z : Axis n → K}

theorem independent_over_real (hr : ∀ r, algebraMap ℝ K r ∈ T) (hm : ∀ i, u i ∈ T)
    (hu : AlgebraicIndependent ℝ u) (hv : AlgebraicIndependent T v) :
    AlgebraicIndependent ℝ (Sum.elim v u) := by
  let _ : Algebra ℝ T := ((algebraMap ℝ K).codRestrict T hr).toAlgebra
  let _ : IsScalarTower ℝ T K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hu.sumElim_of_tower (S := T)
    (range_subset_iff.mpr fun i => ⟨⟨_,hm i⟩,rfl⟩) hv

theorem free_position_pencil (e : Axes n) (ha : cone a = 0) {r : Fin n}
    (hi : AlgebraicIndependent ℝ (Sum.elim (others r a) z)) :
    AlgebraicIndependent ℝ (short r a (offset e z a)) := by
  let w := short r a (offset e z a)
  let y := Sum.elim (fun _ : Unit => z (e none)) w
  let J := hull y
  have hj : hull w ≤ J := hull_le fun i => in_hull y (.inr i)
  have hv : z (e none) ∈ J := in_hull y (.inl ())
  have hs (i) := hj (short_left r (offset e z a) ha i)
  have hb (i) := hj (short_right r a (offset e z a) i)
  have ht : ∀ i, Sum.elim (others r a) z i ∈ J := by
    rintro (i|i)
    · exact hs i.val
    · obtain ⟨_|j,rfl⟩ := e.surjective i
      · exact hv
      · have he := J.add_mem (hb j) (J.mul_mem (hs j) hv)
        simpa [offset,side] using he
  have hc : Fintype.card (Others r ⊕ Axis n) = Fintype.card (Unit ⊕ (Others r ⊕ Fin n)) := by
    simp only [Axis,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  exact (exchange (w := y) hi hc ht).1.comp Sum.inr Sum.inr_injective

theorem FreeDirection.pencil (h : FreeDirection T a)
    (hR : ∀ r, algebraMap ℝ K r ∈ T) (hr : ∀ x : T, x ^ 2 ≠ -1)
    (hm : ∀ i, z i ∈ T) (hz : FullPosition z) (e : Axes n) :
    Generic a (offset e z a) := by
  refine ⟨h.null,fun r => ?_⟩
  by_cases hi : AlgebraicIndependent ℝ z
  · exact free_position_pencil e h.null (independent_over_real hR hm hi (h.free r))
  obtain ⟨P,hp,hg⟩ := regular_relation hi
  obtain ⟨f,hf⟩ := position_rank e hp hg
  have ht := avoids e h.null h.free hr
    (fun i => coords_le hR hm (gradient_mem P z i)) hg
  have hx := independent_over_real hR (fun i => hm (f (some i))) (hz.side_free hf) (h.free r)
  let J := hull (short r a (offset e z a))
  have ha : ∀ i, a i ∈ J := short_left r _ h.null
  have hb : ∀ i, offset e z a i ∈ J := short_right _ _ _
  have hj : coords z ≤ J :=
    transverse_hull (assemble_mem e hb J.zero_mem) (assemble_mem e ha J.one_mem)
      (on_line e z a) hp ht
  apply (exchange (w := short r a (offset e z a)) hx rfl ?_).1
  rintro (i|i)
  · exact ha i.val
  · exact hj (in_coords z (f (some i)))

end Ivrii.Formal.NullArc
