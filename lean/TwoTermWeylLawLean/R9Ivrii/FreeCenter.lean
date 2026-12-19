module
public import TwoTermWeylLawLean.R9Ivrii.AssignParameters

/-! ## At a free height, the reduced position and all but one slope are independent -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {I J H K : Type} [Field K] [Algebra ℝ K] {u : I → K} {v : J → K} {w : H → K}

theorem regroup (h : AlgebraicIndependent ℝ (Sum.elim (Sum.elim u v) w)) :
    AlgebraicIndependent ℝ (Sum.elim u (Sum.elim v w)) := by
  have he := h.comp (Equiv.sumAssoc I J H).symm (Equiv.sumAssoc I J H).symm.injective
  convert he using 1
  funext i
  rcases i with i|(i|i) <;> rfl

theorem swap_first (h : AlgebraicIndependent ℝ (Sum.elim u (Sum.elim v w))) :
    AlgebraicIndependent ℝ (Sum.elim v (Sum.elim u w)) := by
  let e := (Equiv.sumAssoc J I H).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm J I) (Equiv.refl H)).trans (Equiv.sumAssoc I J H))
  convert h.comp e e.injective using 1
  funext i
  rcases i with i|(i|i) <;> rfl

variable {n : ℕ} {a b : Fin n → K} {e : Axes n} {y : K} {z : Axis n → K}

theorem free_center (r : Fin n) (hnull : cone a = 0) (hz : offset e z a = b) (hy : z (e none) = y)
    (h : AlgebraicIndependent ℝ
      (Sum.elim (Sum.elim u (fun _ : Unit => y)) (short r a b))) :
    AlgebraicIndependent ℝ (Sum.elim (others r a) (Sum.elim u z)) := by
  let s := Sum.elim (fun _ : Unit => y) (short r a b)
  let t := Sum.elim (others r a) z
  have h' : AlgebraicIndependent ℝ (Sum.elim u s) := regroup h
  have hs := (AlgebraicIndependent.sumElim_iff.mp h').1
  have hm : ∀ i, s i ∈ hull t := by
    rintro (_|i|i)
    · change y ∈ hull t
      rw [← hy]
      exact in_hull t (.inr (e none))
    · exact in_hull t (.inl i)
    · change b i ∈ hull t
      rw [← hz]
      have ha : a i ∈ hull t := by
        by_cases hi : i = r
        · subst i
          apply mem_hull.mpr
          apply IsAlgebraic.of_pow (n := 2) (by decide)
          rw [last_sq hnull]
          apply mem_hull.mp
          exact Subfield.neg_mem _ (Subfield.add_mem _ (Subfield.one_mem _)
            (Subfield.sum_mem _ fun j _ => Subfield.pow_mem _ (in_hull t (.inl j)) _))
        · exact in_hull t (.inl ⟨i,hi⟩)
      exact Subfield.sub_mem _ (in_hull t (.inr (e (some i))))
        (Subfield.mul_mem _ ha (in_hull t (.inr (e none))))
  have hc : Fintype.card (Unit ⊕ (Others r ⊕ Fin n)) = Fintype.card (Others r ⊕ Axis n) := by
    simp only [Axis,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  obtain ⟨ht,he⟩ := exchange hs hc hm
  have hu := independent_over h' (coords_hull s) le_rfl
  rw [he] at hu
  exact swap_first (independent_over_real (real_hull t) (in_hull t) ht hu)

variable {B : Type} [Field B] [Algebra ℝ B]

theorem Generic.free_center (h : Generic a b) {j : K →ₐ[ℝ] B}
    {w : I ⊕ Unit → B} (hw : AlgebraicIndependent j.toRingHom.fieldRange w)
    {p : Axis n → B} (hz : offset e p (j ∘ a) = j ∘ b) (hy : p (e none) = w (.inr ()))
    (r : Fin n) : AlgebraicIndependent ℝ
      (Sum.elim (others r (j ∘ a)) (Sum.elim (w ∘ Sum.inl) p)) := by
  have he : w = Sum.elim (w ∘ Sum.inl) (fun _ : Unit => w (.inr ())) := by
    funext i
    cases i <;> rfl
  have hm (i) : short r (j ∘ a) (j ∘ b) i ∈ j.toRingHom.fieldRange := by
    cases i <;> exact RingHom.mem_fieldRange.mpr ⟨_,rfl⟩
  apply NullArc.free_center r (h.change j).null hz hy
  exact independent_over_real (fun t => RingHom.mem_fieldRange.mpr
    ⟨_,j.commutes t⟩) hm ((h.change j).free r) (he ▸ hw)

end Ivrii.Formal.NullArc
