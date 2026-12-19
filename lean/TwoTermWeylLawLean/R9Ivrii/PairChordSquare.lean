module
public import TwoTermWeylLawLean.R9Ivrii.JointPath

/-! ## An orientation root after two marks gives a square in the joint chord field -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem pair_chord (h : Valid 2 P) (ht : P.travel 1 ≠ 0) :
    RealChord (algebraMap (R n) L) (algebraMap ℝ L).fieldRange
      (P.graph 0) (P.graph 1) (P.p 1) (P.p 2) := by
  have hn := eq_neg_of_add_eq_zero_right
    (reflection_pair (normal_sq_ne h (by decide : 0 < 2)) (h.reflection 0 (by decide)))
  have hp : constantCoeff (P.u 1 ⬝ᵥ (P.graph 0).normal (P.p 1)) ≠ 0 := by
    rw [hn,map_neg]
    exact neg_ne_zero.mpr (h.transverse _ (by decide))
  exact real_chord L (h.full_at 1 (by decide)) (h.unit _ (by decide))
    (h.incidence 0 (by decide)) (h.incidence 1 (by decide))
    (h.line 1 (by decide)) hp (h.transverse _ (by decide)) ht

theorem pair_chord_square (h : Valid 2 P) (ht : P.travel 1 ≠ 0)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    let ι := algebraMap (R n) L
    let K := (algebraMap ℝ L).fieldRange
    scale ι (P.u 0) e ∈ pathField ℝ ι c 2 P →
      ChordSquare ι K (P.graph 0) (P.graph 1) (P.p 1) (P.p 2) := by
  intro ι K hx
  let F := jointMarks ι K (P.graph 0) (P.graph 1) (P.p 1) (P.p 2)
  have m : ContainsMarks ι F 2 P := joint_contains (fun r =>
    RingHom.mem_fieldRange.mpr ⟨r,(phase_constants n L r).symm⟩)
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have h0 := (chord_unwind h m inj ht).1 (e none)
  have hm := F.mul_mem (path_le_joint L h ht he ha hx) h0
  rw [mul_left_comm,(scale_components inj he (fun i => (ha i).1)).1,mul_one] at hm
  refine ⟨_,hm,?_⟩
  rw [← normClassRep_eq (ι := ι) (h.unit 1 (by decide)),normClassRep]
  apply Finset.sum_congr rfl
  intro k _
  rw [show P.p 2 = _ from h.line 1 (by decide),Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    map_add,map_mul,add_sub_cancel_left]

theorem pair_root_plane [CharZero L] (hn : 1 ≤ n) (h : Valid 2 P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∈ pathField ℝ ι c 2 P → n = 1 := by
  intro ι hx
  have ht := (pair_root L hn h he ha hc hx).1
  exact le_antisymm ((pair_chord L h ht).square_dimension
    (pair_chord_square L h ht he ha hx)) hn

end Ivrii.Formal
