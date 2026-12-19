module
public import TwoTermWeylLawLean.FormMinMax
public import TwoTermWeylLawLean.Upgrade58.RobinFar

@[expose] public section
noncomputable section

open Set Filter
open scoped Classical ComplexInnerProductSpace ComplexConjugate

namespace Weyl.SystemDerivations
open Boundary FullSpec Upgrade58.NonlocalRobinTraceNorm

variable {FieldSpace FormSpace BulkSpace : Type} [AddCommGroup FieldSpace] [Module ℂ FieldSpace]
  [NormedAddCommGroup FormSpace] [InnerProductSpace ℂ FormSpace]
  [NormedAddCommGroup BulkSpace] [InnerProductSpace ℂ BulkSpace]
  {admissible : FieldSpace → Prop} {mass energy : FieldSpace → ℝ}
  {inclusion : FormSpace →L[ℂ] BulkSpace} {form : FormSpace →L[ℂ] FormSpace}
  {shift : ℝ} {values : ℕ → ℝ} {modes : ℕ → FormSpace}

def FormCoordinates (admissible : FieldSpace → Prop) (mass energy : FieldSpace → ℝ)
    (inclusion : FormSpace →L[ℂ] BulkSpace) (form : FormSpace →L[ℂ] FormSpace) (shift : ℝ) : Prop :=
  ∃ (encode : FieldSpace →ₗ[ℂ] FormSpace) (represent : FormSpace →ₗ[ℂ] FieldSpace),
    (∀ vector, admissible (represent vector) ∧ encode (represent vector) = vector) ∧
    ∀ field, admissible field → mass field = ‖inclusion (encode field)‖ ^ 2 ∧
      energy field = ⟪encode field, form (encode field)⟫.re - shift * mass field

theorem diagonal_energy {size : ℕ} {vectors : Fin size → FormSpace} {levels : Fin size → ℝ}
    (matrix : ∀ first second, ⟪vectors first, form (vectors second)⟫ =
      if first = second then (levels second : ℂ) else 0) (coeff : Fin size → ℂ) :
    let vector := ∑ index, coeff index • vectors index
    ⟪vector, form vector⟫.re = ∑ index, levels index * ‖coeff index‖ ^ 2 := by
  intro vector
  have identity : ⟪vector, form vector⟫ = ((∑ index, levels index * ‖coeff index‖ ^ 2 : ℝ) : ℂ) := by
    unfold vector
    rw [map_sum, Complex.ofReal_sum, sum_inner]
    refine Finset.sum_congr rfl fun first _ => ?_
    rw [inner_smul_left, inner_sum, Finset.sum_eq_single_of_mem first (Finset.mem_univ _)]
    · rw [map_smul, inner_smul_right, matrix, ite_eq_left rfl, ← mul_assoc, Complex.conj_mul',
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    intro second _ different
    rw [map_smul, inner_smul_right, matrix, ite_eq_right different.symm, mul_zero]
  rw [identity, Complex.ofReal_re]

set_option maxHeartbeats 600000 in
theorem FormCoordinates.count_eq [CompleteSpace BulkSpace]
    (coordinates : FormCoordinates admissible mass energy inclusion form shift)
    (escape : Tendsto values atTop atTop)
    (spectrum : Decomposition inclusion form (fun index => values index + shift) modes)
    (positive : ∀ vector, 0 ≤ ⟪vector, form vector⟫.re)
    (symmetric : ∀ left right, ⟪form left, right⟫ = ⟪left, form right⟫) (cut : Cut) (freq : ℝ) :
    count values cut 1 freq = variationalCount admissible mass energy cut 1 freq := by
  obtain ⟨encode, represent, sectionMap, identity⟩ := coordinates
  let low := {index | cut.test (values index) (freq ^ 2)}
  have finite : low.Finite := by
    obtain ⟨limit, above⟩ := eventually_atTop.mp (escape.eventually (eventually_gt_atTop (freq ^ 2)))
    refine (Set.finite_lt_nat limit).subset fun index inside => ?_
    change index < limit
    by_contra! large
    have high := above index large
    cases cut
    · exact high.not_ge inside
    · exact high.le.not_gt inside
  have maximal : IsGreatest (dimensions admissible mass energy cut (freq ^ 2)) low.ncard := by
    constructor
    · rw [Set.ncard_eq_toFinset_card _ finite]
      let label := fun slot => (finite.toFinset.equivFin.symm slot).val
      let vectors := fun slot => modes (label slot)
      have orth : Orthonormal ℂ (fun slot => inclusion (vectors slot)) := spectrum.orth.comp label
        (Subtype.val_injective.comp finite.toFinset.equivFin.symm.injective)
      refine ⟨fun slot => represent (vectors slot), fun coeff nonzero => ?_⟩
      let vector := ∑ slot, coeff slot • vectors slot
      have valid := (sectionMap vector).1
      obtain ⟨norm, eval⟩ := identity _ valid
      rw [(sectionMap vector).2] at norm eval
      have bulk : mass (represent vector) = ∑ slot, ‖coeff slot‖ ^ 2 := by
        rw [norm]
        unfold vector
        simp only [map_sum, map_smul]
        have entries : ∀ first second, ⟪inclusion (vectors first), inclusion (vectors second)⟫ =
            if first = second then ((1 : ℝ) : ℂ) else 0 := by
          simpa using orthonormal_iff_ite.mp orth
        simpa using diagonal_norm (x := fun slot => inclusion (vectors slot)) (w := fun _ => 1) entries coeff
      have matrix : ∀ first second, ⟪vectors first, form (vectors second)⟫ =
          if first = second then ((values (label second) + shift : ℝ) : ℂ) else 0 := by
        intro first second
        have entry := spectrum.eigen (label second) (vectors first)
        change ⟪vectors first, form (vectors second)⟫ = _ * ⟪inclusion (vectors first),
          inclusion (vectors second)⟫ at entry
        rw [entry, orthonormal_iff_ite.mp orth first second]
        split <;> simp
      have value : energy (represent vector) = ∑ slot, values (label slot) * ‖coeff slot‖ ^ 2 := by
        rw [eval, bulk, show ⟪vector, form vector⟫.re = _ from diagonal_energy (vectors := vectors)
          (levels := fun slot => values (label slot) + shift) matrix coeff, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun slot _ => by ring
      obtain ⟨slot, nonzeroSlot⟩ := Function.ne_iff.mp nonzero
      have pos : 0 < ‖coeff slot‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nonzeroSlot)
      rw [show (∑ index, coeff index • represent (vectors index)) = represent vector by simp [vector]]
      refine ⟨valid, ?_, ?_⟩
      · rw [bulk]
        exact pos.trans_le (Finset.single_le_sum (f := fun slot => ‖coeff slot‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ slot))
      rw [value, bulk, Finset.mul_sum]
      have test (index) : cut.test (values (label index)) (freq ^ 2) :=
        finite.mem_toFinset.mp (finite.toFinset.equivFin.symm index).property
      cases cut
      · exact Finset.sum_le_sum fun index _ => mul_le_mul_of_nonneg_right (test index) (sq_nonneg _)
      exact Finset.sum_lt_sum (fun index _ => mul_le_mul_of_nonneg_right (le_of_lt (test index))
        (sq_nonneg _)) ⟨slot, Finset.mem_univ _, mul_lt_mul_of_pos_right (test slot) pos⟩
    rintro size ⟨fields, trial⟩
    let projected := fun slot (index : low) => ⟪inclusion (modes index), inclusion (encode (fields slot))⟫
    have independent : LinearIndependent ℂ projected := by
      apply Fintype.linearIndependent_iff.mpr
      intro coeff zero slot
      by_contra nonzero
      let field := ∑ index, coeff index • fields index
      obtain ⟨valid, pos, test⟩ := trial coeff (fun equality => nonzero (congrFun equality slot))
      obtain ⟨norm, eval⟩ := identity field valid
      have nonvanish : inclusion (encode field) ≠ 0 := by
        intro vanish
        rw [vanish, norm_zero, zero_pow (by decide)] at norm
        exact pos.ne' norm
      have quotient : ⟪encode field, form (encode field)⟫.re ≤
          (energy field / mass field + shift) * ‖inclusion (encode field)‖ ^ 2 := by
        rw [← norm, add_mul, div_mul_cancel₀ _ pos.ne', eval]
        linarith
      obtain ⟨index, below, hit⟩ := spectrum.low positive symmetric _ nonvanish _ quotient
      have member : index ∈ low := by
        have le := le_of_add_le_add_right below
        cases cut
        · exact le.trans ((div_le_iff₀ pos).mpr test)
        · exact le.trans_lt ((div_lt_iff₀ pos).mpr test)
      apply hit
      simpa only [field, projected, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        map_sum, map_smul, inner_sum, inner_smul_right] using congrFun zero (⟨index, member⟩ : low)
    let := finite.fintype
    simpa only [Module.finrank_pi, Set.fintypeCard_eq_ncard, Fintype.card_fin]
      using independent.fintype_card_le_finrank
  simp only [variationalCount, count, pow_one, mul_one, maximal.csSup_eq, low]

end Weyl.SystemDerivations
