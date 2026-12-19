module
public import TwoTermWeylLawLean.SystemDerivations.CollarFrames
public import TwoTermWeylLawLean.R5Reference

@[expose] public section
noncomputable section

open Set Filter
open scoped Classical ComplexInnerProductSpace

namespace Weyl.SystemDerivations
open Boundary Windows

variable {dim degree offset : ℕ} {domain : Set (V dim)} {wall : Wall} {lame : ℝ}

theorem sum_levels {Left Right : Type} (first : Left → ℝ) (second : Right → ℝ)
    (cut : Cut) (energy : ℝ) (finiteLeft : {index | cut.test (first index) energy}.Finite)
    (finiteRight : {index | cut.test (second index) energy}.Finite) :
    {index | cut.test (Sum.elim first second index) energy}.Finite ∧
      {index | cut.test (Sum.elim first second index) energy}.ncard =
        {index | cut.test (first index) energy}.ncard + {index | cut.test (second index) energy}.ncard := by
  let intoLeft : Left → Left ⊕ Right := Sum.inl
  let intoRight : Right → Left ⊕ Right := Sum.inr
  let selectedLeft := {index | cut.test (first index) energy}
  let selectedRight := {index | cut.test (second index) energy}
  have union : {index | cut.test (Sum.elim first second index) energy} =
      intoLeft '' selectedLeft ∪ intoRight '' selectedRight := by
    ext index
    cases index <;> simp [intoLeft, intoRight, selectedLeft, selectedRight]
  have disjoint : Disjoint (intoLeft '' selectedLeft) (intoRight '' selectedRight) := by
    rw [Set.disjoint_left]
    rintro _ ⟨index, _, rfl⟩ ⟨other, _, equality⟩
    cases equality
  rw [union, Set.ncard_union_eq disjoint (finiteLeft.image _) (finiteRight.image _),
    Set.ncard_image_of_injective _ (show Function.Injective intoLeft from Sum.inl_injective),
    Set.ncard_image_of_injective _ (show Function.Injective intoRight from Sum.inr_injective)]
  exact ⟨(finiteLeft.image _).union (finiteRight.image _), rfl⟩

def HodgePairs (domain : Set (V dim)) : Prop :=
  ∀ degree : ℕ, degree + 1 < dim → ∀ wall : Wall,
    ∃ (upper : PositiveFrame domain (degree + 1) wall true)
      (lower : PositiveFrame domain degree wall true)
      (full : PositiveFrame domain (degree + 1) wall false) (labels : (ℕ ⊕ ℕ) ≃ ℕ),
      (∀ index, full.μ (labels index) = Sum.elim upper.μ lower.μ index) ∧
      (∀ index, full.forms (labels (.inl index)) = upper.forms index) ∧
      ∀ index point, point ∈ domain → ∀ vectors,
        full.forms (labels (.inr index)) point vectors =
          exterior (lower.forms index) point vectors / (Real.sqrt (lower.μ index) : ℂ)

theorem HodgePairs.dimensions (pairs : HodgePairs domain) (inside : degree + 1 < dim)
    (wall : Wall) (cut : Cut) (energy : ℝ) :
    sSup (modeDims (hodgeMode (p := degree + 1) domain wall false) (formPair domain) cut energy) =
      sSup (modeDims (hodgeMode (p := degree + 1) domain wall true) (formPair domain) cut energy) +
      sSup (modeDims (hodgeMode (p := degree) domain wall true) (formPair domain) cut energy) := by
  obtain ⟨upper, lower, full, labels, levels, _, _⟩ := pairs degree inside wall
  rw [(full.dimensions cut energy).csSup_eq, (upper.dimensions cut energy).csSup_eq,
    (lower.dimensions cut energy).csSup_eq,
    ← Set.ncard_preimage_of_injective_subset_range labels.injective
      (show {index | cut.test (full.μ index) energy} ⊆ range labels from fun index _ => labels.surjective index)]
  simp only [Set.preimage_ofPred_eq, levels]
  exact (sum_levels upper.μ lower.μ cut energy (finite_levels upper.discrete cut energy)
    (finite_levels lower.discrete cut energy)).2

variable {FormSpace BulkSpace : Type} [NormedAddCommGroup FormSpace] [InnerProductSpace ℂ FormSpace]
  [NormedAddCommGroup BulkSpace] [InnerProductSpace ℂ BulkSpace] [CompleteSpace BulkSpace]
  {inclusion : FormSpace →L[ℂ] BulkSpace} {values : ℕ → ℝ} {vectors : ℕ → FormSpace}

def ReferenceExpansion {Label : Type} (inclusion : FormSpace →L[ℂ] BulkSpace)
    (levels : Label → ℝ) (offset : ℕ) : Prop :=
  ∃ (labels : ℕ ≃ Label ⊕ Fin offset) (modes : ℕ → FormSpace),
    Decomposition inclusion (ContinuousLinearMap.id ℂ FormSpace)
      (fun index => Sum.elim levels (fun _ => 0) (labels index) + 1) modes

theorem ReferenceExpansion.count_eq {Label : Type} {levels : Label → ℝ}
    (expansion : ReferenceExpansion inclusion levels offset) (escape : Tendsto values atTop atTop)
    (reference : Decomposition inclusion (ContinuousLinearMap.id ℂ FormSpace)
      (fun index => values index + 1) vectors) (freq : ℝ)
    (finite : {index | levels index ≤ freq ^ 2}.Finite) :
    count values .closed 1 freq = ({index | levels index ≤ freq ^ 2}.ncard : ℝ) + offset := by
  obtain ⟨labels, modes, basis⟩ := expansion
  let combined := Sum.elim levels (fun _ : Fin offset => (0 : ℝ))
  let primary := {index | values index ≤ freq ^ 2}
  let selected := {index | combined index ≤ freq ^ 2}
  have first : primary.Finite := finite_levels escape .closed _
  obtain ⟨allFinite, size⟩ := sum_levels levels (fun _ : Fin offset => 0) .closed (freq ^ 2) finite
    (Set.toFinite _)
  have second : (labels ⁻¹' selected).Finite := allFinite.preimage labels.injective.injOn
  have positive (field : FormSpace) : 0 ≤ ⟪field, ContinuousLinearMap.id ℂ FormSpace field⟫.re := by
    change 0 ≤ ⟪field, field⟫.re
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact sq_nonneg ‖field‖
  have symmetric (left right : FormSpace) : ⟪ContinuousLinearMap.id ℂ FormSpace left, right⟫ =
      ⟪left, ContinuousLinearMap.id ℂ FormSpace right⟫ := rfl
  have equality : primary.ncard = (labels ⁻¹' selected).ncard := by
    refine le_antisymm (basis.compare reference positive symmetric (fun _ => le_rfl) (freq ^ 2 + 1)
      second first (fun _ => le_of_add_le_add_right) (fun _ member => add_le_add_left member _))
      (reference.compare basis positive symmetric (fun _ => le_rfl) (freq ^ 2 + 1)
        first second (fun _ => le_of_add_le_add_right) (fun _ member => add_le_add_left member _))
  rw [Set.ncard_preimage_of_injective_subset_range labels.injective
    (fun index _ => labels.surjective index)] at equality
  have zero : {index : Fin offset | Cut.closed.test 0 (freq ^ 2)} = univ :=
    Set.eq_univ_of_forall fun _ => sq_nonneg freq
  rw [zero, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at size
  simp only [count, pow_one, mul_one, Cut.test]
  exact (congrArg (Nat.cast : ℕ → ℝ) (equality.trans size)).trans (Nat.cast_add _ _)

def ElasticReference (domain : Set (V dim)) (wall : Wall) (lame : ℝ)
    (inclusion : FormSpace →L[ℂ] BulkSpace) (offset : ℕ) : Prop :=
  ∃ (shear : PositiveFrame domain 1 wall true) (pressure : PositiveFrame domain 0 wall false),
    ReferenceExpansion inclusion (Sum.elim shear.μ (fun index => (lame + 2) * pressure.μ index)) offset

def SlipReference (domain : Set (V dim)) (inclusion : FormSpace →L[ℂ] BulkSpace) (offset : ℕ) : Prop :=
  ∃ shear : PositiveFrame domain 1 .neumann true, ReferenceExpansion inclusion shear.μ offset

theorem ElasticReference.count_eq (model : ElasticReference domain wall lame inclusion offset)
    (escape : Tendsto values atTop atTop)
    (reference : Decomposition inclusion (ContinuousLinearMap.id ℂ FormSpace)
      (fun index => values index + 1) vectors) (positive : 0 < lame + 2) (freq : ℝ) :
    count values .closed 1 freq = branches domain wall lame freq + offset := by
  obtain ⟨shear, pressure, expansion⟩ := model
  have scaled : {index | Cut.closed.test ((lame + 2) * pressure.μ index) (freq ^ 2)} =
      {index | Cut.closed.test (pressure.μ index) ((freq / Real.sqrt (lame + 2)) ^ 2)} := by
    ext index
    simp only [Set.mem_ofPred, Cut.test, div_pow, Real.sq_sqrt positive.le, le_div_iff₀' positive]
  obtain ⟨finite, total⟩ := sum_levels shear.μ (fun index => (lame + 2) * pressure.μ index)
    .closed (freq ^ 2) (finite_levels shear.discrete _ _) (by rw [scaled]; exact finite_levels pressure.discrete _ _)
  rw [expansion.count_eq escape reference freq finite, branches, transverse, longitudinal,
    formCount, formCount, (shear.dimensions _ _).csSup_eq, (pressure.dimensions _ _).csSup_eq]
  rw [scaled] at total
  exact congrArg (fun count : ℝ => count + offset)
    ((congrArg (Nat.cast : ℕ → ℝ) total).trans (Nat.cast_add _ _))

theorem SlipReference.count_eq (model : SlipReference domain inclusion offset)
    (escape : Tendsto values atTop atTop)
    (reference : Decomposition inclusion (ContinuousLinearMap.id ℂ FormSpace)
      (fun index => values index + 1) vectors) (freq : ℝ) :
    count values .closed 1 freq = transverse domain .neumann freq + offset := by
  obtain ⟨shear, expansion⟩ := model
  rw [transverse, formCount, (shear.dimensions _ _).csSup_eq]
  exact expansion.count_eq escape reference freq (finite_levels shear.discrete .closed _)

end Weyl.SystemDerivations
