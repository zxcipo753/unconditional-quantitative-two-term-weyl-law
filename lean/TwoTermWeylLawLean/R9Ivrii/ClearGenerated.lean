module
public import TwoTermWeylLawLean.R9Ivrii.SpanSeparation

/-! ## Clearing a finite family of denominators in a generated field -/

public section
noncomputable section
open Set Submodule
namespace Ivrii.Formal

variable {I J L : Type} [Field L] {K M : Subfield L} {S : Set L} {e : J → L}
    {v : I → L}

theorem generated_denominator (K : Subfield L) (S : Set L) {x : L}
    (hx : x ∈ generated K S) :
    ∃ d ∈ Algebra.adjoin K S, d ≠ 0 ∧ d*x ∈ Algebra.adjoin K S := by
  let E := Algebra.adjoin K S
  by_cases h0 : x = 0
  · exact ⟨1,E.one_mem,one_ne_zero,by rw [h0,mul_zero]; exact E.zero_mem⟩
  obtain ⟨a,ha,b,hb,he⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have hn : b ≠ 0 := fun h => h0 (by rw [he,h,div_zero])
  exact ⟨b,hb,hn,by rw [he,mul_div_cancel₀ _ hn]; exact ha⟩

theorem common_denominator (K : Subfield L) (S : Set L) (s : Finset I)
    (c : I → generated K S) :
    ∃ d ∈ Algebra.adjoin K S, d ≠ 0 ∧ ∀ i ∈ s, d*(c i : L) ∈ Algebra.adjoin K S := by
  classical
  let E := Algebra.adjoin K S
  induction s using Finset.induction_on with
  | empty => exact ⟨1,E.one_mem,one_ne_zero,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨d,hd,hn,h⟩ := ih
    obtain ⟨b,hb,hb',he⟩ := generated_denominator K S (c j).2
    refine ⟨d*b,E.mul_mem hd hb,mul_ne_zero hn hb',fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi'
    · rw [mul_assoc]
      exact E.mul_mem hd he
    · rw [mul_comm d,mul_assoc]
      exact E.mul_mem hb (h i hi')

theorem span_relation (hle : K ≤ M) (he : LinearIndependent M e)
    (hv : LinearIndependent K v) (hm : ∀ i, v i ∈ M)
    {s : Finset I} {c : I → L} (hc : ∀ i ∈ s, c i ∈ span K (range e))
    (hz : ∑ i ∈ s, c i * v i = 0) (j : I) (hj : j ∈ s) : c j = 0 := by
  classical
  by_contra hn
  obtain ⟨π,hπ,hk⟩ := span_separate hle he (hc j hj) hn
  let b (i) : K := if h : i ∈ s then ⟨π (c i),hk _ (hc i h)⟩ else 0
  have hb (i) (hi : i ∈ s) : (b i : L) = π (c i) := by
    rw [show b i = _ from dite_eq_left hi]
  have hs : ∑ i ∈ s, b i • v i = 0 := by
    have ht := congrArg π hz
    rw [map_sum,map_zero] at ht
    refine (Finset.sum_congr rfl ?_).trans ht
    intro i hi
    change (b i : L) * v i = _
    rw [hb i hi,mul_comm (c i),coeffMap_left π (hm i),mul_comm]
  exact hπ ((hb j hj).symm.trans (congrArg Subtype.val (linearIndependent_iff'.mp hv s b hs j hj)))

theorem independent_generated (hle : K ≤ M) (he : LinearIndependent M e)
    (hS : (Algebra.adjoin K S).toSubmodule ≤ span K (range e))
    (hv : LinearIndependent K v) (hm : ∀ i, v i ∈ M) :
    LinearIndependent (generated K S) v := by
  apply linearIndependent_iff'.mpr
  intro s c hc j hj
  obtain ⟨d,_,hn,hd⟩ := common_denominator K S s c
  have hs : ∑ i ∈ s, d * (c i : L) * v i = 0 := by
    simp_rw [mul_assoc,← Finset.mul_sum]
    change d * (∑ i ∈ s, c i • v i) = 0
    rw [hc,mul_zero]
  have heq := span_relation hle he hv hm (fun i hi => hS (hd i hi)) hs j hj
  exact Subtype.ext ((mul_eq_zero.mp heq).resolve_left hn)

end Ivrii.Formal
