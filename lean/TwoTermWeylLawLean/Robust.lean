module

public import TwoTermWeylLawLean.Reduction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d} {b : Bool}

/-- The largest return set obtained using the local clauses alone.
There is no glancing evolution equation in Propagation. -/
def clauseReturns (Ω : Set (V d)) (z : State d) (b : Bool) : Prop :=
  ∃ I γ, Propagation Ω z I γ ∧ ∃ s ∈ I, 0 < s ∧ (γ s).1 = z.1 ∧
    (b = true → (γ s).2 = z.2.val)

theorem Returns.clauses (h : Returns Ω z b) (ho : IsOpen Ω) : clauseReturns Ω z b := by
  obtain ⟨I,γ,hγ,hs⟩ := h
  exact ⟨I,γ,hγ.propagation ho,hs⟩

theorem Regular.return_iff_clauses (ho : Regular Ω z o) (hΩ : Domain Ω) :
    Returns Ω z b ↔ clauseReturns Ω z b := by
  refine ⟨fun h => h.clauses hΩ.2.2.1, ?_⟩
  rintro ⟨I,γ,hγ,s,hs,ht,hy,hv⟩
  have he := ho.propagation_eq hΩ hγ hs
  rw [he] at hy hv
  exact ⟨univ,o.curve Ω,ho.generalized hΩ,s,mem_univ _,ht,hy,hv⟩

theorem clause_inclusion (hΩ : Domain Ω) (b : Bool) :
    {z | clauseReturns Ω z b} ⊆ singular Ω ∪ {z | Returns Ω z b} := by
  intro z hz
  by_cases h : ∃ o, Regular Ω z o
  · obtain ⟨o,ho⟩ := h
    exact Or.inr ((ho.return_iff_clauses hΩ).mpr hz)
  · obtain ⟨_,_,hγ,_⟩ := hz
    exact Or.inl ⟨hγ.initial,h⟩

theorem clause_null_iff (hΩ : Domain Ω) (hs : liouville Ω (singular Ω) = 0) (b : Bool) :
    liouville Ω {z | clauseReturns Ω z b} = 0 ↔ liouville Ω {z | Returns Ω z b} = 0 := by
  constructor
  · exact fun h => measure_mono_null (fun _ hz => Returns.clauses hz hΩ.2.2.1) h
  · exact fun h => measure_mono_null (clause_inclusion hΩ b) (measure_union_null hs h)

/-- A is unchanged on dropping all restrictions on glancing dynamics.
Both the exceptional set and the full trajectory quantifiers are kept. -/
theorem theoremA_iff_clauses : TheoremA ↔
    ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∃ E : Set (State d), E ⊆ Ω ×ˢ univ ∧ liouville Ω E = 0 ∧
        ∀ z : State d, z.1 ∈ Ω → z ∉ E → ∃ o, Regular Ω z o ∧
          ∀ I γ, Propagation Ω z I γ → EqOn γ (o.curve Ω) I) ∧
      liouville Ω {z | clauseReturns Ω z true} = 0 := by
  constructor
  · intro h d Ω hΩ
    have hs := (theoremA_iff.mp h d Ω hΩ).1
    obtain ⟨⟨E,hsub,hE,hreg⟩,hp⟩ := h d Ω hΩ
    refine ⟨⟨E,hsub,hE,?_⟩,(clause_null_iff hΩ hs true).mpr hp⟩
    intro z hz he
    obtain ⟨o,ho,_⟩ := hreg z hz he
    exact ⟨o,ho,fun _ _ hγ => ho.propagation_eq hΩ hγ⟩
  · intro h d Ω hΩ
    obtain ⟨⟨E,hsub,hE,hreg⟩,hp⟩ := h d Ω hΩ
    refine ⟨⟨E,hsub,hE,?_⟩,measure_mono_null (fun _ hz => Returns.clauses hz hΩ.2.2.1) hp⟩
    intro z hz he
    obtain ⟨o,ho,_⟩ := hreg z hz he
    exact ⟨o,ho,ho.agrees hΩ⟩

/-- Includes the direction sections, even when singular continuations
do not give a measurable return set. -/
theorem loops_iff_clauses (hΩ : Domain Ω) (hs : liouville Ω (singular Ω) = 0) :
    Loops Ω ↔ liouville Ω {z | clauseReturns Ω z false} = 0 ∧
      ∀ᵐ x ∂dx Ω, directions d {v | clauseReturns Ω (x,v) false} = 0 := by
  constructor
  · intro h
    have he := (clause_null_iff hΩ hs false).mpr h.1
    let : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
    exact ⟨he, Measure.measure_ae_null_of_prod_null (μ := dx Ω) (ν := directions d)
      (s := {z | clauseReturns Ω z false}) he⟩
  · exact fun h => loops_of_outer_null ((clause_null_iff hΩ hs false).mp h.1)

end Weyl
