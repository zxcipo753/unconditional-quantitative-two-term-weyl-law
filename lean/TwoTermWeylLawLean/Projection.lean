module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

namespace BorelFlight

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- On a compact time interval, projecting a closed constraint is a
closed-map operation. Exhaust the real line by such intervals. -/
theorem project_closed {S : Set (X × ℝ)} (hs : IsClosed S) :
    MeasurableSet {x | ∃ t : ℝ, (x,t) ∈ S} := by
  let D := fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ)
  let B := fun n : ℕ => {x | ∃ t ∈ D n, (x,t) ∈ S}
  have he : {x | ∃ t : ℝ, (x,t) ∈ S} = ⋃ n, B n := by
    ext x
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨n,hn⟩ := exists_nat_gt |t|
      exact mem_iUnion.mpr ⟨n,t,abs_le.mp hn.le,ht⟩
    · intro hx
      obtain ⟨n,t,_,ht⟩ := mem_iUnion.mp hx
      exact ⟨t,ht⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  have : CompactSpace (D n) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : X × D n → X × ℝ := fun p => (p.1,p.2.val)
  have hf : Continuous f := by unfold f; fun_prop
  have him := isClosedMap_fst_of_compactSpace _ (hs.preimage hf)
  have hid : B n = Prod.fst '' (f ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨t,ht,h⟩
      exact ⟨(x,⟨t,ht⟩),h,rfl⟩
    · rintro ⟨⟨x',t⟩,h,rfl⟩
      exact ⟨t,t.property,h⟩
  rw [hid]
  exact him.measurableSet

/-- Mixed strict and weak constraints, including an isolated time of
equality. No approximation of the actual hitting time by rationals. -/
theorem project_mixed [PerfectlyNormalSpace (X × ℝ)] {S U : Set (X × ℝ)}
    (hs : IsClosed S) (hu : IsOpen U) :
    MeasurableSet {x | ∃ t : ℝ, (x,t) ∈ S ∧ (x,t) ∈ U} := by
  obtain ⟨A,hA,he⟩ := hu.isClosed_compl.isGδ.eq_iInter_nat
  have he' : U = ⋃ n, (A n)ᶜ := by rw [← compl_iInter, ← he,compl_compl]
  have hh : {x | ∃ t : ℝ, (x,t) ∈ S ∧ (x,t) ∈ U} =
      ⋃ n, {x | ∃ t : ℝ, (x,t) ∈ S ∩ (A n)ᶜ} := by
    rw [he']
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨t,ht,n,hn⟩
      exact ⟨n,t,ht,hn⟩
    · rintro ⟨n,t,ht,hn⟩
      exact ⟨t,ht,n,hn⟩
  rw [hh]
  exact MeasurableSet.iUnion fun n => project_closed (hs.inter (hA n).isClosed_compl)

end BorelFlight

end Weyl

