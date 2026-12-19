module
public import TwoTermWeylLawLean.R9Ivrii.PhysicalCycle
public import TwoTermWeylLawLean.R9Ivrii.TriangleCycle
import Mathlib.Tactic.Module

/-! ## Period three for all smooth bounded tables

This part does not assume Theorem B. The argument excludes infinite
order contact and gives the dimension bounds, covers and nullities
for the period-three set. It does not claim an optimal finite order. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace Ivrii

variable {d q : ℕ} {Ω : Set (E d)} {z : State d}

theorem detected_three (hd : 2 ≤ d) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 3) :
    ∃ k, Detected Ω 3 z k := by
  cases d with
  | zero => omega
  | succ n =>
    by_contra hn
    obtain ⟨P,hP,hu,hp,ht⟩ := flat_return_cycle h (by decide) hz hn
    exact Formal.no_positive_triangle (by omega) hP hu hp ht

theorem Domain.three_dimensions (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    dimH (fixed Ω 3) ≤ ((2*d-3 : ℕ) : ℝ≥0∞) ∧
    dimH (suspend Ω (fixed Ω 3)) ≤ ((2*d-2 : ℕ) : ℝ≥0∞) := by
  have hb := fixed_bounds Ω 3 (fun _ hz => detected_three hd h hz)
  exact ⟨hb.1,hb.flow.trans (Nat.cast_le.mpr (by omega))⟩

theorem Domain.three_covers (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    Covered (2*d-3) (sectionSpace Ω) (fixed Ω 3) ∧
    Covered (2*d-2) (phase Ω) (suspend Ω (fixed Ω 3)) := by
  have hc := fixed_cover (q := 3) h (fun _ hz => detected_three hd h hz)
  refine ⟨hc,?_⟩
  rw [show 2*d-2 = 2*d-3+1 by omega]
  exact hc.flow_cover h (fun _ hz => (hz.1.2 0 (by decide)).1)

theorem Domain.three_null (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    sectionMeasure Ω (fixed Ω 3) = 0 ∧ flowMeasure Ω (suspend Ω (fixed Ω 3)) = 0 :=
  ⟨section_null_of_dim hd (h.three_dimensions hd).1,flow_null_of_dim hd (h.three_dimensions hd).2⟩

theorem planar_three (Ω : Set (E 2)) (h : Domain ∞ Ω) :
    sectionMeasure Ω (fixed Ω 3) = 0 ∧ flowMeasure Ω (suspend Ω (fixed Ω 3)) = 0 :=
  h.three_null (by decide)

theorem spatial_three (Ω : Set (E 3)) (h : Domain ∞ Ω) :
    sectionMeasure Ω (fixed Ω 3) = 0 ∧ flowMeasure Ω (suspend Ω (fixed Ω 3)) = 0 :=
  h.three_null (by decide)

theorem theoremA_iff_from_four :
    TheoremA ↔ ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (E d), Domain ∞ Ω →
      ∀ q : ℕ, 4 ≤ q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k := by
  rw [theoremA_iff_detection]
  refine ⟨fun h d hd Ω hΩ q hq => h d hd Ω hΩ q (by omega),?_⟩
  intro hb d hd Ω h q hq z hz
  rcases Nat.eq_or_lt_of_le hq with he|he
  · subst q
    exact detected_three hd h hz
  · exact hb d hd Ω h q he z hz

theorem next_fixed (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q) :
    B Ω z ∈ fixed Ω q := by
  refine ⟨⟨(hz.1.2 0 hq).next h hz.1.1.2.1,?_⟩,?_⟩
  · intro i hi
    rw [← Function.iterate_succ_apply]
    rcases Nat.eq_or_lt_of_le (show i.succ ≤ q from hi) with he|he
    · rw [he,hz.2]
      exact hz.1.2 0 hq
    · exact hz.1.2 i.succ he
  · rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',hz.2]

theorem Domain.nullity_iff_section (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    IvriiNull Ω ↔ sectionMeasure Ω (periodic Ω) = 0 := by
  refine ⟨And.left,fun hn => ⟨hn,?_⟩⟩
  have hs : periodic Ω ⊆ sectionSpace Ω := by
    intro z hz
    obtain ⟨q,hq⟩ := mem_iUnion.mp hz
    exact hq.1.1
  apply Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  apply measure_mono_null _ (incoming_sweep_null hd h hs hn)
  rintro _ ⟨z,hz,t,_,rfl⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp hz
  have hB : B Ω z ∈ periodic Ω := mem_iUnion.mpr ⟨q,next_fixed h (Nat.succ_pos q) hq⟩
  refine ⟨(along (z,flight Ω z),t-flight Ω z),
    ⟨⟨B Ω z,hB,incoming_bounce h (hq.1.2 0 (Nat.succ_pos q))⟩,mem_univ _⟩,?_⟩
  simp only [along,ray,pos_state,vel_state]
  congr 1
  module

theorem ivriiIn_iff_from_four (hd : 2 ≤ d) :
    IvriiIn d ↔ ∀ Ω : Set (E d), Domain ∞ Ω → ∀ q : ℕ, 4 ≤ q → sectionMeasure Ω (fixed Ω q) = 0 := by
  constructor
  · intro hn Ω h q hq
    apply measure_mono_null _ (hn Ω h).1
    intro z hz
    exact mem_iUnion.mpr ⟨q-1,by rwa [show q-1+1=q by omega]⟩
  · intro hn Ω h
    apply (h.nullity_iff_section hd).mpr
    apply measure_iUnion_null
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 4 ≤ i+1 by omega) with rfl|rfl|rfl|hi
    · rw [show 0+1 = 1 from rfl,fixed_one_empty,measure_empty]
    · exact (h.two_null hd).1
    · exact (h.three_null hd).1
    · exact hn Ω h _ hi

end Ivrii
