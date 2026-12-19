module
public import TwoTermWeylLawLean.R9Ivrii.Pullback

/-! ## First or later grazing, §1.1 and §18.3

Only the regular prefix is iterated. At the first grazing contact the
trajectory stops. Finite-time accumulation without grazing is treated
as a separate set in accordance with the flow statement. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Ivrii

variable {d r k : ℕ} {Ω : Set (E d)} {z : State d} {S : Set (State d)}

def GrazesAt (Ω : Set (E d)) (k : ℕ) (z : State d) : Prop :=
  (∀ i < k, Transverse Ω ((B Ω)^[i] z)) ∧ First Ω ((B Ω)^[k] z) ∧
    ⟪normal Ω (impact Ω ((B Ω)^[k] z)),vel ((B Ω)^[k] z)⟫ = 0

def sectionGrazing (Ω : Set (E d)) (k : ℕ) :=
  {z | z ∈ sectionSpace Ω ∧ GrazesAt Ω k z}

def grazes (Ω : Set (E d)) := {z | z ∈ phase Ω ∧ ∃ k, GrazesAt Ω k z}

def through (S : Set (State d)) := along '' (S ×ˢ (univ : Set ℝ))

theorem GrazesAt.succ (hg : GrazesAt Ω (k+1) z) :
    Transverse Ω z ∧ GrazesAt Ω k (B Ω z) := by
  refine ⟨hg.1 0 (Nat.succ_pos k),fun i hi => ?_,?_⟩
  · rw [← Function.iterate_succ_apply]
    exact hg.1 _ (Nat.succ_lt_succ hi)
  · rw [← Function.iterate_succ_apply]
    exact hg.2

theorem GrazesAt.tangent (hg : GrazesAt Ω 0 z) (hv : ‖vel z‖ = 1) :
    along (z,flight Ω z) ∈ tangentStates Ω :=
  ⟨hg.2.1.1.2,hv,hg.2.2⟩

theorem section_grazing_bounds (h : Domain ∞ Ω) (k : ℕ) :
    DimensionBounds (2*d-3) (sectionGrazing Ω k) := by
  induction k with
  | zero =>
    apply (h.tangent_bounds.transverseEnds h).mono
    exact fun _ hz => back_endpoint hz.1 (hz.2.tangent hz.1.2.1)
  | succ k ih =>
    apply (ih.previous h).mono
    rintro z ⟨hz,hg⟩
    obtain ⟨ht,hg'⟩ := hg.succ
    exact previous_mem h hz ht ⟨ht.next h hz.2.1,hg'⟩

theorem section_grazing_null (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    sectionMeasure Ω (⋃ k, sectionGrazing Ω k) = 0 :=
  section_null_of_dim hd (DimensionBounds.iUnion (section_grazing_bounds h)).1

theorem DimensionBounds.through (hs : DimensionBounds r S) :
    dimH (through S) ≤ ((r+1 : ℕ) : ℝ≥0∞) :=
  ((along_smooth.differentiable (by simp)).differentiableOn.dimH_image_le).trans hs.2

theorem through_back {t : ℝ} (h : along (z,t) ∈ S) : z ∈ through S :=
  ⟨(along (z,t),-t),⟨h,mem_univ _⟩,along_back z t⟩

theorem flow_grazing_dim (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    dimH (grazes Ω) ≤ ((2*d-2 : ℕ) : ℝ≥0∞) := by
  let S := ⋃ k, sectionGrazing Ω k
  have hs : DimensionBounds (2*d-3) S := DimensionBounds.iUnion (section_grazing_bounds h)
  have hi := (hs.mono (T := S ∩ sectionSpace Ω) inter_subset_left).image
    ((incoming_smooth h).mono inter_subset_right)
  have he : grazes Ω ⊆ through (tangentStates Ω) ∪ through (incoming Ω '' (S ∩ sectionSpace Ω)) := by
    rintro z ⟨hz,k,hg⟩
    cases k with
    | zero => exact Or.inl (through_back (hg.tangent hz.2))
    | succ k =>
      obtain ⟨ht,hg'⟩ := hg.succ
      have hb := ht.next h hz.2
      have hm : B Ω z ∈ S := mem_iUnion.mpr ⟨k,hb,hg'⟩
      exact Or.inr (through_back (t := flight Ω z) ⟨_,⟨hm,hb⟩,incoming_bounce h ht⟩)
  apply (dimH_mono he).trans
  rw [dimH_union,show 2*d-2 = 2*d-3+1 by omega]
  exact max_le h.tangent_bounds.through hi.through

def reverseVel (z : State d) := state (pos z) (-vel z)

theorem reverseVel_smooth : ContDiff ℝ ∞ (reverseVel (d := d)) :=
  WithLp.contDiff_toLp.comp (pos_smooth.prodMk vel_smooth.neg)

theorem reverseVel_phase (hz : z ∈ phase Ω) : reverseVel z ∈ phase Ω :=
  ⟨hz.1,(norm_neg (vel z)).trans hz.2⟩

theorem reverseVel_twice (z : State d) : reverseVel (reverseVel z) = z := by
  simp [reverseVel]

theorem grazing_both_null (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    flowMeasure Ω (grazes Ω ∪ reverseVel '' grazes Ω) = 0 := by
  apply flow_null_of_dim hd
  rw [dimH_union]
  exact max_le (flow_grazing_dim hd h)
    ((reverseVel_smooth.differentiable (by simp)).differentiableOn.dimH_image_le.trans
      (flow_grazing_dim hd h))

def Accumulates (Ω : Set (E d)) (z : State d) : Prop :=
  (∀ i : ℕ, Transverse Ω ((B Ω)^[i] z)) ∧ Summable (fun i => flight Ω ((B Ω)^[i] z))

def accumulations (Ω : Set (E d)) :=
  {z | z ∈ phase Ω ∧ (Accumulates Ω z ∨ Accumulates Ω (reverseVel z))}

theorem exceptional_decomposition (Ω : Set (E d)) :
    exceptional Ω = (grazes Ω ∪ reverseVel '' grazes Ω) ∪ accumulations Ω := by
  ext z
  constructor
  · rintro ⟨hz,(hg|ha)|(hg|ha)⟩
    · exact Or.inl (Or.inl ⟨hz,hg⟩)
    · exact Or.inr ⟨hz,Or.inl ha⟩
    · exact Or.inl (Or.inr ⟨_,⟨reverseVel_phase hz,hg⟩,reverseVel_twice z⟩)
    · exact Or.inr ⟨hz,Or.inr ha⟩
  · rintro ((⟨hz,hg⟩|⟨y,⟨hy,hg⟩,rfl⟩)|⟨hz,ha|ha⟩)
    · exact ⟨hz,Or.inl (Or.inl hg)⟩
    · refine ⟨reverseVel_phase hy,Or.inr ?_⟩
      change SingularForward Ω (reverseVel (reverseVel y))
      rw [reverseVel_twice]
      exact Or.inl hg
    · exact ⟨hz,Or.inl (Or.inr ha)⟩
    · exact ⟨hz,Or.inr (Or.inr ha)⟩

theorem exceptional_null_iff (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    flowMeasure Ω (exceptional Ω) = 0 ↔ flowMeasure Ω (accumulations Ω) = 0 := by
  rw [exceptional_decomposition,measure_union_null_iff,and_iff_right (grazing_both_null hd h)]

theorem theoremA_reduction :
    TheoremA ↔ ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (E d), Domain ∞ Ω →
      (∀ q : ℕ, 3 ≤ q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k) ∧
      flowMeasure Ω (accumulations Ω) = 0 := by
  rw [theoremA_iff]
  exact forall_congr' fun _ => forall_congr' fun hd => forall_congr' fun _ =>
    forall_congr' fun h => and_congr_right' (exceptional_null_iff hd h)

end Ivrii
