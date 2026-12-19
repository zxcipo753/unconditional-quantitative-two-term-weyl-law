module
public import TwoTermWeylLawLean.R9Ivrii.LevelChart

/-! ## Countable coverings by embedded hypersurface patches -/

public section
noncomputable section
open Filter Set TopologicalSpace
open scoped Topology ContDiff
namespace Ivrii

variable {d k : ℕ} {M S T : Set (State d)}

theorem Covered.mono (h : Covered k M T) (hs : S ⊆ T) : Covered k M S := by
  obtain ⟨U,p,hp,ht⟩ := h
  exact ⟨U,p,hp,hs.trans ht⟩

theorem covered_empty (k : ℕ) (M : Set (State d)) : Covered k M ∅ := by
  refine ⟨fun _ => ∅, fun _ _ => 0, fun i => ⟨⟨isOpen_empty, contDiffOn_empty,
    fun _ => 0, ?_,?_⟩,?_⟩, empty_subset _⟩
  all_goals intro _ h; exact h.elim

theorem Covered.iUnion {ι : Type} [Countable ι] {s : ι → Set (State d)}
    (h : ∀ i, Covered k M (s i)) : Covered k M (⋃ i, s i) := by
  cases isEmpty_or_nonempty ι with
  | inl h' => rw [iUnion_of_empty]; exact covered_empty _ _
  | inr h' =>
    choose U p hp hs using h
    obtain ⟨f,hf⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun j => U (f j).1 (f j).2,fun j => p (f j).1 (f j).2,fun _ => hp _ _,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs i hi)
    obtain ⟨a,ha⟩ := hf (i,j)
    exact mem_iUnion.mpr ⟨a,by simpa only [ha] using hj⟩

theorem Covered.of_local (h : ∀ x ∈ S, ∃ T ∈ 𝓝[S] x, Covered k M T) :
    Covered k M S := by
  choose! T hT ht using h
  obtain ⟨s,hs,hc,hu⟩ := countable_cover_nhdsWithin hT
  let _ := hc.to_subtype
  apply (Covered.iUnion (s := fun i : s => T i) (fun i => ht i (hs i.2))).mono
  simpa only [iUnion_subtype] using hu

theorem covered_image_local {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {U : Set X} {p : X → State d}
    (h : ∀ x ∈ U, ∃ T ∈ 𝓝[U] x, Covered k M (p '' T)) :
    Covered k M (p '' U) := by
  choose! T hT ht using h
  obtain ⟨s,hs,hc,hu⟩ := countable_cover_nhdsWithin hT
  let _ := hc.to_subtype
  apply (Covered.iUnion (s := fun i : s => p '' T i) (fun i => ht i (hs i.2))).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hu hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,mem_image_of_mem _ hxi⟩

theorem covered_patch {U : Set (E k)} {p : E k → State d}
    (hp : Patch ∞ U p) (hm : MapsTo p U M) : Covered k M (p '' U) := by
  refine ⟨fun _ => U,fun _ => p,fun _ => ⟨hp,hm⟩,fun y hy => ?_⟩
  exact mem_iUnion.mpr ⟨0,hy⟩

variable {l : ℕ} {U : Set (E k)} {p : E k → State d} {V : Set (E l)} {a : E l → E k}

theorem Patch.comp_smooth (hp : Patch ∞ U p) (ha : SmoothPatch V a)
    (h : MapsTo a V U) : Patch ∞ V (p ∘ a) := by
  obtain ⟨ho,hc,b,hb,hb'⟩ := hp
  obtain ⟨ho',hc',c,hd,hd'⟩ := ha
  refine ⟨ho',hc.comp hc' h,c ∘ b,fun x hx => ?_,fun x hx => ?_⟩
  · simp only [Function.comp_apply,hb (h hx),hd hx]
  · obtain ⟨W,hw,hw'⟩ := hb' _ (h hx)
    obtain ⟨Y,hy,hy'⟩ := hd' _ hx
    have hmem : b ⁻¹' Y ∈ 𝓝 (p (a x)) :=
      (hw'.contDiffAt hw).continuousAt.preimage_mem_nhds (by rw [hb (h hx)]; exact hy)
    exact ⟨W ∩ b ⁻¹' Y,inter_mem hw hmem,hy'.comp (hw'.mono inter_subset_left)
      (fun _ hy => hy.2)⟩

theorem Chart.lower {U' : Set (E (2*d-2))} {p' : E (2*d-2) → State d}
    {Ω : Set (E d)} {r : ℕ∞ω} (hp : Chart ∞ Ω U' p')
    (hle : r ≤ ∞) : Chart r Ω U' p' := by
  obtain ⟨⟨ho,hc,b,hb,hb'⟩,h⟩ := hp
  refine ⟨⟨ho,hc.of_le hle,b,hb,fun x hx => ?_⟩,h⟩
  obtain ⟨W,hw,hw'⟩ := hb' x hx
  exact ⟨W,hw,hw'.of_le hle⟩

end Ivrii
