module
public import TwoTermWeylLawLean.R9Ivrii.GenericFold

/-! ## Transporting a transcendental element and varying the constants -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {L M I : Type} [Field L] [Field M] {K F : Subfield L} {x y : L}

theorem image_independent (f : L →+* M) {v : I → L} (h : LinearIndependent K v) :
    LinearIndependent (K.map f) (f ∘ v) := by
  apply linearIndependent_iff'.mpr
  intro s b hb j hj
  have hex (i) : ∃ c : K, f c = (b i : M) := by
    obtain ⟨r,hr,he⟩ := Subfield.mem_map.mp (b i).2
    exact ⟨⟨r,hr⟩,he⟩
  choose c hc using hex
  have he : ∑ i ∈ s, c i • v i = 0 := by
    change ∑ i ∈ s, (c i : L) * v i = 0
    apply f.injective
    simp only [map_sum,map_mul,map_zero,hc]
    exact hb
  apply Subtype.ext
  rw [← hc j,linearIndependent_iff'.mp h s c he j hj,Subfield.coe_zero,map_zero,Subfield.coe_zero]

theorem image_transcendental (f : L →+* M) (h : Transcendental K x) :
    Transcendental (K.map f) (f x) := by
  apply transcendental_from_powers
  simpa only [Function.comp_def,map_pow] using image_independent f (independent_powers h)

theorem map_root (f : L →+* M) :
    (insertRoot K y).map f = insertRoot (K.map f) (f y) := by
  apply le_antisymm
  · apply Subfield.map_le_iff_le_comap.mpr
    apply insertRoot_le
    · exact fun r hr => Subfield.mem_comap.mpr
        (le_insertRoot _ _ (Subfield.mem_map.mpr ⟨r,hr,rfl⟩))
    · exact Subfield.mem_comap.mpr (root_mem _ _)
  · apply insertRoot_le
    · rintro _ ⟨z,hz,rfl⟩
      exact Subfield.mem_map.mpr ⟨z,le_insertRoot K y hz,rfl⟩
    · exact Subfield.mem_map.mpr ⟨y,root_mem _ _,rfl⟩

theorem constants_transfer {D : I → Derivation ℤ L L}
    (hle : K ≤ F) (hd : DiffClosed D F)
    (hc : ∀ z ∈ F, (∀ i, D i z = 0) → z ∈ K)
    (hx : Transcendental K x) (hm : x ∈ F) :
    Transcendental (generated K (stationary D : Set L)) x :=
  transcendental_from_powers (independent_extension hle hd hc (independent_powers hx)
    (fun i => F.pow_mem hm i))

theorem constant_pair {D : I → Derivation ℤ L L} {C : Subfield L}
    (hle : K ≤ F) (hd : DiffClosed D F)
    (hc : ∀ z ∈ F, (∀ i, D i z = 0) → z ∈ K)
    (hy : Transcendental K y) (hx : Transcendental (insertRoot K y) x)
    (hm : y ∈ F) (hn : x ∈ F) (hC : C ≤ stationary D) :
    Transcendental C y ∧ Transcendental (insertRoot C y) x := by
  have h1 := constants_transfer hle hd hc hy hm
  have h2 := constants_transfer (insertRoot_le hle hm) hd
    (fun z hz he => le_insertRoot K y (hc z hz he)) hx hn
  exact ⟨fun he => h1 (algebraic_mono (fun _ hr => generated_mem _ (hC hr)) he),
    fun he => h2 (algebraic_mono (insertRoot_le (fun _ hr => generated_mem _ (hC hr))
      (le_generated _ _ (root_mem _ _))) he)⟩

end Ivrii.Formal
