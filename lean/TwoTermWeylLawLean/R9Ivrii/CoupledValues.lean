module
public import TwoTermWeylLawLean.R9Ivrii.FieldEqualizer

/-! ## Rationality from agreement under independently chosen embeddings -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {L : Type} [Field L] {F : Subfield L} {x y v w : L}

def Coupled (F : Subfield L) (x y v w : L) : Prop :=
  ∀ {M : Type} [Field M] [CharZero M] (f g : L →+* M),
    (∀ a ∈ F, f a = g a) → f x = g y → f v = g w

variable [CharZero L]

theorem align_values (hx : Transcendental F x) (hy : Transcendental F y) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (f g : L →+* M),
      (∀ a ∈ F, f a = g a) ∧ f x = g y := by
  have h1 : AlgebraicIndependent F (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have h2 : AlgebraicIndependent F (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨M,hm,hc,f,g,hfg,he⟩ := align h1 h2
  exact ⟨M,hm,hc,f,g,hfg,he ()⟩

theorem Coupled.rational (h : Coupled F x y v w)
    (hx : Transcendental F x) (hy : Transcendental F y) :
    v ∈ insertRoot F x := by
  obtain ⟨M,_,_,f,g,hfg,he⟩ := align_values hx hy
  let A := insertRoot F x
  have hm : f v ∈ A.map f := by
    apply equalizer
    intro N _ _ i j hij
    have hv := h f g hfg he
    have h0 (a) (ha : a ∈ A) : i (f a) = j (f a) :=
      hij _ (Subfield.mem_map.mpr ⟨_,ha,rfl⟩)
    have h1 : ∀ a ∈ F, (i.comp f) a = (j.comp g) a := fun a ha =>
      (h0 a (le_insertRoot _ _ ha)).trans (congrArg j (hfg a ha))
    have h2 : (i.comp f) x = (j.comp g) y :=
      (h0 x (root_mem _ _)).trans (congrArg j he)
    exact (h _ _ h1 h2).trans (congrArg j hv.symm)
  obtain ⟨t,ht,ht'⟩ := Subfield.mem_map.mp hm
  exact (f.injective ht') ▸ ht

end Ivrii.Formal
