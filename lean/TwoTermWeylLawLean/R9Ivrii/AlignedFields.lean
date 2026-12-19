module
public import TwoTermWeylLawLean.R9Ivrii.GenericEmbedding

/-! ## Embeddings identifying two independent coordinate families -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {I L : Type} [Field L] [CharZero L] {F : Subfield L}

theorem ambient_pair (h : F →+* L) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (f g : L →+* M),
      ∀ r : F, f r = g (h r) := by
  obtain ⟨M,hm,hc,g,ψ,_,hψ,_⟩ := free_embedding (show F ≤ ⊤ from le_top) h
  let k : L →+* (⊤ : Subfield L) :=
    (RingHom.id L).codRestrict _ (fun _ => Subfield.mem_top _)
  exact ⟨M,hm,hc,ψ.comp k,g,hψ⟩

theorem align {x y : I → L} (hx : AlgebraicIndependent F x) (hy : AlgebraicIndependent F y) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (f g : L →+* M),
      (∀ r ∈ F, f r = g r) ∧ ∀ i, f (x i) = g (y i) := by
  obtain ⟨h,hh⟩ := rational_rename hx hy
  obtain ⟨M,hm,hc,f,g,hfg⟩ := ambient_pair (F := generated F (range x)) h.toRingHom
  refine ⟨M,hm,hc,f,g,fun r hr => ?_,fun i => ?_⟩
  · exact (hfg ⟨_,le_generated _ _ hr⟩).trans (congrArg g (h.commutes ⟨r,hr⟩))
  · exact (hfg ⟨_,generated_mem _ (mem_range_self i)⟩).trans (congrArg g (hh i))

end Ivrii.Formal
