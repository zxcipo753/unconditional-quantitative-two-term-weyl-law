module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.UltraTrunc

/-! # Embedding series into fields with the finite real point property -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def InModel (R : Type) [CommRing R] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
    (φ : R →+* F), Function.Injective φ ∧ CrossRoot F ∧ RealBase F

theorem series_model (hr : CrossRoot K) (hp : RealBase K) : InModel (PowerSeries K) := by
  obtain ⟨L,_,_,_,f,s,h,hr',hp'⟩ := large_scale K
  let g := (diag L (hyperfilter ℕ)).comp f
  have hg : s.next.Inside g.fieldRange := by
    intro x hx
    obtain ⟨a,rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact s.next_bound (fun _ => f a) (fun _ => h a)
  have hc := ultra_cross (hyperfilter ℕ) (hr' hr)
  have hb := s.approx_bound f h
  have hm := s.approx_mul f h
  obtain ⟨φ,hφ⟩ := Scale.exact_map hg hc (s.approx f) hb (s.approx_one f)
    (s.approx_add f) hm (parameter_test _ _ hb hm (s.approx_pow f))
  exact ⟨NextField L,inferInstance,inferInstance,inferInstance,φ,hφ,hc,
    ultra_base (hyperfilter ℕ) (hp' hp)⟩

variable {R S : Type} [CommRing R] [CommRing S]

theorem InModel.pull (h : InModel R) (φ : S →+* R) (hφ : Function.Injective φ) :
    InModel S := by
  obtain ⟨F,_,_,_,f,hf,hr,hp⟩ := h
  exact ⟨F,inferInstance,inferInstance,inferInstance,f.comp φ,hf.comp hφ,hr,hp⟩

theorem InModel.series (h : InModel R) : InModel (PowerSeries R) := by
  obtain ⟨F,_,_,_,f,hf,hr,hp⟩ := h
  exact (series_model hr hp).pull _ (PowerSeries.map_injective f hf)

end Ivrii.AppendixA.Diff
