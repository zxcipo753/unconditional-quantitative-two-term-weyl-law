module
public import TwoTermWeylLawLean.R9Ivrii.MinimalPair

/-! ## Intersection after adjoining a common transcendental -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L : Type} [Field L] {M K H : Subfield L} {y z : L} {p q : L[X]}

theorem LeastPair.over (h : LeastPair M y z p q) (ht : Transcendental M y)
    (hle : K ≤ M) (hk : z ∈ insertRoot K y) : Over K p ∧ Over K q := by
  obtain ⟨π,hπ,he⟩ := field_projection K
  obtain ⟨hp,hq,hm,hz,hmin⟩ := h
  have hv := projected_pair ht hle hp hq hz hk π
  have hi := hp.sub ((coeffMap_image π hπ p).mono hle)
  have hj := hq.sub ((coeffMap_image π hπ q).mono hle)
  have hd : z * (q - coeffMap π.toAddMonoidHom q).eval y =
      (p - coeffMap π.toAddMonoidHom p).eval y := by rw [eval_sub,eval_sub,mul_sub,hz,hv]
  have hq' : q - coeffMap π.toAddMonoidHom q = 0 := by
    by_contra hn
    exact (projection_cancel π he hm hn).not_ge (hmin _ _ hi hj hn hd)
  rw [hq',eval_zero,mul_zero] at hd
  exact ⟨(sub_eq_zero.mp (hi.eval_trans ht hd.symm)).symm ▸ coeffMap_image π hπ p,
         (sub_eq_zero.mp hq').symm ▸ coeffMap_image π hπ q⟩

theorem rational_intersection (ht : Transcendental M y) (hK : K ≤ M) (hH : H ≤ M)
    (hk : z ∈ insertRoot K y) (hh : z ∈ insertRoot H y) :
    z ∈ insertRoot (K ⊓ H) y := by
  have hm : z ∈ insertRoot M y :=
    insertRoot_le (hK.trans (le_insertRoot M y)) (root_mem M y) hk
  obtain ⟨p,q,h⟩ := least_pair hm
  obtain ⟨hp,hq⟩ := h.over ht hK hk
  obtain ⟨hp',hq'⟩ := h.over ht hH hh
  exact rational_mem (fun i => ⟨hp i,hp' i⟩) (fun i => ⟨hq i,hq' i⟩)
    (h.2.1.eval_ne ht h.2.2.1.ne_zero) h.2.2.2.1

end Ivrii.Formal
