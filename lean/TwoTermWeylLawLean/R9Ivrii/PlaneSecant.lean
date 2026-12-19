module
public import TwoTermWeylLawLean.R9Ivrii.PlaneBilinear
public import TwoTermWeylLawLean.R9Ivrii.BilinearSecant
import Mathlib.Tactic.Ring

/-! ## Rationality of a second planar contact if the chord field contains its length -/

public section
noncomputable section
namespace Ivrii.Formal

variable {L : Type} [Field L] [CharZero L]
    {G H : Graph 1} {p r : V 1} {ι : R 1 →+* L} {E F : Subfield L}
    {a b : Axis 1} {m : L}

theorem RealChord.secant (h : RealChord ι E G H p r)
    (hs : ChordSquare ι E G H p r) (hab : a ≠ b) (hf : E ≤ F)
    (hm : m ∉ E) (hl : m ∈ F) (hp : ∀ k, ι (p k) ∈ F)
    (he : ι (r b) - ι (p b) = m * (ι (r a) - ι (p a)))
    (hn : ι (r a) - ι (p a) ≠ 0) : ι (r a) ∈ F := by
  let M := AlgebraicClosure L
  let j := algebraMap L M
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : M) (by decide : 0 < 2)
  let K := imaginaryBase E j z
  let U := imaginaryBase F j z
  let X := fun k => j (ι (r k))
  let Y := fun k => j (ι (p k))
  let s := j (ι (r a) - ι (p a))
  let u := light z a b Y
  let v := light (-z) a b Y
  have hk : K ≤ U := imaginaryBase_mono j hf z
  have h0 : z ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide)] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm
  have h1 : j m ∉ K := fun h' => hm (imaginary_descent j hz h.real h')
  have h2 : s ≠ 0 := fun h' => hn (j.injective (h'.trans (map_zero j).symm))
  have h3 : j m ∈ U := imaginaryBase_mem j z hl
  have h4 : z ∈ K := root_mem _ _
  have hy (k) : Y k ∈ U := imaginaryBase_mem j z (hp k)
  have hu : u ∈ U := U.sub_mem (hy b) (U.mul_mem (hk h4) (hy a))
  have hv : v ∈ U := U.sub_mem (hy b) (U.mul_mem (U.neg_mem (hk h4)) (hy a))
  have hx : X b - Y b = j m * s := by
    simpa only [X,Y,s,map_sub,map_mul] using congrArg j he
  have hy' : X a - Y a = s := (map_sub j _ _).symm
  have hU : light z a b X = u + (j m-z)*s := by
    unfold u light
    linear_combination hx - z * hy'
  have hV : light (-z) a b X = v + (j m+z)*s := by
    unfold v light
    linear_combination hx + z * hy'
  obtain ⟨A,ha,B,_,C,hc,D,hd,hd0,ht,ht'⟩ := h.bilinear hs hab hz
  rw [hU] at hd0 ht
  rw [hV] at ht
  have h5 : s ∈ U := bilinear_secant hk h4 h0 h1 h3 hu hv h2 ha hc hd hd0 ht ht'
  have h6 : ι (r a) - ι (p a) ∈ F := imaginary_descent j hz h.real h5
  simpa only [sub_add_cancel] using F.add_mem h6 (hp a)

end Ivrii.Formal
