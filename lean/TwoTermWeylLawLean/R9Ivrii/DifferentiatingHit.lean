module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicMark
public import TwoTermWeylLawLean.R9Ivrii.BackwardSupport
import Mathlib.Tactic.Ring

/-! ## Differentiating a transverse intersection on an unoriented line -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {I J L : Type} [Fintype J] [Field L] {F E : Subfield L}
    {D : I → Derivation ℤ L L}

theorem transverse_derivative (hF : DiffClosed D F) (hle : F ≤ E) (i : I)
    {p b v N : J → L} {t : L} (hb : ∀ j, b j ∈ F) (hv : ∀ j, v j ∈ F)
    (hp : ∀ j, p j ∈ E) (hn : ∀ j, N j ∈ E)
    (he : p = b + t • v) (ht : N ⬝ᵥ v ≠ 0) (hg : N ⬝ᵥ (D i ∘ p) = 0) :
    ∀ j, D i (p j) ∈ E := by
  have hm : N ⬝ᵥ v ∈ E := E.sum_mem fun j _ => E.mul_mem (hn j) (hle (hv j))
  have hd : t ∈ E := by
    have hh : N ⬝ᵥ p ∈ E := E.sum_mem fun j _ => E.mul_mem (hn j) (hp j)
    have hh' : N ⬝ᵥ b ∈ E := E.sum_mem fun j _ => E.mul_mem (hn j) (hle (hb j))
    have he' := E.div_mem (E.sub_mem hh hh') hm
    rw [he,dotProduct_add,dotProduct_smul,smul_eq_mul,add_sub_cancel_left,
      mul_div_cancel_right₀ _ ht] at he'
    exact he'
  let w := fun j => D i (b j) + t * D i (v j)
  have hw (j) : w j ∈ E := E.add_mem (hle (hF i _ (hb j)))
    (E.mul_mem hd (hle (hF i _ (hv j))))
  have h1 : D i ∘ p = w + D i t • v := by
    funext j
    simp only [Function.comp_apply,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      map_add,Derivation.leibniz,w]
    ring
  have h2 : D i t ∈ E := by
    have hh : N ⬝ᵥ w ∈ E := E.sum_mem fun j _ => E.mul_mem (hn j) (hw j)
    rw [h1,dotProduct_add,dotProduct_smul,smul_eq_mul] at hg
    rw [(eq_div_iff ht).mpr (eq_neg_of_add_eq_zero_right hg)]
    exact E.div_mem (E.neg_mem hh) hm
  intro j
  change (D i ∘ p) j ∈ E
  rw [h1,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact E.add_mem (hw j) (E.mul_mem h2 (hle (hv j)))

variable {n : ℕ} {p u : V n} {G : Graph n} {ι : R n →+* L} {x : L}
    {w : Weights n}

theorem derivative_hit (i : I) (hD : ∀ f, D i (ι f) = ι (vary w f)) (hF : DiffClosed D F)
    (hle : F ≤ E) (inj : Function.Injective ι) (hg : G.Incident p)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hb : Anchored ι F p u) (hs : Scaled ι F x u) (hx : x ≠ 0)
    (hp : CoordsIn ι E p) (hn : CoordsIn ι E (G.normal p)) :
    ∀ j, D i (ι (p j)) ∈ E := by
  obtain ⟨t,ht'⟩ := hb
  let N := G.normal p
  let v := fun j => x * ι (u j)
  apply transverse_derivative (p := ι ∘ p) (b := ι ∘ (p+t • u)) (v := v)
    (N := ι ∘ N) (t := -(ι t / x)) hF hle i ht' hs hp hn
  · funext j
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,v,map_add,map_mul,
      neg_mul,← mul_assoc,div_mul_cancel₀ _ hx,add_neg_cancel_right]
  · have h0 : ι (u ⬝ᵥ N) ≠ 0 :=
      fun hz => ht (by rw [inj (hz.trans (map_zero ι).symm),map_zero])
    have he : (ι ∘ N) ⬝ᵥ v = x * ι (u ⬝ᵥ N) := by
      rw [dotProduct_comm u N]
      simp only [dotProduct,v,Function.comp_apply,map_sum,map_mul,Finset.mul_sum,
        mul_left_comm x]
    exact he.trans_ne (mul_ne_zero hx h0)
  · simpa only [dotProduct,Function.comp_apply,hD,map_sum,map_mul,map_zero,variation,N]
      using congrArg ι (variation_tangent hg w)

end Ivrii.Formal
