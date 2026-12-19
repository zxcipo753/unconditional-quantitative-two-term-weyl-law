module
public import TwoTermWeylLawLean.R9Ivrii.RayFrame
import Mathlib.Tactic.Ring

/-! ## The operators ∂aⱼ − y ∂bⱼ at the current mark, §1.4 -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n} {e : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] {ι : R n →+* L} {D : Vars n → Derivation ℤ L L}
    {W : Vars n → Weights n} {F : Subfield L}

def pencilOp (D : Vars n → Derivation ℤ L L) (y : L) (j : Fin n) : Derivation ℤ L L :=
  D (.inl j) - y • D (.inr j)

theorem pencilOp_apply (y z : L) (j : Fin n) :
    pencilOp D y j z = D (.inl j) z - y * D (.inr j) z := rfl

theorem pencilOp_frame (hD : ∀ i f, D i (ι f) = ι (vary (W i) f))
    (y : R n) (j : Fin n) (f : R n) :
    pencilOp D (ι y) j (ι f) = ι (vary (W (.inl j) - y • W (.inr j)) f) := by
  rw [pencilOp_apply,hD,hD,← map_mul,← map_sub]
  simp only [vary_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]

theorem speed_at_fixed_contact {w : Weights n}
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hs : ∀ i, vary w (c (.inr i)) + p (e none) * vary w (c (.inl i)) = 0) :
    variation w p = 0 := by
  have h0 : u (e none) ≠ 0 := fun he => hb (by rw [he,map_zero])
  have hn : G.normal p ⬝ᵥ u ≠ 0 := by
    rw [dotProduct_comm]
    exact fun he => ht (by rw [he,map_zero])
  apply parallel_zero h0 hn (variation_tangent hg w) (b := vary w (p (e none)))
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  cases j with
  | none => exact mul_comm _ _
  | some i =>
    simp only [Pi.smul_apply,variation,smul_eq_mul,(ha i).1,(ha i).2,map_add,
      Derivation.leibniz,eq_neg_of_add_eq_zero_left (hs i)]
    ring

theorem pencilOp_fixes (inj : Function.Injective ι)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hD : ∀ i f, D i (ι f) = ι (vary (W i) f))
    (hd : ∀ i j, D i (ι (c j)) = (Pi.single i 1 : Vars n → L) j) :
    let δ := pencilOp D (ι (p (e none)))
    (∀ k j, δ j (ι (p k)) = 0) ∧ (∀ is j, δ j (ι (G.jet p is)) = 0) := by
  let y := p (e none)
  let w := fun j : Fin n => W (.inl j) - y • W (.inr j)
  have hp (j : Fin n) : variation (w j) p = 0 := by
    apply speed_at_fixed_contact hg ht hb ha
    intro i
    apply inj
    rw [map_add,map_zero,map_mul,← pencilOp_frame hD y j,← pencilOp_frame hD y j]
    simp only [pencilOp_apply,hd,Pi.single_apply,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,ite_false,mul_zero,sub_zero,y]
    ring
  constructor
  · intro k j
    rw [pencilOp_frame hD,show vary (w j) (p k) = 0 from congrFun (hp j) k,map_zero]
  · intro is j
    rw [pencilOp_frame hD,variation_jet_zero hg (hp j),map_zero]

theorem pencilOp_stable (h : DiffClosed D F) {y : L}
    (hy : ∀ i, pencilOp D y i y = 0) :
    DiffClosed (pencilOp D y) (insertRoot F y) := by
  apply diffClosed_adjoin
  · intro i r
    rw [pencilOp_apply]
    exact (insertRoot F y).sub_mem (le_insertRoot F y (h _ _ r.2))
      ((insertRoot F y).mul_mem (root_mem _ _) (le_insertRoot F y (h _ _ r.2)))
  · intro i t ht
    rw [Set.mem_singleton_iff.mp ht,hy]
    exact (insertRoot F y).zero_mem

end Ivrii.Formal
