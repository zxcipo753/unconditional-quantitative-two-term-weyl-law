module
public import TwoTermWeylLawLean.R9Ivrii.SliceConstants

/-! ## Point-coordinate independence over the constants of a slice

Apply first-integral descent in the complementary coordinates, including
the case of an empty complement. -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {n : ℕ} {L : Type} [Field L] {D : Vars n → Derivation ℤ L L} {c : Vars n → L}
  {E : Subfield L} {y : L}

structure LineSystem (D : Vars n → Derivation ℤ L L) (c : Vars n → L) (E : Subfield L) :
    Prop where
  comm : CommuteFamily D D
  coord : ∀ i j, D i (c j) = (Pi.single i 1 : Vars n → L) j
  mem : ∀ i, c i ∈ E
  stable : DiffClosed D E
  constants : stationary D ≤ E

namespace LineSystem

def slice (h : LineSystem D c E) (i : Fin n) : RayPlane L where
  A := D (.inl i)
  B := D (.inr i)
  a := c (.inl i)
  b := c (.inr i)
  commute := h.comm _ _
  Aa := by rw [h.coord,Pi.single_eq_same]
  Bb := by rw [h.coord,Pi.single_eq_same]
  Ab := by rw [h.coord,Pi.single_eq_of_ne (by simp)]
  Ba := by rw [h.coord,Pi.single_eq_of_ne (by simp)]

theorem base (h : LineSystem D c E) (i : Fin n) : (h.slice i).Base E :=
  ⟨h.mem _,h.mem _,h.stable _,h.stable _⟩

theorem slice_trans [CharZero L] (h : LineSystem D c E) (i : Fin n)
    (ht : Transcendental E y) (hy : ∀ j, pencilOp D y j y = 0)
    (hb : D (.inr i) y ≠ 0) :
    Transcendental (insertRoot (h.slice i).consts y) ((h.slice i).x y) := by
  let R := h.slice i
  let I := {j : Fin n // j ≠ i}
  let A (j : I) := D (.inl j.val)
  let B (j : I) := D (.inr j.val)
  let a (j : I) := c (.inl j.val)
  let b (j : I) := c (.inr j.val)
  let F := E ⊓ stationary (fun _ : Unit => R.B)
  have hC : DiffClosed D R.consts := by
    intro j z hz
    rw [R.consts_iff] at hz ⊢
    exact ⟨(h.comm (.inl i) j z).trans (by change D j (R.A z) = 0; rw [hz.1,map_zero]),
      (h.comm (.inr i) j z).trans (by change D j (R.B z) = 0; rw [hz.2,map_zero])⟩
  have h1 (j k : I) : A j (a k) = (Pi.single j 1 : I → L) k := by
    simp [A,a,h.coord,Pi.single_apply,show k.val = j.val ↔ k = j from Subtype.ext_iff.symm]
  have h2 (j k : I) : B j (b k) = (Pi.single j 1 : I → L) k := by
    simp [B,b,h.coord,Pi.single_apply,show k.val = j.val ↔ k = j from Subtype.ext_iff.symm]
  have h3 (j k : I) : A j (b k) = 0 := by simp [A,b,h.coord]
  have h4 (j k : I) : B j (a k) = 0 := by simp [B,a,h.coord]
  have hma (j : I) : a j ∈ R.consts := by
    rw [R.consts_iff]
    simp [R,slice,a,h.coord,j.2]
  have hmb (j : I) : b j ∈ R.consts := by
    rw [R.consts_iff]
    simp [R,slice,b,h.coord,j.2]
  have hk (z : L) (hz : z ∈ R.consts) (ha : z ∈ stationary A) (hd : z ∈ stationary B) :
      z ∈ F := by
    refine ⟨h.constants ?_,hz.2⟩
    rintro (j|j)
    · by_cases hj : j = i
      · subst j; exact hz.1 ()
      · exact ha ⟨j,hj⟩
    · by_cases hj : j = i
      · subst j; exact hz.2 ()
      · exact hd ⟨j,hj⟩
  have hs : DiffClosed (lineOp A B y) (insertRoot R.consts y) := by
    intro j
    exact pencilOp_stable hC hy j.val
  have hm : R.x y ∈ stationary (lineOp A B y) := by
    intro j
    have hfix (k) (hk : D (.inl j.val) (c k) = 0) (hk' : D (.inr j.val) (c k) = 0) :
        lineOp A B y j (c k) = 0 := by
      rw [lineOp_apply,hk,hk',mul_zero,sub_zero]
    have hau : lineOp A B y j R.a = 0 := hfix (.inl i)
      (by simp [h.coord,Ne.symm j.2]) (by simp [h.coord])
    have hbu : lineOp A B y j R.b = 0 := hfix (.inr i)
      (by simp [h.coord]) (by simp [h.coord,Ne.symm j.2])
    have hy' : lineOp A B y j y = 0 := hy j.val
    rw [RayPlane.x,map_add,Derivation.leibniz,hau,hbu,hy',smul_zero,smul_zero,add_zero,add_zero]
  have h0 := R.height_free (y := y) hb
  have hx := RayPlane.intercept_free (h.base i) ht
  apply transcendental_from_powers
  apply independent_constants (independent_powers hx) hs
  · exact fun k => (stationary (lineOp A B y)).pow_mem hm k
  exact fun _ hmem hfix => relative_integral_descent (A := A) (B := B) h0
    (fun j => hC (.inl j.val)) (fun j => hC (.inr j.val))
    (fun j k => h.comm _ _) (fun j k => h.comm _ _) (fun j k => h.comm _ _)
    h1 h2 h3 h4 (fun j => ⟨h.mem _,(hma j).2⟩) (fun j => ⟨h.mem _,(hmb j).2⟩)
    hma hmb hk (fun j => hy j.val) hmem hfix

theorem enlarged [CharZero L] (h : LineSystem D c E) (i : Fin n)
    (ht : Transcendental E y) (hy : ∀ j, pencilOp D y j y = 0)
    (hb : D (.inr i) y ≠ 0) :
    Transcendental (generated E ((h.slice i).consts : Set L)) y :=
  (h.base i).enlarged ht (hy i) ((h.slice i).height_free hb) (h.slice_trans i ht hy hb)

end LineSystem
end Ivrii.Formal
