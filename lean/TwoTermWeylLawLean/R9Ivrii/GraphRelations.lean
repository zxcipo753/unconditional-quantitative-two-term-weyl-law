module
public import TwoTermWeylLawLean.R9Ivrii.DifferentialJoin

/-! ## The graph of a field embedding and compatible derivations -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {L M : Type} [Field L] [Field M] {E F H : Subfield L}
    {f : F →+* M} {x z : L} {u v : M}

def Rep (f : F →+* M) (x : L) (u : M) := ∃ hx : x ∈ F, f ⟨x,hx⟩ = u

namespace Rep

theorem unique (h : Rep f x u) (h' : Rep f x v) : u = v :=
  h.choose_spec.symm.trans h'.choose_spec

theorem eval (h : Rep f x u) (hx : x ∈ F) : f ⟨x,hx⟩ = u := h.choose_spec

theorem mem (h : Rep f x u) : x ∈ F := h.choose

theorem add (h : Rep f x u) (k : Rep f z v) : Rep f (x + z) (u + v) :=
  ⟨F.add_mem h.mem k.mem,(map_add f ⟨_,h.mem⟩ ⟨_,k.mem⟩).trans
    (congrArg₂ (· + ·) h.choose_spec k.choose_spec)⟩

theorem neg (h : Rep f x u) : Rep f (-x) (-u) :=
  ⟨F.neg_mem h.mem,(map_neg f ⟨_,h.mem⟩).trans (congrArg Neg.neg h.choose_spec)⟩

theorem sub (h : Rep f x u) (k : Rep f z v) : Rep f (x - z) (u - v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Rep f x u) (k : Rep f z v) : Rep f (x * z) (u * v) :=
  ⟨F.mul_mem h.mem k.mem,(map_mul f ⟨_,h.mem⟩ ⟨_,k.mem⟩).trans
    (congrArg₂ (· * ·) h.choose_spec k.choose_spec)⟩

theorem inv (h : Rep f x u) : Rep f x⁻¹ u⁻¹ :=
  ⟨F.inv_mem h.mem,(map_inv₀ f ⟨_,h.mem⟩).trans (congrArg Inv.inv h.choose_spec)⟩

theorem zero (f : F →+* M) : Rep f 0 0 := ⟨F.zero_mem,map_zero f⟩

theorem one (f : F →+* M) : Rep f 1 1 := ⟨F.one_mem,map_one f⟩

theorem self (f : F →+* M) (r : F) : Rep f (r : L) (f r) := ⟨r.2,rfl⟩

theorem through {g : E →+* M} (h : Rep g x u)
    (he : ∀ r : E, Rep f (r : L) (g r)) : Rep f x u := by
  obtain ⟨hx,rfl⟩ := h
  exact he ⟨x,hx⟩

theorem post (τ : M →+* M) (h : Rep f x u) : Rep (τ.comp f) x (τ u) :=
  ⟨h.mem,congrArg τ h.choose_spec⟩

theorem generated {S : Set L} (g : L →+* M) (he : ∀ z ∈ E, Rep f z (g z))
    (hs : ∀ z ∈ S, Rep f z (g z)) : ∀ z ∈ Formal.generated E S, Rep f z (g z) := by
  intro z hz
  change z ∈ IntermediateField.adjoin E S at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => exact he _ r.2
  | add x y _ _ h1 h2 => rw [map_add]; exact h1.add h2
  | mul x y _ _ h1 h2 => rw [map_mul]; exact h1.mul h2
  | inv x _ h1 => rw [map_inv₀]; exact h1.inv

end Rep

def Intertwines (f : F →+* M) (D : Derivation ℤ L L) (d : Derivation ℤ M M) :=
  ∀ r : F, Rep f (D r) (d (f r))

variable {D : Derivation ℤ L L} {d : Derivation ℤ M M}

theorem Intertwines.apply (h : Intertwines f D d) (hx : Rep f x u) : Rep f (D x) (d u) := by
  obtain ⟨hz,rfl⟩ := hx
  exact h ⟨x,hz⟩

theorem intertwined_generated {S : Set L} {g : generated E S →+* M}
    (he : ∀ x ∈ E, ∀ u, Rep g x u → Rep g (D x) (d u))
    (hs : ∀ x ∈ S, ∀ u, Rep g x u → Rep g (D x) (d u)) : Intertwines g D d := by
  rintro ⟨x,hx⟩
  change x ∈ IntermediateField.adjoin E S at hx
  change Rep g (D x) (d (g ⟨x,hx⟩))
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx _ ⟨_,rfl⟩
  | algebraMap r => exact he _ r.2 _ ⟨_,rfl⟩
  | add x y hx hy h1 h2 =>
    rw [map_add,show g ⟨x+y,_⟩ = _ from map_add g ⟨x,hx⟩ ⟨y,hy⟩,map_add]
    exact h1.add h2
  | mul x y hx hy h1 h2 =>
    rw [show g ⟨x*y,_⟩ = _ from map_mul g ⟨x,hx⟩ ⟨y,hy⟩,
      Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    exact ((Rep.self g ⟨x,hx⟩).mul h2).add ((Rep.self g ⟨y,hy⟩).mul h1)
  | inv x hx h1 =>
    rw [show g ⟨x⁻¹,_⟩ = _ from map_inv₀ g ⟨x,hx⟩,Derivation.leibniz_inv,
      Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,pow_two,pow_two]
    have ha := (Rep.self g ⟨x,hx⟩).inv
    exact (ha.mul ha).neg.mul h1

end Ivrii.Formal
