module
public import TwoTermWeylLawLean.R9Ivrii.PairChordSquare
public import TwoTermWeylLawLean.R9Ivrii.InteriorRoot

/-! ## Theorem B for three arbitrary reflections in dimension at least three

No assumption of periodicity, positive travel, diagonally constant jets,
or an identity closing motion is imposed. -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {g : Motion n}

theorem formal_three_spatial (hn : 2 ≤ n) (h : Valid 3 P) (hi : IdentityOnLines 3 P g) :
    action 3 P g = 0 := by
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  by_contra hne
  obtain ⟨i,h0,hl,_,hx,_⟩ :=
    interior_root (q := 2) L (by omega) (by decide) h hi hne he ha
  obtain rfl : i = 1 := by omega
  have h1 := pair_root_plane L (by omega) (h.prefix (by decide)) he ha hc hx
  omega

end Ivrii.Formal
