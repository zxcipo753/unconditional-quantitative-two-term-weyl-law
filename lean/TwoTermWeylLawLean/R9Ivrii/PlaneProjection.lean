module
public import TwoTermWeylLawLean.R9Ivrii.RealChord
public import TwoTermWeylLawLean.R9Ivrii.CoupledValues

/-! ## In the plane each null coordinate determines the other one -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {L M : Type} [Field L] [Field M]
    {G H : Graph 1} {p r : V 1} {ι : R 1 →+* L} {E : Subfield L}
    {a b : Axis 1} {z : M}

def light (z : M) (a b : Axis 1) (x : Axis 1 → M) : M := x b - z * x a

theorem plane_axes (hab : a ≠ b) (k : Axis 1) : k = a ∨ k = b := by
  unfold Axis at *
  omega

theorem imaginaryBase_neg (E : Subfield L) (j : L →+* M) (z : M) :
    imaginaryBase E j (-z) = imaginaryBase E j z := by
  apply le_antisymm
  · exact insertRoot_le (le_insertRoot _ _) (Subfield.neg_mem _ (root_mem _ _))
  · apply insertRoot_le (le_insertRoot _ _)
    simpa only [neg_neg] using (insertRoot (E.map j) (-z)).neg_mem (root_mem _ _)

theorem plane_match {N : Type} [Field N] {x y : Axis 1 → M}
    (f g : M →+* N) (hab : a ≠ b) (he : f (light z a b x) = g (light z a b y)) :
    ∀ i, f (lightFront z a b x i) = g (lightFront z a b y i) := by
  rintro (_|k)
  · exact he
  · exact ((plane_axes hab k.val).elim k.2.1 k.2.2).elim

theorem RealChord.coupled (h : RealChord ι E G H p r)
    (hs : ChordSquare ι E G H p r) (j : L →+* M) (hab : a ≠ b) (hz : z ^ 2 = -1) :
    let X := fun k => j (ι (r k))
    let Y := fun k => j (ι (p k))
    Coupled (imaginaryBase E j z) (light z a b X) (light z a b Y)
      (light (-z) a b X) (light (-z) a b Y) := by
  intro X Y N _ _ f g he hm
  obtain ⟨B,hB,hk,hc⟩ := h.right
  have hh := (hs.projected h.inj h.incident hB hk hc j hab hz f g he (plane_match f g hab hm)).1
  have hv : ∀ k, f (X k) = g (Y k) := hh
  have ht : f z = g z := he _ (root_mem _ _)
  simp only [light,map_sub,map_neg,map_mul,hv,ht]

theorem RealChord.transcendental_light [CharZero L] [CharZero M]
    [Algebra L M] [Algebra.IsSeparable L M]
    (h : RealChord ι E G H p r) (hab : a ≠ b) (hz : z ^ 2 = -1) :
    let j := algebraMap L M
    let F := imaginaryBase E j z
    Transcendental F (light z a b (fun k => j (ι (r k)))) ∧
    Transcendental F (light z a b (fun k => j (ι (p k)))) := by
  obtain ⟨hx,hy⟩ := h.project hab (plane_axes hab _) (plane_axes hab _) hz
  exact ⟨hx.transcendental (.inl ()),hy.transcendental (.inl ())⟩

end Ivrii.Formal
