module
public import TwoTermWeylLawLean.R9Ivrii.OneMarkField

/-! ## Recovering the initial line from a supported prefix and its final line -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q k : ℕ} {P : Path n} {L : Type} [Field L] {ι : R n →+* L}
    {F : Subfield L} {x : L}

theorem Supports.back (m : Supports ι F P q) : Supports ι F (P.back q) q := by
  refine ⟨m.constants,?_,?_⟩
  · intro i hi
    rw [P.back_contact hi]
    exact m.normals _ (by omega)
  · intro i hi
    rw [P.back_contact hi]
    exact m.offsets _ (by omega)

theorem Supports.unwind (h : Valid q P) (m : Supports ι F P q)
    (inj : Function.Injective ι) (hx : x ≠ 0)
    (hs : Scaled ι F x (P.u q)) (hp : Anchored ι F (P.p q) (P.u q)) :
    Scaled ι F x (P.u 0) ∧ Anchored ι F (P.p 0) (P.u 0) := by
  have hu := propagate_normals inj h.back m.back.normals hs (i := q) le_rfl
  have ha := m.back.anchor_at h.back inj hx hs hp q le_rfl
  simp only [Path.back,Nat.sub_self] at hu ha
  refine ⟨hu,?_⟩
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · exact ha
  rw [show q-(q-1) = 1 by omega,h.line 0 hq] at ha
  simpa only [neg_smul,add_neg_cancel_right] using ha.shift (-P.travel 0)

theorem fixed_one_support (h : Valid q P) (hk : k < q)
    (hr : ∀ r : ℝ, ι (C r) ∈ F)
    (hf : ∀ j, ∃ r : ℝ, (P.graph k).normal (P.p (k+1)) j = C r) :
    CoordsIn ι F ((P.graph k).normal (P.p (k+1))) ∧
    ι ((P.graph k).normal (P.p (k+1)) ⬝ᵥ P.p (k+1)) ∈ F := by
  have hs : FixedNormals (P.suffix k) 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hf
  have hm := hs.supports (h.suffix (i := k) hk) hr
  exact ⟨hm.normals 0 Nat.one_pos,hm.offsets 0 Nat.one_pos⟩

theorem one_jet_support {G : Graph n} {p : V n}
    (hp : CoordsIn ι F p) (hj : ∀ is, ι (G.jet p is) ∈ F) :
    CoordsIn ι F (G.normal p) ∧ ι (G.normal p ⬝ᵥ p) ∈ F := by
  have hn : CoordsIn ι F (G.normal p) := by
    intro j
    unfold Graph.normal
    cases G.axes.symm j with
    | none => simpa only [map_one] using F.one_mem
    | some i =>
      rw [map_neg]
      exact F.neg_mem (hj [i])
  exact ⟨hn,hn.dot hp⟩

end Ivrii.Formal
