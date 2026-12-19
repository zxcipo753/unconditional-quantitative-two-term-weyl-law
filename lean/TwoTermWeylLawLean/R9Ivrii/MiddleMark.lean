module
public import TwoTermWeylLawLean.R9Ivrii.ReversePath

/-! ## Recover a single missing tangent hyperplane at any position -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q k l : ℕ} {P : Path n} {g : Motion n}
    {L : Type} [Field L] {ι : R n →+* L} {F G : Subfield L} {x : L}

theorem Supports.enlarge (m : Supports ι F P q) (hle : F ≤ G) :
    Supports ι G P q where
  constants a := hle (m.constants a)
  normals i hi j := hle (m.normals i hi j)
  offsets i hi := hle (m.offsets i hi)

theorem Supports.middle (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (hk : k+1+l = q) (m : Supports ι F P k) (m' : Supports ι F (P.back q) l)
    (inj : Function.Injective ι) (hx : x ≠ 0) (hs : Scaled ι F x (P.u 0))
    (hp : Anchored ι F (P.p 0) (P.u 0)) : Supports ι F P q := by
  have hl : k < q := by omega
  have hr : l < q := by omega
  have vf := h.prefix hl.le
  have vb := h.back.prefix hr.le
  have hub : Scaled ι F x ((P.back q).u 0) := scaled_unrotate (u := P.u q) (g := g)
    m.constants (by rw [hi.1]; exact hs)
  have hpb : Anchored ι F ((P.back q).p 0) ((P.back q).u 0) :=
    hp.undo_motion (q := q) (P := P) m.constants hi
  have ha : Anchored ι F (P.p (k+1)) (P.u k) := by
    rw [h.line k hl]
    exact (m.anchor_at vf inj hx hs hp k le_rfl).shift _
  have hu := propagate_normals inj vf m.normals hs (i := k) le_rfl
  have hb : Anchored ι F ((P.back q).p (l+1)) ((P.back q).u l) := by
    rw [h.back.line l hr]
    exact (m'.anchor_at vb inj hx hub hpb l le_rfl).shift _
  have hv := propagate_normals inj vb m'.normals hub (i := l) le_rfl
  rw [P.back_contact hr,show q-(l+1) = k by omega] at hb
  change Anchored ι F (P.p (k+1)) (P.u (q-l)) at hb
  change Scaled ι F x (P.u (q-l)) at hv
  rw [show q-l = k+1 by omega] at hb hv
  obtain ⟨h1,h2⟩ := h.angle_ne hn k hl
  have hpoint := ha.intersection inj hb hu hv (h.unit k hl.le) (h.unit _ hl) hx h1 h2
  have hn' := normal_of_two_directions inj hx hu hv (h.transverse k hl) (h.reflection k hl)
  have hall (i : ℕ) (hi' : i < q) : CoordsIn ι F ((P.graph i).normal (P.p (i+1))) ∧
      ι ((P.graph i).normal (P.p (i+1)) ⬝ᵥ P.p (i+1)) ∈ F := by
    rcases lt_trichotomy i k with ht|rfl|ht
    · exact ⟨m.normals i ht,m.offsets i ht⟩
    · exact ⟨hn',hn'.dot hpoint⟩
    · have hh : q-(i+1) < l := by omega
      have H := m'.normals _ hh
      have J := m'.offsets _ hh
      rw [P.back_contact (show q-(i+1) < q by omega)] at H J
      simp only [Path.back,show q-(q-(i+1)+1) = i by omega] at H J
      exact ⟨H,J⟩
  exact ⟨m.constants,fun i hi' => (hall i hi').1,fun i hi' => (hall i hi').2⟩

end Ivrii.Formal
