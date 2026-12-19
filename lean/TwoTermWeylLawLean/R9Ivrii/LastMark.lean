module
public import TwoTermWeylLawLean.R9Ivrii.FieldLines
import Mathlib.Tactic.Ring

/-! ## Recovering the final contact from the preceding tangent data

On an oriented identity the final ray, as an unoriented line, is
known by undoing the fixed affine isometry. The other line at the
last contact is known from the prefix. The two lines are generically
nonparallel, even when their central values coincide. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {p u v : V n}
    {L : Type} [Field L] {ι : R n →+* L} {F : Subfield L} {x : L}

theorem scaled_unrotate (hc : ∀ a : ℝ, ι (C a) ∈ F)
    (hu : Scaled ι F x (g.rotate u)) : Scaled ι F x u := by
  intro i
  have he : g.rotate u ⬝ᵥ g.rotate (Pi.single i 1) = u i := by
    rw [g.rotate_dot,dotProduct_single_one]
  rw [← he]
  apply scaled_dot hu
  intro j
  change ι ((g.O.map C) j ⬝ᵥ Pi.single i 1) ∈ F
  rw [dotProduct_single_one,Matrix.map_apply]
  exact hc _

theorem coords_unrotate (hc : ∀ a : ℝ, ι (C a) ∈ F)
    (hp : CoordsIn ι F (g.rotate p)) : CoordsIn ι F p := by
  have hh : Scaled ι F 1 (g.rotate p) := fun i => by rw [one_mul]; exact hp i
  intro i
  simpa only [one_mul] using scaled_unrotate hc hh i

theorem Anchored.undo_motion (hc : ∀ a : ℝ, ι (C a) ∈ F)
    (hi : IdentityOnLines q P g) (hp : Anchored ι F (P.p 0) (P.u 0)) :
    Anchored ι F (P.p q) (P.u q) := by
  obtain ⟨s,hs⟩ := hi.2
  obtain ⟨t,ht⟩ := hp
  have ht' := ht.sub (show CoordsIn ι F g.shift from fun j => hc (g.t j))
  refine ⟨s+t,coords_unrotate (g := g) hc ?_⟩
  rw [hs,add_assoc,← add_smul,add_right_comm,add_sub_cancel_right] at ht'
  rw [g.rotate_add,g.rotate_smul,hi.1]
  exact ht'

theorem Supports.anchor_at (h : Valid q P) (m : Supports ι F P q)
    (inj : Function.Injective ι) (hx : x ≠ 0) (hs : Scaled ι F x (P.u 0))
    (hp : Anchored ι F (P.p 0) (P.u 0)) (i : ℕ) (hi : i ≤ q) :
    Anchored ι F (P.p i) (P.u i) := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    have ha : Anchored ι F (P.p (i+1)) (P.u i) := by
      rw [h.line i hi]
      exact (ih (Nat.le_of_succ_le hi)).shift _
    have hu := propagate_normals inj h m.normals hs (Nat.le_of_succ_le hi)
    exact (ha.hit inj hu (h.unit i (by omega)) hx (m.normals i hi)
      (m.offsets i hi) (h.transverse i hi)).anchor _

theorem normal_of_two_directions {G : Graph n}
    (inj : Function.Injective ι) (hx : x ≠ 0) (hu : Scaled ι F x u) (hv : Scaled ι F x v)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hr : (G.normal p ⬝ᵥ G.normal p) • (u - v) =
      (2 * (u ⬝ᵥ G.normal p)) • G.normal p) : CoordsIn ι F (G.normal p) := by
  let N := G.normal p
  let i := G.axes none
  have hi : N i = 1 := by simp [N,i,Graph.normal]
  have hd (j : Axis n) : x * ι (u j - v j) ∈ F := by
    rw [map_sub,mul_sub]
    exact F.sub_mem (hu j) (hv j)
  have he (j : Axis n) : (N ⬝ᵥ N) * (u j - v j) = 2 * (u ⬝ᵥ N) * N j :=
    congrFun hr j
  have hh := he i
  rw [hi,mul_one] at hh
  have hn : u ⬝ᵥ N ≠ 0 := fun hz => ht ((congrArg constantCoeff hz).trans (map_zero _))
  have h0 := hh.trans_ne (mul_ne_zero series_two_ne hn)
  have h1 : ι (u i - v i) ≠ 0 :=
    fun hz => right_ne_zero_of_mul h0 (inj (hz.trans (map_zero ι).symm))
  intro j
  have h2 : u j - v j = (u i - v i) * N j := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul h0)
    rw [he,← mul_assoc,hh]
  have hm := F.div_mem (hd j) (hd i)
  rw [h2,map_mul,← mul_assoc,mul_div_cancel_left₀ _ (mul_ne_zero hx h1)] at hm
  exact hm

theorem Supports.close (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (m : Supports ι F P q)
    (inj : Function.Injective ι) (hx : x ≠ 0) (hs : Scaled ι F x (P.u 0))
    (hp : Anchored ι F (P.p 0) (P.u 0)) : Supports ι F P (q+1) := by
  have hv := h.prefix (Nat.le_succ q)
  have hq := Nat.lt_succ_self q
  have ha := m.anchor_at hv inj hx hs hp q le_rfl
  have hb : Anchored ι F (P.p (q+1)) (P.u q) := by rw [h.line q hq]; exact ha.shift _
  have hc := hp.undo_motion m.constants hi
  have hu := propagate_normals inj hv m.normals hs (i := q) le_rfl
  have hw := scaled_unrotate (u := P.u (q+1)) (g := g) (x := x) m.constants (by rw [hi.1]; exact hs)
  obtain ⟨h1,h2⟩ := h.angle_ne hn q hq
  have hm := hb.intersection inj hc hu hw (h.unit q hq.le) (h.unit (q+1) le_rfl) hx h1 h2
  have hN := normal_of_two_directions inj hx hu hw (h.transverse q hq) (h.reflection q hq)
  refine ⟨m.constants,?_,?_⟩
  · intro i hi'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hil | rfl
    · exact m.normals i hil
    · exact hN
  · intro i hi'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hil | rfl
    · exact m.offsets i hil
    · exact hN.dot hm

end Ivrii.Formal
