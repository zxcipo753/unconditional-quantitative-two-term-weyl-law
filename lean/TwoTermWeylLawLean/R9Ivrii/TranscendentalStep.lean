module
public import TwoTermWeylLawLean.R9Ivrii.PencilAlgebraic

/-! ## The transcendental alternative of §1.4 in the actual optical tower

Transcendence of any one coordinate suffices. The preceding field is
relatively algebraically closed in the extension by the position and
all individual jets. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n} {k : Axis n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem transcendental_step (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    Transcendental F (ι (P.p (q+1) k)) →
      ∀ x ∈ pathField ℝ ι c (q+1) P, IsAlgebraic F x → x ∈ F := by
  intro ι F ht x hx halg
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hq := Nat.lt_succ_self q
  have hfull : Full (P.p (q+1)) (P.u q) := by
    rw [h.line q hq]
    exact (h.full_at q hq.le).shift _
  obtain ⟨a,b,hb,hl,hj⟩ := hfull
  let y := ι (P.p (q+1) (a none))
  let E := (P.graph q).markField ι F (P.p (q+1))
  have hty : Transcendental F y := by
    intro h0
    have hn : P.u q (a none) ≠ 0 := fun hh => hb (by rw [hh,map_zero])
    let _ : FiniteDimensional F E := (algebraic_step L h he ha hc hn h0).2
    have hm : ι (P.p (q+1) k) ∈ E :=
      IntermediateField.subset_adjoin F _ (Or.inl ⟨k,rfl⟩)
    exact ht (IsAlgebraic.algHom E.val (Algebra.IsAlgebraic.isAlgebraic (⟨_,hm⟩ : E)))
  obtain ⟨hr,W,D,hw,hd,hd',hs⟩ := incoming_frame L h he ha hc hb hl hj
  obtain ⟨hp,hjet⟩ := pencilOp_fixes inj (h.incidence q hq) (h.transverse q hq) hb hl hd hd'
  have hk : stationary D ≤ F := by
    intro z hz
    obtain ⟨r,hr'⟩ := frame_constants hw hd hz
    rw [hr',phase_constants]
    exact (pathField ℝ ι c q P).algebraMap_mem r
  change x ∈ (pathField ℝ ι c (q+1) P).toSubfield at hx
  rw [path_succ] at hx
  exact pencil_algebraic (frame_commute hw hd hd') hs hd' hr hk hty (hp (a none))
    halg (mark_generated hp hjet F y hx)

end Ivrii.Formal
