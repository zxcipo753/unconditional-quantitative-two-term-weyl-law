module
public import TwoTermWeylLawLean.R9Ivrii.ArcIncidence

/-! ## Preservation of position functions and transversality at an isotropic line -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {M K : Type} [Field M] [Field K] [Algebra (PowerSeries K) M]
    {o : Origin K M} {e f : Axes n} {u : Fin n → K}

structure Faithful (o : Origin K M) (T : Subfield M) (e : Axes n) (u : Fin n → K) : Prop where
  scalar : ∀ {x : M} {y : K}, x ∈ T → o.Res x y → x ≠ 0 → y ≠ 0
  linear : ∀ {d : Axis n → M} {w : Axis n → K},
    (∀ i, d i ∈ T) → (∀ i, o.Res (d i) (w i)) → d ≠ 0 → w ⬝ᵥ vector e u ≠ 0

theorem Origin.dot {x y : Axis n → M} {v w : Axis n → K}
    (hx : ∀ i, o.Res (x i) (v i)) (hy : ∀ i, o.Res (y i) (w i)) :
    o.Res (x ⬝ᵥ y) (v ⬝ᵥ w) :=
  Origin.Res.sum (fun i _ => (hx i).mul (hy i))

theorem Origin.direction (o : Origin K M) (e : Axes n) (u : Fin n → K) (i : Axis n) :
    o.Res (vector e (constantMap M ∘ u) i) (vector e u i) := by
  obtain ⟨_|j,rfl⟩ := e.surjective i <;> simp only [vector,assemble_none,assemble_some]
  · exact o.one
  · exact o.constant _

variable [Algebra ℝ M] [Algebra ℝ K] [IsScalarTower ℝ (PowerSeries K) M]
    {q : Axis n → M} {z : Axis n → K}

theorem faithful (hn : 1 ≤ n) (ht : coords q ≤ hull (side f q))
    (hr : ∀ x : coords q, x ^ 2 ≠ -1) (hq : ∀ i, o.Res (q i) (z i))
    (h : Generic u (offset e z u)) : Faithful o (coords q) e u := by
  let r : Fin n := ⟨0,hn⟩
  let a := constantMap M ∘ u
  let J := hull (short r a (offset e q a))
  have hj : coords q ≤ J := (incident_lift ht hq h r).2
  have hs (j) := (incident_lift ht hq h j).1
  have ha : ∀ i, a i ∈ J := short_left r _ (mapped_null M h.null)
  have hv (i) : vector e a i ∈ J := by
    obtain ⟨_|j,rfl⟩ := e.surjective i <;> simp only [vector,assemble_none,assemble_some]
    · exact J.one_mem
    · exact ha j
  constructor
  · exact fun hx hy => incident_preserves hq h r hy (hj hx)
  · intro d w hd hw hne
    apply incident_preserves hq h r (Origin.dot hw (o.direction e u))
    · exact J.sum_mem fun i _ => J.mul_mem (hj (hd i)) (hv i)
    · exact avoids e (mapped_null M h.null) hs hr hd hne

end Ivrii.Formal.NullArc
