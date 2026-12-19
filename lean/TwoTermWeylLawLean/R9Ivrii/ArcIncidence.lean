module
public import TwoTermWeylLawLean.R9Ivrii.ArcConstants

/-! ## Recovering independence over the field of the intersection point

The incident null line contributes 2n−1 independent parameters. The
position contributes at most n. Exchanging the intercepts for any n
coordinates controlling the position leaves the other slopes free. -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {M K : Type} [Field M] [Algebra ℝ M] {a : Fin n → M}
    {q : Axis n → M} {f e : Axes n}

theorem side_le (f : Axes n) (q : Axis n → M) : coords (side f q) ≤ coords q :=
  coords_le (real_coords q) (fun i => in_coords q (f (some i)))

theorem incident_exchange (ht : coords q ≤ hull (side f q)) (h : cone a = 0)
    {r : Fin n} (hi : AlgebraicIndependent ℝ (short r a (offset e q a))) :
    AlgebraicIndependent (coords q) (others r a) ∧
    coords q ≤ hull (short r a (offset e q a)) := by
  let J := hull (short r a (side f q))
  have hj : coords q ≤ J :=
    ht.trans (hull_le fun i => short_right r a (side f q) i)
  have hp (i : Axis n) : q i ∈ J := hj (in_coords q i)
  have ha : ∀ i, a i ∈ J := short_left r (side f q) h
  have hb (i : Fin n) : offset e q a i ∈ J :=
    J.sub_mem (hp _) (J.mul_mem (ha i) (hp _))
  obtain ⟨hu,he⟩ := exchange (w := short r a (side f q)) hi rfl
    (fun i => short_hull ha hb (in_hull _ i))
  rw [he]
  exact ⟨independent_over hu (side_le f q) ht,hj⟩

variable [Field K] [Algebra ℝ K] [Algebra (PowerSeries K) M]
    [IsScalarTower ℝ (PowerSeries K) M] {o : Origin K M} {z : Axis n → K}
    {u : Fin n → K}

theorem incident_lift (ht : coords q ≤ hull (side f q))
    (hq : ∀ i, o.Res (q i) (z i)) (h : Generic u (offset e z u)) (r : Fin n) :
    AlgebraicIndependent (coords q) (others r (constantMap M ∘ u)) ∧
    coords q ≤ hull (short r (constantMap M ∘ u) (offset e q (constantMap M ∘ u))) :=
  incident_exchange ht (mapped_null M h.null)
    (Origin.independent o.real (o.short_residue e hq u r) (h.free r))

theorem incident_preserves
    (hq : ∀ i, o.Res (q i) (z i)) (h : Generic u (offset e z u)) (r : Fin n)
    {x : M} {y : K} (hx : o.Res x y)
    (hm : x ∈ hull (short r (constantMap M ∘ u) (offset e q (constantMap M ∘ u))))
    (hn : x ≠ 0) : y ≠ 0 :=
  Origin.algebraic_residue_ne o.real (o.short_residue e hq u r) (h.free r) hx hn
    (mem_hull.mp hm)

end Ivrii.Formal.NullArc
