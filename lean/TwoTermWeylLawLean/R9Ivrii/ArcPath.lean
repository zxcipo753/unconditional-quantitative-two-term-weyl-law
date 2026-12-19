module
public import TwoTermWeylLawLean.R9Ivrii.ArcStep

/-! ## Induction along a formal path with a separate polynomial at each contact -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n q i : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    {φ : R n →ₐ[ℝ] M} {P : Path n} {e : Axes n} {T : Subfield M}

theorem path_step (hn : 1 ≤ n) (h : Valid q P) (hi : i < q)
    (inj : Function.Injective φ) (o : Origin K M)
    (hs : ∀ x : PowerSeries K, algebraMap (PowerSeries K) M x ∈ T)
    (hp : RegularMark (P.p (i+1))) (ha : Realizes K e (φ ∘ P.p i) (φ ∘ P.u i)) :
    Realizes K e (φ ∘ P.p (i+1)) (φ ∘ P.u (i+1)) ∧
      (∀ j, φ ((P.graph i).normal (P.p (i+1)) j) ∈ T) ∧
      φ ((P.graph i).normal (P.p (i+1)) ⬝ᵥ P.p (i+1)) ∈ T := by
  obtain ⟨F,hF,hz,hg⟩ := hp
  have hl : φ ∘ P.p (i+1) = φ ∘ P.p i + φ (P.travel i) • (φ ∘ P.u i) := by
    rw [h.line i hi]
    funext j
    simp
  have ha' : Realizes K e (φ ∘ P.p (i+1)) (φ ∘ P.u i) := hl.symm ▸ ha.shift (φ (P.travel i))
  obtain ⟨hz',hw,hb⟩ := embedded_reflection h hi inj hz hg
  obtain ⟨ha'',hm⟩ := ha'.step o hn hF hz' (phase_position_real inj _) hw hb
  have ht : coords (φ ∘ P.p (i+1)) ≤ T := by
    apply coords_le
    · intro r
      rw [IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M]
      exact hs _
    · intro j
      obtain ⟨x,hx⟩ := hm j
      rw [← hx]
      exact hs _
  have hN (j) := ht (embedded_normal h hi inj hz hg j)
  refine ⟨ha'',hN,?_⟩
  simp only [dotProduct,map_sum,map_mul]
  exact T.sum_mem fun j _ => T.mul_mem (hN j) (ht (in_coords _ j))

theorem path_support (hn : 1 ≤ n) (h : Valid q P) (inj : Function.Injective φ)
    (o : Origin K M) (hs : ∀ x : PowerSeries K, algebraMap (PowerSeries K) M x ∈ T)
    (hp : ∀ i < q, RegularMark (P.p (i+1))) (ha : Realizes K e (φ ∘ P.p 0) (φ ∘ P.u 0)) :
    (∀ i ≤ q, Realizes K e (φ ∘ P.p i) (φ ∘ P.u i)) ∧ Supports φ.toRingHom T P q := by
  have hv (i) (hi : i ≤ q) : Realizes K e (φ ∘ P.p i) (φ ∘ P.u i) := by
    induction i with
    | zero => exact ha
    | succ i ih => exact (path_step hn h hi inj o hs (hp i hi) (ih (by omega))).1
  refine ⟨hv,?_,?_,?_⟩
  · intro r
    change φ (MvPowerSeries.C r) ∈ T
    rw [MvPowerSeries.c_eq_algebraMap,φ.commutes,IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M]
    exact hs _
  · exact fun i hi => (path_step hn h hi inj o hs (hp i hi) (hv i hi.le)).2.1
  · exact fun i hi => (path_step hn h hi inj o hs (hp i hi) (hv i hi.le)).2.2

end Ivrii.Formal.NullArc
