module
public import TwoTermWeylLawLean.R9Ivrii.PencilAnchor

/-! ## Carrying the orientation obstruction to both ends of a word -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n q i : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    {o : Origin K M} {φ : R n →ₐ[ℝ] M} {e : Axes n} {P : Path n} {g : Motion n}

theorem Anchor.before (ha : Anchor o φ e P i) (hn : 1 ≤ n)
    (h : Valid q P) (hi : i < q) (inj : Function.Injective φ)
    (hp : ∀ j < i, RegularMark (P.p (j+1))) :
    Supports φ.toRingHom (fractions o) P i ∧ Realizes K e (φ ∘ P.p 0) (φ ∘ P.u 0) := by
  have hv := (h.prefix hi.le).back
  have hh : ∀ j < i, RegularMark ((P.back i).p (j+1)) := by
    intro j hj
    rw [P.back_contact hj]
    exact hp _ (by omega)
  have hstart := ha.previous h hi
  obtain ⟨ht,hs⟩ := path_support hn hv inj o (in_fractions o) hh hstart
  refine ⟨supports_from_back hs,?_⟩
  have he := ht i le_rfl
  simp only [Path.back,Nat.sub_self] at he
  rcases Nat.eq_zero_or_pos i with rfl|hi'
  · exact he
  rw [show i-(i-1) = 1 by omega] at he
  have he' : φ ∘ P.p 1 + (-φ (P.travel 0)) • (φ ∘ P.u 0) = φ ∘ P.p 0 := by
    rw [h.line 0 (by omega)]
    funext j
    simp
  rw [← he']
  exact he.shift _

theorem Anchor.support (ha : Anchor o φ e P i) (hn : 1 ≤ n)
    (h : Valid q P) (hi : i < q) (inj : Function.Injective φ)
    (hp : ∀ j < q, j ≠ i → RegularMark (P.p (j+1))) :
    Supports φ.toRingHom (fractions o) P q ∧ Realizes K e (φ ∘ P.p 0) (φ ∘ P.u 0) ∧
    ∃ x, x ∉ fractions o ∧ Scaled φ.toRingHom (fractions o) x (P.u 0) ∧
      Anchored φ.toRingHom (fractions o) (P.p 0) (P.u 0) := by
  obtain ⟨hl,hr⟩ := ha.before hn h hi inj fun j hj => hp j (by omega) (by omega)
  have hv := h.suffix (show i+1+(q-(i+1)) ≤ q by omega)
  have hh : ∀ j < q-(i+1), RegularMark ((P.suffix (i+1)).p (j+1)) :=
    fun j hj => hp (i+1+j) (by omega) (by omega)
  have hb := (path_support hn hv inj o (in_fractions o) hh ha.leave).2
  have hm (j : ℕ) (hj : j < q) :
      CoordsIn φ.toRingHom (fractions o) ((P.graph j).normal (P.p (j+1))) ∧
      φ.toRingHom ((P.graph j).normal (P.p (j+1)) ⬝ᵥ P.p (j+1)) ∈ fractions o := by
    rcases lt_trichotomy j i with hj'|rfl|hj'
    · exact ⟨hl.normals _ hj',hl.offsets _ hj'⟩
    · exact ⟨ha.normal,ha.normal.dot ha.point⟩
    · have ht : j-(i+1) < q-(i+1) := by omega
      have h1 := hb.normals _ ht
      have h2 := hb.offsets _ ht
      simp only [Path.suffix,← Nat.add_assoc,show i+1+(j-(i+1)) = j by omega] at h1 h2
      exact ⟨h1,h2⟩
  exact ⟨⟨hl.constants,fun j hj => (hm j hj).1,fun j hj => (hm j hj).2⟩,hr,
    ha.unwind h hi inj hl⟩

theorem Anchor.zero (ha : Anchor o φ e P i) (hn : 1 ≤ n)
    (h : Valid (q+1) P) (hi : i < q) (inj : Function.Injective φ)
    (hp : ∀ j < q, j ≠ i → RegularMark (P.p (j+1)))
    (hc : IdentityOnLines (q+1) P g) : action (q+1) P g = 0 := by
  obtain ⟨hs,_,x,hx,hu,hp'⟩ := ha.support hn (h.prefix (Nat.le_succ q)) hi inj hp
  have hne : x ≠ 0 := fun he => hx (he.symm ▸ Subfield.zero_mem _)
  by_contra h0
  exact hx (support_recovery inj h (hs.close hn h hc inj hne hu hp') hu hc h0)

end Ivrii.Formal.NullArc
