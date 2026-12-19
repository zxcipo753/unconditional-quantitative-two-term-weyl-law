module
public import TwoTermWeylLawLean.R9Ivrii.InfiniteRational

/-! ## An orientation root requires a nonplanar, finite-rank interior contact -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem plane_step_eq (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hf : ∀ j, ∃ r : ℝ, (P.graph q).normal (P.p (q+1)) j = C r) :
    let ι := algebraMap (R n) L
    (pathField ℝ ι c (q+1) P).toSubfield = (pathField ℝ ι c q P).toSubfield := by
  intro ι
  let F := (pathField ℝ ι c q P).toSubfield
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hm : ∀ r : ℝ, ι (C r) ∈ F := by
    intro r
    rw [show ι (C r) = _ from phase_constants n L r]
    exact (pathField ℝ ι c q P).algebraMap_mem r
  have hv : Valid 1 (P.suffix q) := h.suffix (by omega)
  have hp : FixedNormals (P.suffix q) 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hf
  have hs := hp.supports hv hm
  obtain ⟨hw,hu,hx⟩ := path_incoming h inj (K := ℝ) (fun r => ⟨r,phase_constants n L r⟩) he ha
  have hq := Nat.lt_succ_self q
  have hN : CoordsIn ι F ((P.graph q).normal (P.p (q+1))) := hs.normals 0 Nat.one_pos
  have ho : ι ((P.graph q).normal (P.p (q+1)) ⬝ᵥ P.p (q+1)) ∈ F := hs.offsets 0 Nat.one_pos
  have hh := hw.hit inj hu (h.unit q hq.le) hx hN ho (h.transverse q hq)
  obtain ⟨a,hb⟩ := choose_formal_axes (h.unit q hq.le)
  have hk : P.u q (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  exact step_eq_of_height_mem L h he ha hc hk (hh _)

theorem finite_rank_interior (hn : 1 ≤ n) (hq : 0 < q) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    ∃ i, 0 < i ∧ i < q ∧ ¬ InfiniteJets (P.graph i) (P.p (i+1)) ∧
      (¬ ∀ j, ∃ r : ℝ, (P.graph i).normal (P.p (i+1)) j = C r) ∧ ∀ k, P.u i k ≠ 0 →
      let F := (pathField ℝ ι c i P).toSubfield
      let y := ι (P.p (i+1) k)
      IsAlgebraic F y ∧ Even (minpoly F y).natDegree := by
  intro ι
  obtain ⟨i,hi',hl,h0,h1,hs⟩ := interior_root L hn hq h hi hne he ha
  have hv := h.prefix (show i+1 ≤ q+1 from Nat.succ_le_succ hl.le)
  refine ⟨i,hi',hl,?_,?_,fun k hk => ?_⟩
  · intro ht
    apply h0
    apply infinite_step_closed L hv he ha hc ht _ h1
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := L) (⟨_,hs⟩ : (pathField ℝ ι c i P).toSubfield)
  · exact fun hf => h0 ((plane_step_eq L hv he ha hc hf).le h1)
  intro F y
  by_cases halg : IsAlgebraic F y
  · refine ⟨halg,?_⟩
    by_contra hno
    have ho := odd_preserves halg (Nat.not_even_iff_odd.mp hno)
    have hm := (algebraic_step L (h.prefix (Nat.succ_le_succ hl.le)) he ha hc hk halg).1
    exact h0 (ho.2 _ (hm ▸ (show scale ι (P.u 0) e ∈
      (pathField ℝ ι c (i+1) P).toSubfield from h1)) hs)
  · exfalso
    apply h0
    apply transcendental_step L (h.prefix (Nat.succ_le_succ hl.le)) he ha hc halg _ h1
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := L) (⟨_,hs⟩ : F)

end Ivrii.Formal
