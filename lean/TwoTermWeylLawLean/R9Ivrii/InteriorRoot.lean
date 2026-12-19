module
public import TwoTermWeylLawLean.R9Ivrii.OddDescent

/-! ## A nonzero oriented action forces a new square root at an interior mark

The first mark cannot supply the root even with its full jet, and the
last tangent plane is already determined by the preceding field. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem interior_root (hn : 1 ≤ n) (hq : 0 < q) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    let ι := algebraMap (R n) L
    let x := scale ι (P.u 0) e
    ∃ i, 0 < i ∧ i < q ∧ x ∉ pathField ℝ ι c i P ∧
      x ∈ pathField ℝ ι c (i+1) P ∧ x^2 ∈ pathField ℝ ι c i P := by
  classical
  intro ι x
  let F := fun i => (pathField ℝ ι c i P).toSubfield
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hs (i : ℕ) : Scaled ι (F i) x (P.u 0) := fun j =>
    line_le_path (scale_rational_direction (K := ℝ) inj he (fun i => (ha i).1) j)
  have hm : Supports ι (F q) P q :=
    (path_contains (K := ℝ) (ι := ι) (fun r => ⟨r,phase_constants n L r⟩)).supports
  have hx : x ∈ F q :=
    support_recovery inj h (hm.close_chart hn h hi inj he ha line_le_path) (hs q) hi hne
  have h1 : x ∉ F 1 := single_mark_nonsquare L hn (h.prefix (by omega)) he ha
  have hy : ∃ i, 1 ≤ i ∧ x ∈ F i := ⟨q,hq,hx⟩
  let a := Nat.find hy
  obtain ⟨ha',hmem⟩ := Nat.find_spec hy
  have hle : a ≤ q := Nat.find_min' hy ⟨hq,hx⟩
  have h2 : 1 < a := lt_of_le_of_ne ha' (fun eq => h1 (eq.symm ▸ hmem))
  have heq : a-1+1 = a := by omega
  refine ⟨a-1,by omega,by omega,fun hx' => ?_,?_,(hs _).square (h.unit 0 (by omega))⟩
  · exact Nat.find_min hy (show a-1 < a by omega) ⟨by omega,hx'⟩
  · rw [heq]
    exact hmem

theorem interior_degree (hn : 1 ≤ n) (hq : 0 < q) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    ∃ i, 0 < i ∧ i < q ∧ ∀ k, P.u i k ≠ 0 →
      let F := (pathField ℝ ι c i P).toSubfield
      let y := ι (P.p (i+1) k)
      Transcendental F y ∨ (IsAlgebraic F y ∧ Even (minpoly F y).natDegree) := by
  intro ι
  obtain ⟨i,hi',hl,h0,h1,hs⟩ := interior_root L hn hq h hi hne he ha
  refine ⟨i,hi',hl,fun k hk => ?_⟩
  intro F y
  by_cases halg : IsAlgebraic F y
  · refine Or.inr ⟨halg,?_⟩
    by_contra hno
    have ho := odd_preserves halg (Nat.not_even_iff_odd.mp hno)
    have hm := (algebraic_step L (h.prefix (Nat.succ_le_succ hl.le)) he ha hc hk halg).1
    exact h0 (ho.2 _ (hm ▸ (show scale ι (P.u 0) e ∈
      (pathField ℝ ι c (i+1) P).toSubfield from h1)) hs)
  · exact Or.inl halg

end Ivrii.Formal
