module
public import TwoTermWeylLawLean.R9Ivrii.LineDerivations

/-! ## Adjoining an algebraic contact in an actual optical word -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n} {k : Axis n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem algebraic_step (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hk : P.u q k ≠ 0) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    let y := ι (P.p (q+1) k)
    IsAlgebraic F y →
      (pathField ℝ ι c (q+1) P).toSubfield =
        (IntermediateField.adjoin F ({y} : Set L)).toSubfield ∧
      FiniteDimensional F ((P.graph q).markField ι F (P.p (q+1))) := by
  intro ι F y hy
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨W,D,hW,hD,_,hf⟩ := stable_prefixes L h he ha hc
  obtain ⟨hp,hs,hx⟩ := path_incoming h inj (K := ℝ)
    (fun r => ⟨r,phase_constants n L r⟩) he ha
  have hq := Nat.lt_succ_self q
  have hfull : Full (P.p (q+1)) (P.u q) := by
    rw [h.line q hq]
    exact (h.full_at q hq.le).shift _
  obtain ⟨heq,hfin,_⟩ := algebraic_mark hfull (h.unit q hq.le) (h.incidence q hq)
    (h.transverse q hq) inj hW hD (hf q hq.le) hp hs hx hk hy
  exact ⟨(path_succ ℝ ι c P q).trans (congrArg IntermediateField.toSubfield heq),hfin⟩

end Ivrii.Formal
