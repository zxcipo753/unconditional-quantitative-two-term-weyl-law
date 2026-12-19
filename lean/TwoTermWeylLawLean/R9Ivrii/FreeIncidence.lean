module
public import TwoTermWeylLawLean.R9Ivrii.FreeProduct

/-! ## Tensor injection for an actual free mark over a path (§1.5) -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem free_incidence (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p (q+1) (a (some i)) = b (.inr i) + b (.inl i) * P.p (q+1) (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    let y := ι (P.p (q+1) (a none))
    let K := (lineField ℝ ι b).toSubfield
    let H := (P.graph q).markField ι K (P.p (q+1))
    Transcendental F y → ∃ hle : K ≤ F, (overBase hle).LinearDisjoint H ∧
      Function.Injective ((overBase hle).toSubalgebra.mulMap H.toSubalgebra) := by
  intro ι F y K H hy
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨hr,W,D,hW,hD,hd,hF⟩ := incoming_frame L h he ha hc hb hl hj
  have hq := Nat.lt_succ_self q
  obtain ⟨hp,hjet⟩ := pencilOp_fixes inj (h.incidence q hq) (h.transverse q hq) hb hl hD hd
  have hz : ∀ i, pencilOp D y i y = 0 := hp (a none)
  have hle : K ≤ F := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      exact (pathField ℝ ι c q P).algebraMap_mem r
    · rintro _ ⟨i,rfl⟩
      exact hr i
  have hk : stationary D ≤ K := by
    intro z hst
    obtain ⟨r,hr'⟩ := frame_constants hW hD hst
    rw [hr',phase_constants]
    exact (lineField ℝ ι b).algebraMap_mem r
  have hb' (j) : ι (b j) ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  have hh := pencilOp_stable hF hz
  have h0 (x) (hx : x ∈ insertRoot F y) (hδ : ∀ i, pencilOp D y i x = 0) :
      x ∈ insertRoot K y :=
    pencil_integral (frame_commute hW hD hd) hF hd hb' hk hy hz hx hδ
  have hm := mark_generated hp hjet K y
  exact ⟨hle,free_disjoint hle hy hh h0 hm,free_product hle hy hh h0 hm⟩

end Ivrii.Formal
