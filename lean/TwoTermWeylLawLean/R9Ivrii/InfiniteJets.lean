module
public import TwoTermWeylLawLean.R9Ivrii.SegmentDisjoint

/-! ## Individual jet fields of infinite transcendence degree -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {G : Graph n} {p : V n} {e : Axes n} {c : Vars n → R n}

/-- The individual position and graph derivatives contain algebraically
independent sets of every finite size, over the real constants. -/
def InfiniteJets (G : Graph n) (p : V n) : Prop :=
  ∀ m : ℕ, ∃ v : Fin m → R n, AlgebraicIndependent ℝ v ∧
    ∀ i, v i ∈ range p ∪ range (G.jet p)

variable (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem InfiniteJets.unbounded (h : InfiniteJets G p) (K : Subfield L) :
    let ι := algebraMap (R n) L
    ¬ ∃ U : Set L, U.Finite ∧ ∀ z ∈ G.markField ι K p,
      IsAlgebraic (IntermediateField.adjoin ℝ U).toSubfield z := by
  rintro ι ⟨U,hu,ha⟩
  let _ := hu.fintype
  obtain ⟨v,hv,hm⟩ := h (Fintype.card U + 1)
  have hi : AlgebraicIndependent ℝ (ι ∘ v) :=
    hv.map' (f := IsScalarTower.toAlgHom ℝ (R n) L) (IsFractionRing.injective _ _)
  have ht (i) : ι (v i) ∈ G.markField ι K p := by
    apply IntermediateField.subset_adjoin
    rcases hm i with ⟨j,hj⟩|⟨is,his⟩
    · exact Or.inl ⟨j,congrArg ι hj⟩
    · exact Or.inr ⟨is,congrArg ι his⟩
  have hx := independent_size hi (U := U) (fun i => ha _ (ht i))
  rw [Cardinal.mk_fin,Cardinal.mk_fintype] at hx
  exact Nat.not_succ_le_self (Fintype.card U) (by exact_mod_cast hx)

theorem InfiniteJets.position (h : Valid 1 P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hi : InfiniteJets (P.graph 0) (P.p 1)) : AlgebraicIndependent ℝ (P.p 1) := by
  let F := FractionRing (R n)
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  let ι := algebraMap (R n) F
  let K := (lineField ℝ ι c).toSubfield
  let H := (P.graph 0).markField ι K (P.p 1)
  by_contra hp
  have hfin := (algebraic_contact (q := 0) F h he ha hc hp).1
  rw [path_zero] at hfin
  let _ : FiniteDimensional K H := hfin
  apply hi.unbounded F K
  exact ⟨range (ι ∘ c),finite_range _,fun _ hz => algebraic_in_field (K := K) (E := H) hz⟩

end Ivrii.Formal
