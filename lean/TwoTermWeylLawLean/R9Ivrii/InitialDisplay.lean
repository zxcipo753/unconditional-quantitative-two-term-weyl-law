module
public import TwoTermWeylLawLean.R9Ivrii.MixedWord
public import TwoTermWeylLawLean.R9Ivrii.AnchorExists

/-! ## Reading a full initial marking back into the arc fraction field -/

public section
noncomputable section
open Set PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    {K L M : Type} [Field K] [Field L] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    [Algebra ℝ L] [Algebra (R n) L] [IsScalarTower ℝ (R n) L]
    {ψ : L →ₐ[ℝ] M} {o : Origin K M}

local notation "ι" => algebraMap (R n) L

omit [Algebra (R n) L] [IsScalarTower ℝ (R n) L] in
theorem display_subfield (o : Origin K M) {E : Subfield L}
    (hr : ∀ r, algebraMap ℝ L r ∈ E) (hm : E ≤ (fractions o).comap ψ.toRingHom) :
    ∃ (f : E →+* FractionRing (PowerSeries K)) (δ : FractionRing (PowerSeries K) →+* M),
      OverReals K f ∧ Displays K f ψ.toRingHom δ := by
  let T := FractionRing (PowerSeries K)
  let δ : T →+* M := IsFractionRing.lift o.inj
  have hs (x : PowerSeries K) : δ (algebraMap (PowerSeries K) T x) =
      algebraMap (PowerSeries K) M x := IsFractionRing.lift_algebraMap o.inj x
  obtain ⟨f,hf⟩ := factor_range (ψ.toRingHom.comp E.subtype) δ.injective
    (fun x => RingHom.mem_fieldRange.mp (hm x.2))
  refine ⟨f,δ,⟨hr,fun r => δ.injective ?_⟩,fun x hx => (hf ⟨x,hx⟩).symm,hs⟩
  rw [hf,hs]
  exact (ψ.commutes r).trans (IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M r)

omit [IsScalarTower ℝ (R n) L] in
theorem first_mark_range (o : Origin K M)
    (hc : ∀ i, ψ (ι (c i)) ∈ fractions o)
    (hp : ∀ i, ψ (ι (P.p 1 i)) ∈ fractions o)
    (hj : ∀ is, ψ (ι ((P.graph 0).jet (P.p 1) is)) ∈ fractions o) :
    cut L c P 1 ≤ (fractions o).comap ψ.toRingHom := by
  have ht : cut L c P 0 ≤ (fractions o).comap ψ.toRingHom := by
    rw [cut_zero]
    apply coords_le (v := ι ∘ c)
    · intro r
      change ψ (algebraMap ℝ L r) ∈ fractions o
      rw [ψ.commutes,IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M]
      exact in_fractions o _
    · exact hc
  rw [cut,path_succ]
  refine generated_le ht ?_
  rintro _ (⟨i,rfl⟩|⟨is,rfl⟩)
  · exact hp i
  · exact hj is

end Ivrii.Formal.NullArc
