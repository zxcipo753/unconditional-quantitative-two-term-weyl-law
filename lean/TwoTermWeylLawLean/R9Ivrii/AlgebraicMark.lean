module
public import TwoTermWeylLawLean.R9Ivrii.JetRecovery
public import TwoTermWeylLawLean.R9Ivrii.DifferentialAdjunction

/-! ## The algebraic alternative of the new-impact proposition (§1.4)

For a full transverse incident pencil, knowing the unoriented line and
one algebraic coordinate of the hit recovers the entire individual jet
over that simple finite extension. -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n} {k : Axis n} {W : Vars n → Weights n}
    {L : Type} [Field L] {ι : R n →+* L} {D : Vars n → Derivation ℤ L L}
    {F : Subfield L} {x : L}

theorem Anchored.from_coordinate (inj : Function.Injective ι) (hp : Anchored ι F p u)
    (hu : Scaled ι F x u) (h : u ⬝ᵥ u = 1) (hx : x ≠ 0)
    (hk : u k ≠ 0) (hy : ι (p k) ∈ F) : CoordsIn ι F p := by
  obtain ⟨t,ht⟩ := hp
  have hm := ht k
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul] at hm
  have h0 := mul_ne_zero hx (show ι (u k) ≠ 0 from
    fun he => hk (inj (he.trans (map_zero ι).symm)))
  have hh := F.div_mem (F.mul_mem (hu.square h) (F.sub_mem hm hy)) (hu k)
  rw [add_sub_cancel_left,sq,mul_mul_mul_comm x x (ι t) _,mul_div_cancel_right₀ _ h0] at hh
  have he := ht.sub (hu.mul_vector h hx hh)
  rwa [add_sub_cancel_right] at he

def Graph.markField (G : Graph n) (ι : R n →+* L) (F : Subfield L) (p : V n) :=
  IntermediateField.adjoin F (range (ι ∘ p) ∪ range (ι ∘ G.jet p))

theorem algebraic_mark [CharZero L] (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (inj : Function.Injective ι) (hW : TotalFrame W)
    (hD : ∀ i f, D i (ι f) = ι (vary (W i) f)) (hF : DiffClosed D F)
    (hp : Anchored ι F p u) (hs : Scaled ι F x u) (hx : x ≠ 0)
    (hk : u k ≠ 0) (hy : IsAlgebraic F (ι (p k))) :
    G.markField ι F p = IntermediateField.adjoin F ({ι (p k)} : Set L) ∧
      FiniteDimensional F (G.markField ι F p) ∧ DiffClosed D (G.markField ι F p).toSubfield := by
  let E := IntermediateField.adjoin F ({ι (p k)} : Set L)
  have hle : F ≤ E.toSubfield := fun y hy' => E.algebraMap_mem ⟨y,hy'⟩
  have hp' : Anchored ι E.toSubfield p u := by
    obtain ⟨t,ht'⟩ := hp
    exact ⟨t,fun j => hle (ht' j)⟩
  have hm := hp'.from_coordinate inj (x := x) (fun j => hle (hs j)) hu hx hk
    (IntermediateField.subset_adjoin F _ (mem_singleton _))
  have hd := hF.algebraic hy
  have hj := recover_jets hf hu hg ht hW hD hd hm
  have he : G.markField ι F p = E := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (⟨j,rfl⟩|⟨is,rfl⟩)
      · exact hm j
      · exact hj is
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      exact IntermediateField.subset_adjoin F _ (Or.inl ⟨k,rfl⟩)
  rw [he]
  exact ⟨rfl,IntermediateField.adjoin.finiteDimensional hy.isIntegral,hd⟩

end Ivrii.Formal
