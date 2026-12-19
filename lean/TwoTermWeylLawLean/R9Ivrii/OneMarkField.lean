module
public import TwoTermWeylLawLean.R9Ivrii.PencilConstants
public import TwoTermWeylLawLean.R9Ivrii.MiddleMark

/-! ## No orientation root after adjoining one arbitrary marking

The proof works with every individual jet of the graph. Nothing is
assumed about the Zariski closure of the individual mirror. -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]

theorem pencil_field (hn : 1 ≤ n) (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none)) :
    let ι := algebraMap (R n) L
    let s := scale ι u e
    ∃ F : Subfield L, (∀ r : ℝ, ι (C r) ∈ F) ∧ CoordsIn ι F p ∧
      (∀ is, ι (G.jet p is) ∈ F) ∧ (∀ i, ι (c (.inl i)) ∈ F) ∧
      Scaled ι F s u ∧ s ≠ 0 ∧ s ∉ F := by
  let ι := algebraMap (R n) L
  let a := fun i : Fin n => c (.inl i)
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨K,hc,hr,hp,hj⟩ := pencil_constants (a := a) L hf hu hg ht hb ha
  let F := (IntermediateField.adjoin K (range (ι ∘ a))).toSubfield
  have hle : K ≤ F := fun x hx =>
    (IntermediateField.adjoin K (range (ι ∘ a))).algebraMap_mem ⟨x,hx⟩
  have hs (i : Fin n) : ι (a i) ∈ F := IntermediateField.subset_adjoin K _ (mem_range_self i)
  obtain ⟨h0,h1⟩ := scale_components inj hb ha
  refine ⟨F,fun r => hle (hr r),fun i => hle (hp i),fun j => hle (hj j),hs,?_,
    left_ne_zero_of_mul (h0.trans_ne one_ne_zero),?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | none => rw [h0]; exact F.one_mem
    | some i => rw [h1]; exact hs i
  · intro hz
    exact slope_nonsquare hn hc hz (scale_square inj hb ha hu)

theorem single_mark_nonsquare (hn : 1 ≤ n) {P : Path n} (h : Valid 1 P)
    (hb : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L] :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∉ pathField ℝ ι c 1 P := by
  let ι := algebraMap (R n) L
  have hf : Full (P.p 1) (P.u 0) := by rw [h.line 0 Nat.one_pos]; exact h.full.shift _
  obtain ⟨F,hr,hp,hj,hs,_,_,hnf⟩ := pencil_field (c := c) L hn hf
    (h.unit 0 (Nat.zero_le _)) (h.incidence 0 Nat.one_pos) (h.transverse 0 Nat.one_pos)
    hb (fun i => (ha i).1)
  have hle : (pathField ℝ ι c 1 P).toSubfield ≤ F := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      rw [IsScalarTower.algebraMap_apply ℝ (R n) L,← c_eq_algebraMap]
      exact hr _
    rintro _ (⟨i,rfl⟩|⟨x,⟨i,hi,hx⟩,rfl⟩)
    · cases i with
      | inl i => exact hs _
      | inr i =>
        have he : P.p 1 (e (some i)) - c (.inl i) * P.p 1 (e none) = c (.inr i) := by
          simp only [h.line 0 Nat.one_pos,Pi.add_apply,Pi.smul_apply,smul_eq_mul,(ha i).2,(ha i).1]
          ring
        change ι (c (.inr i)) ∈ F
        rw [← he,map_sub,map_mul]
        exact F.sub_mem (hp _) (F.mul_mem (hs _) (hp _))
    · obtain rfl : i = 0 := by omega
      rcases hx with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact hp j
      · exact hj j
  exact fun hx => hnf (hle hx)

end Ivrii.Formal
