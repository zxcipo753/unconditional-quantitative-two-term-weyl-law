module
public import TwoTermWeylLawLean.R9Ivrii.Unoriented

/-! ## An initial embedding of the unoriented line with simple energy zero -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {e : Axes n} {c : Vars n → R n} {P : Path n}
    {K L T : Type} [Field K] [Field L] [Field T] [Algebra ℝ K] [Algebra ℝ L]
    [Algebra (R n) L] [IsFractionRing (R n) L] [IsScalarTower ℝ (R n) L]
    [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T]
    [Algebra ℝ T] [IsScalarTower ℝ (PowerSeries K) T]
    {a b : Fin n → K}

local notation "ι" => algebraMap (R n) L

theorem Start.seed (h : Start P e c) (hu : P.u 0 ⬝ᵥ P.u 0 = 1)
    (hg : Generic a b) (r : Fin n) :
    ∃ f : cut L c P 0 →+* T, OverReals K f ∧ Unoriented f (scale ι (P.u 0) e) ∧
      RayImage K f e (ι ∘ P.p 0) (ι ∘ P.u 0) := by
  rw [cut_zero]
  let E := (lineField ℝ ι c).toSubfield
  let ρ := IsScalarTower.toAlgHom ℝ (R n) L
  let τ := IsScalarTower.toAlgHom ℝ (PowerSeries K) T
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have inj' : Function.Injective τ := IsFractionRing.injective _ _
  have hi := (independent_of_jacobian h.jac).map' (f := ρ) inj
  obtain ⟨φ,hφ⟩ := rational_rename hi ((perturb_free r hg).map' inj')
  let f : E →+* T := φ.toRingHom
  let A := perturb r a
  let B := C ∘ b
  have hm (j) : ι (c j) ∈ E := IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self j)
  have hj (j) : f ⟨_,hm j⟩ = algebraMap (PowerSeries K) T (Sum.elim A B j) := hφ j
  have hf : OverReals K f :=
    ⟨(lineField ℝ ι c).algebraMap_mem,fun r => (φ.commutes r).trans
      (IsScalarTower.algebraMap_apply ℝ (PowerSeries K) T r)⟩
  obtain ⟨h0,h1⟩ := energy_simple r hg
  refine ⟨f,hf,initial_square inj h.first (fun i => (h.chart i).1) hu hm
    (fun i => hj (.inl i)) h0 h1,?_,fun i => ι (c (.inl i)),A,B,?_,?_,fun i => hm (.inl i),?_⟩
  · apply (map_ne_zero_iff ι inj).mpr
    exact fun he => h.first (by rw [he,map_zero])
  · funext j
    obtain ⟨_|i,rfl⟩ := e.surjective j
    · simp [vector]
    · simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,vector,assemble_some,
        (h.chart i).1,map_mul,mul_comm]
  · rw [show constantCoeff ∘ A = a from perturb_origin _ _,
      show constantCoeff ∘ B = b from funext fun i => constantCoeff_C (b i)]
    exact hg
  · have he : offset e (ι ∘ P.p 0) (fun i => ι (c (.inl i))) =
        (fun i => ι (c (.inr i))) := by
      funext i
      simp only [offset,side,Function.comp_apply,(h.chart i).2,map_add,map_mul,add_sub_cancel_right]
    rw [he]
    exact ⟨fun i => hm (.inr i),fun i => hj (.inl i),fun i => hj (.inr i)⟩

end Ivrii.Formal.NullArc
