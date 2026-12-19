module
public import TwoTermWeylLawLean.R9Ivrii.ConstantSquares

/-! ## Transporting the generic line and the missing orientation across coefficient fields -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K B L T U : Type} [Field K] [Field B] [Field L] [Field T] [Field U]
    [Algebra ℝ K] [Algebra ℝ B] [Algebra (PowerSeries K) T] [Algebra (PowerSeries B) U]
    {E : Subfield L} {f : E →+* T} {j : K →ₐ[ℝ] B} {k : T →+* U}

def ArcChange (j : K →ₐ[ℝ] B) (k : T →+* U) : Prop :=
  ∀ s : PowerSeries K, k (algebraMap (PowerSeries K) T s) =
    algebraMap (PowerSeries B) U (map j.toRingHom s)

theorem Generic.change {a b : Fin n → K} (h : Generic a b) (j : K →ₐ[ℝ] B) :
    Generic (j ∘ a) (j ∘ b) := by
  refine ⟨?_,fun r => ?_⟩
  · simpa [cone,Function.comp_def] using congrArg j h.null
  · have he : short r (j ∘ a) (j ∘ b) = j ∘ short r a b := by
      funext i
      cases i <;> rfl
    exact he.symm ▸ (h.free r).map' j.injective

theorem change_center (j : K →ₐ[ℝ] B) (A : Fin n → PowerSeries K) :
    constantCoeff ∘ (map j.toRingHom ∘ A) = j ∘ (constantCoeff ∘ A) := by
  funext i
  simp only [Function.comp_apply,← coeff_zero_eq_constantCoeff_apply,coeff_map]
  rfl

theorem ArcChange.ray (h : ArcChange j k) {p u : Axis n → L} {e : Axes n}
    (ha : RayImage K f e p u) : RayImage B (k.comp f) e p u := by
  obtain ⟨hn,a,A,D,hu,hg,hm,hb,ha',hb'⟩ := ha
  refine ⟨hn,a,map j.toRingHom ∘ A,map j.toRingHom ∘ D,hu,?_,hm,hb,fun i => ?_,fun i => ?_⟩
  · rw [change_center,change_center]
    exact hg.change j
  · rw [RingHom.comp_apply,ha',h]
    rfl
  · rw [RingHom.comp_apply,hb',h]
    rfl

theorem ArcChange.real [Algebra ℝ L] (h : ArcChange j k) (hf : OverReals K f) :
    OverReals B (k.comp f) := by
  refine ⟨hf.mem,fun r => ?_⟩
  rw [RingHom.comp_apply,hf.eq,h,PowerSeries.algebraMap_apply,map_C,
    PowerSeries.algebraMap_apply]
  exact congrArg _ (congrArg C (j.commutes r))

variable [IsFractionRing (PowerSeries K) T] [IsFractionRing (PowerSeries B) U]

theorem ArcChange.exists (j : K →ₐ[ℝ] B) : ∃ k : T →+* U, ArcChange j k := by
  let g := (algebraMap (PowerSeries B) U).comp (map j.toRingHom)
  have hg : Function.Injective g := (IsFractionRing.injective _ _).comp
    (PowerSeries.map_injective _ j.injective)
  exact ⟨IsFractionRing.lift hg,fun s => IsFractionRing.lift_algebraMap hg s⟩

theorem ArcChange.unoriented [IsAlgClosed K] (h : ArcChange j k)
    {x : L} (hx : Unoriented f x) : Unoriented (k.comp f) x := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  obtain ⟨hm,hn⟩ := hx
  refine ⟨hm,fun t ht => ?_⟩
  obtain ⟨y,hy⟩ := fraction_square_descend h ht
  exact hn y hy

end Ivrii.Formal.NullArc
