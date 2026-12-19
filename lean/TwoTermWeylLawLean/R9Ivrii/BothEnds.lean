module
public import TwoTermWeylLawLean.R9Ivrii.InitialDisplay

/-! ## Keeping the incident and outgoing arcs in the same marked field -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] [Algebra ℝ L] [Algebra (R n) L] {x : L}

local notation "ι" => algebraMap (R n) L

def BothEnds (c : Vars n → R n) (P : Path n) (q : ℕ) (a : Axes n) (x : L) : Prop :=
  ∃ (K T : Type) (_ : Field K) (_ : Field T) (_ : Algebra ℝ K) (_ : IsAlgClosed K)
    (_ : Algebra (PowerSeries K) T) (_ : IsFractionRing (PowerSeries K) T)
    (f : cut L c P q →+* T), OverReals K f ∧ Unoriented f x ∧
    RayImage K f a (ι ∘ P.p 0) (ι ∘ P.u 0) ∧
    RayImage K f a (ι ∘ P.p q) (ι ∘ P.u q)

theorem BothEnds.last (h : BothEnds c P q a x) : AtCut c P q a x := by
  obtain ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,_,ha⟩ := h
  exact ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,ha⟩

variable [IsFractionRing (R n) L] [IsScalarTower ℝ (R n) L]
    {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M] [IsAlgClosed K]
    [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    {ψ : L →ₐ[ℝ] M} {o : Origin K M}

theorem Start.pair (h0 : Start P e c) (h : Valid 1 P)
    (ha : Anchor o (ψ.comp (IsScalarTower.toAlgHom ℝ (R n) L)) e P 0)
    (hj : ∀ is, ψ (ι ((P.graph 0).jet (P.p 1) is)) ∈ fractions o)
    {A : Fin n → PowerSeries K}
    (hc : ∀ i, ψ (ι (c (.inl i))) = algebraMap (PowerSeries K) M (A i))
    (hE : constantCoeff (energy A) = 0 ∧ coeff 1 (energy A) ≠ 0) :
    BothEnds c P 1 e (scale ι (P.u 0) e) := by
  let ρ := IsScalarTower.toAlgHom ℝ (R n) L
  let φ := ψ.comp ρ
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hi : Function.Injective φ := ψ.injective.comp inj
  obtain ⟨s,hs,hu⟩ := ha.scale_outside
  have hne : s ≠ 0 := fun he => hs (he.symm ▸ Subfield.zero_mem _)
  have hp : Anchored φ.toRingHom (fractions o) (P.p 0) (P.u 0) :=
    ⟨P.travel 0,by rw [← h.line 0 (by decide)]; exact ha.point⟩
  have hm := ray_coordinates_mem («ι» := φ.toRingHom) hi hp hu hne h0.first h0.chart
  have ht := first_mark_range (P := P) (c := c) (ψ := ψ) o hm ha.point hj
  let E := cut L c P 1
  obtain ⟨f,δ,hf,hd⟩ := display_subfield o
    (show ∀ r, algebraMap ℝ L r ∈ E from (pathField ℝ ι c 1 P).algebraMap_mem) ht
  have hb (i) : ι (c i) ∈ E := line_le_path
    (IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i))
  have he (i) : f ⟨_,hb (.inl i)⟩ = algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (A i) := by
    apply δ.injective
    rw [← hd.eq,hd.series]
    exact hc i
  have hx := initial_square inj h0.first (fun i => (h0.chart i).1) (h.unit 0 (by decide))
    hb he hE.1 hE.2
  have hm' := (cut_marks L c P 1).position 0 (by decide)
  obtain ⟨hy,hv⟩ := h0.at_cut L h
  have hv' : Scaled ι E (scale ι (P.u 0) e) (P.u 0) :=
    fun i => line_le_path (scale_rational_direction (K := ℝ) inj h0.first
      (fun j => (h0.chart j).1) i)
  have ha' := hd.descend (p := ι ∘ P.p 1) (u := ι ∘ P.u 0) ha.enter hm' hy hv'
  have hl : ι ∘ P.p 1 + (-ι (P.travel 0)) • (ι ∘ P.u 0) = ι ∘ P.p 0 := by
    rw [h.line 0 (by decide)]
    funext i
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
    ring
  refine ⟨K,FractionRing (PowerSeries K),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,f,hf,hx,?_,hd.descend ha.leave hm' hy hv⟩
  exact hl ▸ ha'.shift (-ι (P.travel 0))

end Ivrii.Formal.NullArc
