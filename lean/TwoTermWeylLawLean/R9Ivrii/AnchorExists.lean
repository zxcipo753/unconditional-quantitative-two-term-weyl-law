module
public import TwoTermWeylLawLean.R9Ivrii.FixedMark
public import TwoTermWeylLawLean.R9Ivrii.FreePerturbation

/-! ## Existence of an arc anchored at any chosen collision

The formal pencil theorem keeps the position and every individual jet
fixed. Only the normalized incident direction is perturbed. -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n q i : ℕ} {P : Path n}

theorem anchor_exists (hn : 1 ≤ n) (h : Valid q P) (hi : i < q) :
    ∃ (K M : Type) (_ : Field K) (_ : Field M) (_ : Algebra ℝ K) (_ : Algebra ℝ M)
      (_ : Algebra (PowerSeries K) M) (_ : IsScalarTower ℝ (PowerSeries K) M)
      (o : Origin K M) (φ : R n →ₐ[ℝ] M) (e : Axes n),
      Function.Injective φ ∧ Anchor o φ e P i := by
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  let ι := IsScalarTower.toAlgHom ℝ (R n) L
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let p := P.p (i+1)
  let N := (P.graph i).normal p
  have hf : Full p (P.u i) := by
    rw [show p = P.p i + P.travel i • P.u i from h.line i hi]
    exact (h.full_at i hi.le).shift _
  obtain ⟨e,c,he,hc,_⟩ := h.full_at i hi.le
  have hu := fun j => (hc j).1
  obtain ⟨E,hs,hR,hp,hg⟩ := pencil_constants (a := fun j => c (.inl j)) L hf
    (h.unit i hi.le) (h.incidence i hi) (h.transverse i hi) he hu
  have hw : CoordsIn ι.toRingHom E N := (one_jet_support (ι := ι.toRingHom)
    (G := P.graph i) (p := p) hp hg).1
  have hr (t) : algebraMap ℝ L t ∈ E := by rw [← phase_constants n L]; exact hR _
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨K,hK,_,_,j,u,hj⟩ := ambient_extension L (Others r)
  let _ : Algebra ℝ K := (j.comp (algebraMap ℝ L)).toAlgebra
  let j' : L →ₐ[ℝ] K := { j with commutes' := fun _ => rfl }
  obtain ⟨a,ha⟩ := exists_free_direction r hj
  obtain ⟨M,hM,hS,hA,ht,o,ψ,hψ,hx⟩ := pencil_embedding j' hr hs
    (field_perturbation r j ha E)
  let φ := ψ.comp ι
  let τ := j'.comp ι
  have inj : Function.Injective φ := ψ.injective.comp hι
  have hinj : Function.Injective τ := j'.injective.comp hι
  have hreal (x : j.fieldRange) : x ^ 2 ≠ -1 := by
    obtain ⟨t,ht'⟩ := RingHom.mem_fieldRange.mp x.2
    intro h0
    apply phase_real n t
    apply j.injective
    rw [map_pow,ht',map_neg,map_one]
    exact congrArg Subtype.val h0
  refine ⟨K,M,hK,hM,inferInstance,hA,hS,ht,o,φ,e,inj,?_⟩
  exact fixed_mark h hi o inj hinj he hu r hx ha
    (fun t => RingHom.mem_fieldRange.mpr ⟨algebraMap ℝ L t,rfl⟩) hreal
    (fun y => RingHom.mem_fieldRange.mpr ⟨ι y,rfl⟩)
    (fun l => hψ _ (hp l)) (fun l => hψ _ (hw l))

end Ivrii.Formal.NullArc
