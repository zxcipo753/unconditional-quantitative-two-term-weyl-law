module
public import TwoTermWeylLawLean.R9Ivrii.BothEnds

/-! ## One completely unrestricted initial contact, including all its jets -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem Start.arbitrary (h0 : Start P e c) (hn : 1 ≤ n) (h : Valid 1 P) :
    BothEnds c P 1 e (scale (algebraMap (R n) L) (P.u 0) e) := by
  let ι := IsScalarTower.toAlgHom ℝ (R n) L
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let p := P.p 1
  let N := (P.graph 0).normal p
  have hi : 0 < 1 := Nat.zero_lt_one
  have hf : Full p (P.u 0) := by
    rw [show p = P.p 0 + P.travel 0 • P.u 0 from h.line 0 hi]
    exact h.full.shift _
  have hu := fun j => (h0.chart j).1
  obtain ⟨E,hs,hR,hp,hg⟩ := pencil_constants (a := fun j => c (.inl j)) L hf
    (h.unit 0 hi.le) (h.incidence 0 hi) (h.transverse 0 hi) h0.first hu
  have hw : CoordsIn ι.toRingHom E N := (one_jet_support (ι := ι.toRingHom)
    (G := P.graph 0) (p := p) hp hg).1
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
    intro hh
    apply phase_real n t
    apply j.injective
    rw [map_pow,ht',map_neg,map_one]
    exact congrArg Subtype.val hh
  have hreal' (t) : algebraMap ℝ K t ∈ j.fieldRange :=
    RingHom.mem_fieldRange.mpr ⟨algebraMap ℝ L t,rfl⟩
  have hm (y) : τ y ∈ j.fieldRange := RingHom.mem_fieldRange.mpr ⟨ι y,rfl⟩
  have hfix := fixed_mark h hi o inj hinj h0.first hu r hx ha hreal' hreal hm
    (fun l => hψ _ (hp l)) (fun l => hψ _ (hw l))
  have hc := ha.pencil (z := τ ∘ p) hreal' hreal (fun i => hm _) (full_position hinj hf) e
  apply h0.pair (ψ := ψ) (o := o) h hfix _ hx (energy_simple r hc)
  intro is
  rw [hψ _ (hg is)]
  exact in_fractions o _

end Ivrii.Formal.NullArc
