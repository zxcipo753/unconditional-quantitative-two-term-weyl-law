module
public import TwoTermWeylLawLean.R9Ivrii.PolynomialNormal
public import TwoTermWeylLawLean.R9Ivrii.PhaseReality

/-! ## Real position field and reflected gradient under an arbitrary phase embedding -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n q i : ℕ} {P : Path n} {F : MvPolynomial (Axis n) ℝ}
    {M : Type} [Field M] [Algebra ℝ M] {φ : R n →ₐ[ℝ] M}

theorem phase_position_real (inj : Function.Injective φ) (p : V n)
    (x : coords (φ ∘ p)) : x ^ 2 ≠ -1 := by
  let L := FractionRing (R n)
  let f : L →+* M := IsFractionRing.lift (g := φ.toRingHom) inj
  have hm (t : R n) : φ t ∈ f.fieldRange :=
    RingHom.mem_fieldRange.mpr ⟨algebraMap (R n) L t,IsFractionRing.lift_algebraMap inj t⟩
  have hh : coords (φ ∘ p) ≤ f.fieldRange :=
    coords_le (fun r => by rw [← φ.commutes r]; exact hm _) (fun j => hm _)
  obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp (hh x.2)
  intro he
  apply phase_real n z
  apply f.injective
  rw [map_pow,hz,map_neg,map_one]
  exact congrArg Subtype.val he

theorem embedded_reflection (h : Valid q P) (hi : i < q) (inj : Function.Injective φ)
    (hz : MvPolynomial.aeval (P.p (i+1)) F = 0) (hg : gradient F (P.p (i+1)) ≠ 0) :
    let p := φ ∘ P.p (i+1)
    let w := gradient F p
    MvPolynomial.aeval p F = 0 ∧ w ⬝ᵥ w ≠ 0 ∧
      bounce w (φ ∘ P.u i) = (w ⬝ᵥ w) • (φ ∘ P.u (i+1)) := by
  intro p w
  obtain ⟨hn,hb⟩ := gradient_bounce h hi hz hg
  let f := φ.toRingHom
  have hc : ∀ r, f (algebraMap ℝ (R n) r) = algebraMap ℝ M r := φ.commutes
  have he : f ∘ gradient F (P.p (i+1)) = w := map_gradient hc F _
  refine ⟨?_,?_,?_⟩
  · change MvPolynomial.aeval (f ∘ P.p (i+1)) F = 0
    rw [← map_aeval hc,hz,map_zero]
  · rw [← he,← RingHom.map_dotProduct]
    exact (map_ne_zero_iff f inj).mpr hn
  · change bounce w (f ∘ P.u i) = (w ⬝ᵥ w) • (f ∘ P.u (i+1))
    rw [← he,← map_bounce,hb,← RingHom.map_dotProduct]
    funext j
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]

theorem embedded_normal (h : Valid q P) (hi : i < q) (inj : Function.Injective φ)
    (hz : MvPolynomial.aeval (P.p (i+1)) F = 0) (hg : gradient F (P.p (i+1)) ≠ 0)
    (j : Axis n) : φ ((P.graph i).normal (P.p (i+1)) j) ∈ coords (φ ∘ P.p (i+1)) := by
  let p := P.p (i+1)
  let G := P.graph i
  let N := G.normal p
  let T := coords (φ ∘ p)
  obtain ⟨k,hk,he⟩ := gradient_normal h hi hz hg
  have hm (l : Axis n) : φ k * φ (N l) ∈ T := by
    have ht := gradient_mem F (φ.toRingHom ∘ p) l
    rw [← map_gradient (f := φ.toRingHom) φ.commutes,he,Function.comp_apply,
      Pi.smul_apply,smul_eq_mul,map_mul] at ht
    exact ht
  have h1 : φ k ∈ T := by simpa [N,Graph.normal] using hm (G.axes none)
  have hn := (map_ne_zero_iff φ inj).mpr hk
  exact show φ (N j) ∈ T from by simpa [hn] using T.div_mem (hm j) h1

end Ivrii.Formal.NullArc
