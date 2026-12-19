module
public import TwoTermWeylLawLean.R9Ivrii.FlowSupport
public import TwoTermWeylLawLean.R9Ivrii.TangentSpanning
public import TwoTermWeylLawLean.R9Ivrii.SymmetricSecant

/-! ## Transporting a generic background along the tangent curve -/

@[expose] public section
noncomputable section
open PowerSeries Set
namespace Ivrii.Formal.RayPlane
open Transport

variable {L K : Type} [Field L] [Field K] {R : RayPlane L}
    {E : Subfield L} {h : R.Ground E} {y : L}

structure Restriction (h : R.Ground E) (A B : Derivation ℤ E E) : Prop where
  left : ∀ x : E, (A x : L) = R.A x
  right : ∀ x : E, (B x : L) = R.B x
  commute : ∀ x, A (B x) = B (A x)
  Aa : A h.a = 1
  Bb : B h.b = 1
  Ab : A h.b = 0
  Ba : B h.a = 0
  consts : ∀ r, A (h.incl r) = 0 ∧ B (h.incl r) = 0

theorem Ground.restrict (h : R.Ground E) : ∃ A B, Restriction h A B := by
  obtain ⟨A,B,hA,hB,hc,ha,hb,ha',hb',hk⟩ := h.operators
  exact ⟨A,B,hA,hB,hc,ha,hb,ha',hb',hk⟩

structure TangentCurve (h : R.Ground E) (y : L) (A B : Derivation ℤ E E)
    (f : L →+* K) (φ : E →+* K) (D : Derivation ℤ K K) : Prop where
  ground : Restriction h A B
  fixed : ∀ r, φ (h.incl r) = f (r : L)
  slope : φ h.a = f (R.slope y)
  offset : φ h.b = f (R.offset y)
  graph : ∀ x, D (f x) = f (R.G y x)
  line : ∀ v, D (φ v) = D (φ h.a) * φ (A v) + D (φ h.b) * φ (B v)
  free : ∃ S : Set E, h.Spans S ∧ AlgebraicIndependent f.fieldRange (fun i : S => φ i.val)

theorem Ground.tangentCurve [CharZero L] (h : R.Ground E)
    (hy : R.D y y = 0) (hb : R.B y ≠ 0) (ht : Transcendental E y) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (A B : Derivation ℤ E E)
      (f : L →+* K) (φ : E →+* K) (D : Derivation ℤ K K), TangentCurve h y A B f φ D := by
  obtain ⟨M,hm,hz,ι,ψ,S,hC,hT,hU,hi,hS⟩ := h.residue hy hb ht
  obtain ⟨A,B,H⟩ := h.restrict
  let K := FractionRing (PowerSeries M)
  let ρ := algebraMap (PowerSeries M) K
  have hρ : Function.Injective ρ := IsFractionRing.injective _ _
  let _ : CharZero K := charZero_of_injective_algebraMap (ρ.comp C).injective
  obtain ⟨D,hD⟩ := fraction_extension (A := PowerSeries M) K (vertical (K := M))
  have hd (x : PowerSeries M) : D (ρ x) = ρ (d⁄dX x) := hD x
  let G := R.G y
  let F := flow ι G
  let a := F (R.slope y)
  let b := F (R.offset y)
  let J := lift ψ A B (d⁄dX a) (d⁄dX b)
  let f := ρ.comp F
  let φ := ρ.comp J
  have hc : J h.a = a ∧ J h.b = b := transport_coords H.Aa H.Bb H.Ab H.Ba
    (hT.trans (flow_initial _ _ _).symm) (hU.trans (flow_initial _ _ _).symm)
  have h1 : φ h.a = ρ a := congrArg ρ hc.1
  have h2 : φ h.b = ρ b := congrArg ρ hc.2
  refine ⟨K,inferInstance,inferInstance,A,B,f,φ,D,H,?_,h1,h2,?_,?_,S,hS,?_⟩
  · intro r
    have hG : G (r : L) = 0 := (common_G hb (R.C_fixed y r.2)).mpr r.2
    have hj : J (h.incl r) = C (ψ (h.incl r)) :=
      solve_constant ψ A B _ _ _ (H.consts r).1 (H.consts r).2
    change ρ (J (h.incl r)) = ρ (flow ι (R.G y) (r : L))
    rw [hj,hC,flow_constant _ _ hG]
  · intro x
    exact (hd (F x)).trans (congrArg ρ (flow_vertical ι G x))
  · intro v
    rw [h1,h2,hd,hd]
    change D (ρ (J v)) = ρ _ * ρ (J (A v)) + ρ _ * ρ (J (B v))
    rw [hd,lift_equation,map_add,map_mul,map_mul]
  · let v := fun i : S => J i.val
    have hi' : AlgebraicIndependent ι.fieldRange (constantCoeff ∘ v) := by
      simpa only [Function.comp_def,v,J,lift_initial] using hi
    obtain ⟨U,hu,_,hv⟩ := independent_over_flows ι G hi' ρ hρ
    have hle : f.fieldRange ≤ U := by
      intro w hw
      obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hw
      exact hu r
    apply (monomial_independence _ _).mpr
    exact subfield_independent hle ((monomial_independence U _).mp hv)

end Ivrii.Formal.RayPlane
