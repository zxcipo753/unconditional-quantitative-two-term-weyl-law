module
public import TwoTermWeylLawLean.R9Ivrii.MarkDisplay

/-! ## Continuing the same optical word across a free mark with prescribed jet parameters -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {I K L M T : Type} [Field K] [Field L] [Field M] [Field T]
    [Algebra (PowerSeries K) M] [Algebra (PowerSeries K) T]
    {n q : ℕ} {P : Path n} {e a : Axes n} {c : Vars n → R n}
    [Algebra ℝ K] [Algebra ℝ L] [Algebra ℝ M] [Algebra (R n) L]
    {ψ : L →ₐ[ℝ] M} {δ : T →+* M}

local notation "ι" => algebraMap (R n) L

omit [Algebra ℝ L] in
theorem normal_equation (h : Valid (q+1) P) (inj : Function.Injective ι) :
    let N := ι ∘ (P.graph q).normal (P.p (q+1))
    N ⬝ᵥ N ≠ 0 ∧ bounce N (ι ∘ P.u q) = (N ⬝ᵥ N) • (ι ∘ P.u (q+1)) := by
  let N := (P.graph q).normal (P.p (q+1))
  have hq := Nat.lt_succ_self q
  have he : bounce N (P.u q) = (N ⬝ᵥ N) • P.u (q+1) := by
    have hh : (N ⬝ᵥ N) • (P.u q - P.u (q+1)) = (2 * (P.u q ⬝ᵥ N)) • N := h.reflection q hq
    rw [bounce,dotProduct_comm N (P.u q),← hh,smul_sub,sub_sub_cancel]
  dsimp only
  rw [← RingHom.map_dotProduct,← map_bounce,he]
  refine ⟨(map_ne_zero_iff ι inj).mpr (normal_sq_ne h hq),?_⟩
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_mul]
  rfl

variable [IsFractionRing (R n) L] [IsScalarTower ℝ (R n) L]

theorem Tracks.advance (h0 : Start P e c) (h : Valid (q+1) P)
    {f : cut L c P q →+* T} (hf : Displays K f ψ.toRingHom δ)
    {w : I → L} {z : I → K} {r : Axis n → K}
    {τ : hull (Sum.elim w (ι ∘ P.p (q+1))) →+* PowerSeries K}
    (ht : Tracks ψ (Sum.elim w (ι ∘ P.p (q+1))) (Sum.elim z r) τ)
    (hj : ∀ is, ι ((P.graph q).jet (P.p (q+1)) is) ∈ hull (Sum.elim w (ι ∘ P.p (q+1))))
    (hi : AlgebraicIndependent ℝ r) {A : Fin n → PowerSeries K} {d : M}
    (ha : FreeDirection (trackedField τ) (constantCoeff ∘ A)) (hd : d ≠ 0)
    (hu : ψ ∘ (ι ∘ P.u q) = d • vector a (algebraMap (PowerSeries K) M ∘ A)) :
    ∃ g : cut L c P (q+1) →+* T, Extends f g ∧
      RayImage K g a (ι ∘ P.p (q+1)) (ι ∘ P.u (q+1)) := by
  let s := Sum.elim w (ι ∘ P.p (q+1))
  have hp : CoordsIn ι (hull s) (P.p (q+1)) := fun i => in_hull s (.inr i)
  obtain ⟨g,hg,hg'⟩ := ht.enlarge hf hp hj
  have hm := (one_jet_support (G := P.graph q) hp hj).1
  obtain ⟨hn,hb⟩ := normal_equation h (L := L) (IsFractionRing.injective _ _)
  have hv := ht.outgoing (N := ι ∘ (P.graph q).normal (P.p (q+1)))
    (v := ι ∘ P.u (q+1)) (u := ι ∘ P.u q) (e := a) (A := A)
    (phase_real n) ha hm hi hn hb hd hu
  obtain ⟨hx,hs⟩ := h0.at_cut L h
  exact ⟨g,hg,hg'.descend hv ((cut_marks L c P (q+1)).position q (Nat.lt_succ_self q)) hx hs⟩

end Ivrii.Formal.NullArc
