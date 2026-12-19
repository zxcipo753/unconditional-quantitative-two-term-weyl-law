module
public import TwoTermWeylLawLean.R9Ivrii.AnchorLift

/-! ## A constant mark supplies both arcs, all supporting data, and a forbidden scale -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n i q : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] {e : Axes n} {c : Vars n → R n}
    {P : Path n} {φ : R n →ₐ[ℝ] M} {τ : R n →ₐ[ℝ] K} {a : Fin n → K} {T : Subfield K}

theorem fixed_mark (h : Valid q P) (hi : i < q) (o : Origin K M)
    (inj : Function.Injective φ) (hinj : Function.Injective τ)
    (he : MvPowerSeries.constantCoeff (P.u i (e none)) ≠ 0)
    (hc : ∀ j, P.u i (e (some j)) = c (.inl j) * P.u i (e none))
    (r : Fin n) (hs : ∀ j, φ (c (.inl j)) = algebraMap (PowerSeries K) M (perturb r a j))
    (hf : FreeDirection T a) (hR : ∀ t, algebraMap ℝ K t ∈ T) (hr : ∀ x : T, x ^ 2 ≠ -1)
    (hm : ∀ y, τ y ∈ T)
    (hp : ∀ j, φ (P.p (i+1) j) = constantMap M (τ (P.p (i+1) j)))
    (hw : ∀ j, φ ((P.graph i).normal (P.p (i+1)) j) =
      constantMap M (τ ((P.graph i).normal (P.p (i+1)) j))) :
    Anchor o φ e P i := by
  obtain ⟨hd,hu⟩ := lift_direction inj he hc hs
  obtain ⟨hn,hb⟩ := lift_bounce h hi hinj hw
  let z := τ ∘ P.p (i+1)
  have hz : FullPosition z := full_position hinj (u := P.u i) (by
    rw [h.line i hi]
    exact (h.full_at i hi.le).shift _)
  have h0 : FreeDirection T (constantCoeff ∘ perturb r a) := (perturb_origin r a).symm ▸ hf
  have ht := double_pencil (z := z) h0 hR hr (fun j => hm (P.p (i+1) j)) hz
    (fun j => hm ((P.graph i).normal (P.p (i+1)) j)) hn hd hu hb
  rw [← show φ ∘ P.p (i+1) = constantMap M ∘ z from funext hp] at ht
  refine ⟨ht.1,ht.2,?_,?_,scale_obstruction o inj he hc (h.unit i hi.le)
    (hf.pencil hR hr (fun j => hm (P.p (i+1) j)) hz e) r hs⟩
  · intro j
    change φ (P.p (i+1) j) ∈ fractions o
    rw [hp]
    exact in_fractions o _
  · intro j
    change φ ((P.graph i).normal (P.p (i+1)) j) ∈ fractions o
    rw [hw]
    exact in_fractions o _

end Ivrii.Formal.NullArc
