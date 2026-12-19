module
public import TwoTermWeylLawLean.R9Ivrii.MarkedRay

/-! ## Add one quadric block at a known line to a supporting field

The extension is allowed to have degree one. In particular the two
blocks may come from the same surface or conjugate quadrics. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {Q : Quadric n} {e a : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] {F H : Subfield L} {s r : L}

theorem insertRoot_le_of_square (hr : r ^ 2 ∈ F) (h : F ≤ H) (hm : r ∈ H) :
    insertRoot F r ≤ H := by
  intro y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := quadratic_form hr hy
  exact H.add_mem (h hu) (H.mul_mem (h hv) hm)

variable [Algebra ℝ L] [CharZero L]

theorem Quadric.Word.extend (hn : 1 ≤ n) (h : Valid q P) (hw : Q.Word e P q)
    (g : Motion n) (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    (hc : AlgebraicIndependent ℝ c)
    (ha : 0 < q → ∀ i, (g.rotate (P.p 1) + g.shift) (a (some i)) =
      c (.inr i) + c (.inl i) * (g.rotate (P.p 1) + g.shift) (a none))
    (hx : s ≠ 0) (hu : Scaled φ.toRingHom H s (P.u 0))
    (hk : KernelBound (φ ∘ c) (lineField ℝ φ.toRingHom c).toSubfield H) :
    ∃ G : Subfield L, H ≤ G ∧ KernelBound (φ ∘ c) (lineField ℝ φ.toRingHom c).toSubfield G ∧
      Supports φ.toRingHom G P q := by
  let B := (lineField ℝ φ.toRingHom c).toSubfield
  have hreal (x : ℝ) : algebraMap ℝ L x ∈ H :=
    hk.1 ((lineField ℝ φ.toRingHom c).algebraMap_mem x)
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · refine ⟨H,le_rfl,hk,fun x => ?_,fun i hi => by omega,fun i hi => by omega⟩
    change φ (C x) ∈ H
    rw [c_eq_algebraMap,φ.commutes]
    exact hreal _
  obtain ⟨r,hr,hm⟩ := Quadric.moved_mem hn (hw 0 hq).1 φ inj hc (ha hq)
  have hr' : r ^ 2 ∈ B := by rw [hr]; exact linePoly_mem _ _
  have hle := le_insertRoot H r
  have hb : insertRoot B r ≤ insertRoot H r :=
    insertRoot_le_of_square hr' (hk.1.trans hle) (root_mem H r)
  refine ⟨insertRoot H r,hle,hk.radical (Q.moved g e a) hr hr',?_⟩
  exact hw.supports h φ inj (fun x => hle (hreal x)) (fun j => hb (hm j))
    hx (fun j => hle (hu j))

end Ivrii.Formal
