module
public import TwoTermWeylLawLean.R9Ivrii.MarkedCut

/-! ## A compatible field embedding through one more admissible reflection -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]
    {K T : Type} [Field K] [Field T] [Algebra ℝ K] [IsAlgClosed K]
    [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T]

local notation "ι" => algebraMap (R n) L

theorem extend_cut (hn : 1 ≤ n) (h : Valid (q+1) P) (h0 : Start P e c)
    (hc : Admissible L c P q (a none)) {f : cut L c P q →+* T} (hf : OverReals K f)
    (ha : RayImage K f a (ι ∘ P.p q) (ι ∘ P.u q)) :
    ∃ g : cut L c P (q+1) →+* T, Extends f g ∧
      RayImage K g a (ι ∘ P.p (q+1)) (ι ∘ P.u (q+1)) := by
  let ρ := IsScalarTower.toAlgHom ℝ (R n) L
  have inj : Function.Injective ρ := IsFractionRing.injective _ _
  have hq := Nat.lt_succ_self q
  have hk : P.u q (a none) ≠ 0 := fun he => ha.1 (by rw [Function.comp_apply,he,map_zero])
  have hl : ι ∘ P.p (q+1) = ι ∘ P.p q + ι (P.travel q) • (ι ∘ P.u q) := by
    rw [h.line q hq]
    funext i
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  have ha' : RayImage K f a (ι ∘ P.p (q+1)) (ι ∘ P.u q) :=
    hl.symm ▸ ha.shift (ι (P.travel q))
  obtain ⟨F,hz,hd,hfit⟩ := hc
  obtain ⟨hz',hw,_⟩ := embedded_reflection h hq inj hz hd
  change RayImage K f a (ρ ∘ P.p (q+1)) (ρ ∘ P.u q) at ha'
  have hy := ha'.algebraic (F := F) hf hz' (incoming_transverse h hq inj hz hd)
  have he := (algebraic_step L h h0.first h0.chart h0.jac hk hy).1
  have hd' : gradient F (ρ ∘ P.p (q+1)) ≠ 0 := fun h' => hw (by rw [h',zero_dotProduct])
  obtain ⟨g,hg,hm,x,hx⟩ := ha'.lift (F := F) hf hn (phase_real (L := L) n) hz' hd' hy
    (D := cut L c P (q+1)) he hfit
  obtain ⟨hne,hs⟩ := h0.at_cut L h
  exact ⟨g,hg,(ha'.extend hg).reflect (ρ := ρ) (P := P) (q := q+1) (i := q) (F := F) (y := x) (hf.extend hg) hn h hq inj hz hd
    ((cut_marks L c P (q+1)).position q hq) hne hs hx⟩

end Ivrii.Formal.NullArc
