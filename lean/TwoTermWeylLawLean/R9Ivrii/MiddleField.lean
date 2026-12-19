module
public import TwoTermWeylLawLean.R9Ivrii.WingDescent

/-! # The two sides of a four-contact interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {u v w y : ℕ}

structure Window (P : Path n) (u v w y : ℕ) : Prop where
  valid : Valid 4 P
  recovery : Recovers P 4
  alg : ∀ i < 4, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))
  first : RankedMark (P.graph 0) (P.p 1) u
  second : RankedMark (P.graph 1) (P.p 2) v
  third : RankedMark (P.graph 2) (P.p 3) w
  last : RankedMark (P.graph 3) (P.p 4) y

theorem Window.reverse (h : Window P u v w y) : Window (P.back 4) y w v u := by
  refine ⟨h.valid.back,h.recovery.reverse h.valid,?_,h.last,h.third,h.second,h.first⟩
  intro i hi
  rw [P.back_contact hi]
  exact h.alg _ (by omega)

theorem Window.essential (h : Window P u v w y) (hn : 1 ≤ n)
    (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hu : Start ((P.suffix 1).suffix 1) f d)
    (hv : Start (((P.suffix 1).suffix 1).suffix 1) k t) :
    let A := singleField P b
    let B := singleField (P.suffix 1) c
    let C := singleField ((P.suffix 1).suffix 1) d
    let D := singleField (((P.suffix 1).suffix 1).suffix 1) t
    (¬ A ≤ B ⊔ (C ⊔ D)) ∧ (¬ D ≤ A ⊔ (B ⊔ C)) := by
  have h3 := h.valid.suffix (by decide : 1+3 ≤ 4)
  have h2 := h3.suffix (by decide : 1+2 ≤ 3)
  constructor
  · intro he
    have hh := drop_recovered_head (q := 3) h.valid hs ht (h.recovery.at_start h.valid hs) (by
      rw [pathField_split_C n h3 (by decide : 1 ≤ 3) ht.first ht.chart hu.first hu.chart]
      change _ ≤ _ ⊔ (pathField ℂ φ d 2 ((P.suffix 1).suffix 1)).toSubfield
      rw [pathField_split_C n h2 (by decide : 1 ≤ 2) hu.first hu.chart hv.first hv.chart]
      exact he)
    exact three_algebraic_exclude hn h3 ht (fun i hi => h.alg (1+i) (by omega))
      (hh.at_start h3 ht)
  intro he
  have hh := h.recovery.scale_at h.valid hs (by decide : 0 ≤ 4) e
  rw [four_fields h.valid hs ht hu hv,← sup_assoc (singleField (P.suffix 1) c),← sup_assoc,sup_eq_left.mpr he] at hh
  have hp := h.valid.prefix (by decide : 3 ≤ 4)
  have hx : scale φ (P.u 0) e ∈ marked P b 3 := by
    rw [marked,pathField_split_C n hp (by decide : 1 ≤ 3) hs.first hs.chart ht.first ht.chart]
    change _ ∈ _ ⊔ (pathField ℂ φ c 2 (P.suffix 1)).toSubfield
    rw [pathField_split_C n (h3.prefix (by decide : 2 ≤ 3)) (by decide : 1 ≤ 2)
      ht.first ht.chart hu.first hu.chart]
    exact hh
  rw [marked,pathField_complex_eq] at hx
  apply three_algebraic_exclude hn hp hs (fun i hi => h.alg i (by omega))
  apply imaginary_descent (fracToAlg n) (phaseI_sq n) (phase_real n)
  rw [scale,map_inv₀]
  exact hx

theorem Window.left (h : Window P u v w y) (hn : 1 ≤ n)
    (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (hu : Start ((P.suffix 1).suffix 1) f d)
    (hv : Start (((P.suffix 1).suffix 1).suffix 1) k t)
    (hA : 4 ≤ u) :
    ∃ m, 3 ≤ m ∧ (v < u → m = u) ∧
      Wing (singleField (P.suffix 1) c) (singleField P b) (scale φ (P.u 2) f) m := by
  have h0 := h.valid.prefix (by decide : 1 ≤ 4)
  have h1 := h.valid.suffix (by decide : 1+1 ≤ 4)
  have ha := RankedMark.outgoing (P := P) h.first h0 hs ht
  have hb := RankedMark.sheet (P := P.suffix 1) h.second h1 ht
  have hc := ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz := scale_square («ι» := φ) (phaseEmb_injective n) ht.first (fun i => (ht.chart i).1)
    (h1.unit 0 (Nat.zero_le _))
  by_cases hl : v < u
  · obtain ⟨T,ho,hle,_,_,_,N,δ,s,hN⟩ := hb.unequal ha h.second.lower hl hc hz
    rw [sup_comm] at s
    exact ⟨u,by omega,fun _ => rfl,N,δ,s,fun hx => ho ((Start.transport h1 ht hu
      (le_sup_left.trans hle)).mpr (hN hx))⟩
  obtain ⟨G,hz',hir,hd,_⟩ := h.second.equation
  have hb' := h1.algebraic_sheet ht ⟨G,hz',hir,by have := h.second.lower; omega⟩
  rcases (h0.high_outgoing hs ht (h.first.high hA)).over_algebraic hb' hc hz with he|⟨N,m,δ,hm,s,ho⟩
  · exact ((h.essential hn hs ht hu hv).1 ((le_sup_left.trans he.ge).trans le_sup_left)).elim
  exact ⟨m,hm,fun hh => (hl hh).elim,N,δ,s,fun hx =>
    ho ((Start.transport h1 ht hu (s.hEH.trans s.hHN)).mpr hx)⟩

theorem Window.right (h : Window P u v w y)
    (hu : Start ((P.suffix 1).suffix 1) f d)
    (hv : Start (((P.suffix 1).suffix 1).suffix 1) k t)
    (hw : w < y) :
    Wing (singleField ((P.suffix 1).suffix 1) d)
      (singleField (((P.suffix 1).suffix 1).suffix 1) t) (scale φ (P.u 2) f) y := by
  have h2 := h.valid.suffix (by decide : 1+3 ≤ 4)
  have h3 := h2.suffix (by decide : 1+2 ≤ 3)
  have h₃ := h3.suffix (by decide : 1+1 ≤ 2)
  have h₂ := h3.prefix (by decide : 1 ≤ 2)
  have ha := RankedMark.outgoing (P := (P.suffix 1).suffix 1) h.third h₂ hu hv
  have hb := RankedMark.sheet (P := ((P.suffix 1).suffix 1).suffix 1) h.last h₃ hv
  have hc := ((independent_of_jacobian hv.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hz := scale_square («ι» := φ) (phaseEmb_injective n) hv.first (fun i => (hv.chart i).1)
    (h₃.unit 0 (Nat.zero_le _))
  obtain ⟨T,ho,hle,_,_,_,N,δ,s,hN⟩ := ha.unequal hb h.third.lower hw hc hz
  rw [sup_comm] at s
  exact ⟨N,δ,s,fun hx => ho ((Start.transport h₂ hu hv (le_sup_left.trans hle)).mp (hN hx))⟩

end Ivrii.Formal
