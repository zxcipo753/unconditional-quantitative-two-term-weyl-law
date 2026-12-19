module
public import TwoTermWeylLawLean.R9Ivrii.JetParameters

/-! ## A free height and enough independent parameters for all individual jets -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal.NullArc

variable {n q : ℕ} {e : Axes n} {c : Vars n → R n} {P : Path n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

local notation "ι" => algebraMap (R n) L

def FreeCut (c : Vars n → R n) (P : Path n) (q : ℕ) : Prop :=
  ∃ k, Transcendental (cut L c P q) (ι (P.p (q+1) k))

omit [CharZero L] in
theorem Start.contact_coords (h0 : Start P e c) (h : Valid (q+1) P)
    {k : Axis n} (hk : P.u q k ≠ 0) :
    CoordsIn ι (insertRoot (cut L c P q) (ι (P.p (q+1) k))) (P.p (q+1)) := by
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨⟨t,ht⟩,hs,hx⟩ := path_incoming h inj (K := ℝ)
    (fun r => ⟨r,phase_constants n L r⟩) h0.first h0.chart
  let F := cut L c P q
  let y := ι (P.p (q+1) k)
  exact Anchored.from_coordinate inj ⟨t,fun i => le_insertRoot F y (ht i)⟩
    (fun i => le_insertRoot F y (hs i)) (h.unit q (Nat.le_succ q)) hx hk (root_mem _ _)

omit [CharZero L] in
theorem Start.free_height (h0 : Start P e c) (h : Valid (q+1) P)
    (hf : FreeCut L c P q) {k : Axis n} (hk : P.u q k ≠ 0) :
    Transcendental (cut L c P q) (ι (P.p (q+1) k)) := by
  obtain ⟨j,hj⟩ := hf
  intro hy
  let F := cut L c P q
  let H := algebraicClosure F L
  have he : insertRoot F (ι (P.p (q+1) k)) ≤ H.toSubfield :=
    insertRoot_le (fun x hx => H.algebraMap_mem ⟨x,hx⟩) (mem_algebraicClosure_iff.mpr hy)
  exact hj (mem_algebraicClosure_iff.mp (he (h0.contact_coords L h hk j)))

theorem Start.free_parameters (h0 : Start P e c) (h : Valid (q+1) P)
    (hf : FreeCut L c P q) {k : Axis n} (hk : P.u q k ≠ 0) :
    ∃ t : Set L,
      AlgebraicIndependent (cut L c P q)
        (Sum.elim (Subtype.val : t → L) (fun _ : Unit => ι (P.p (q+1) k))) ∧
      ∀ is, IsAlgebraic (generated (coords (ι ∘ P.p (q+1))) t)
        (ι ((P.graph q).jet (P.p (q+1)) is)) := by
  let F := cut L c P q
  let p := ι ∘ P.p (q+1)
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hq := Nat.lt_succ_self q
  obtain ⟨a,b,hb,hl,hj⟩ := h.full_at q hq.le
  have hl' := incident_shift_coordinates h hl
  obtain ⟨hr,W,D,hW,hD,hd,hF⟩ := incoming_frame L h h0.first h0.chart h0.jac hb hl' hj
  let y := ι (P.p (q+1) (a none))
  have hu : P.u q (a none) ≠ 0 := fun he => hb (by rw [he,map_zero])
  have hy := h0.free_height L h hf hu
  obtain ⟨hp,hjet⟩ := pencilOp_fixes inj (h.incidence q hq) (h.transverse q hq) hb hl' hD hd
  have hz : ∀ i, pencilOp D y i y = 0 := hp (a none)
  have hconst : stationary D ≤ coords p := by
    intro x hx
    obtain ⟨r,hr'⟩ := frame_constants hW hD hx
    rw [hr',phase_constants]
    exact real_coords p r
  have hle := pencil_position (b := ι ∘ b) (e := a) (frame_commute hW hD hd) hF hd hr
    hconst hy hz rfl (by
      intro i
      simp only [p,Function.comp_apply,(hl' i).2,map_add,map_mul])
  obtain ⟨t,hi,ht⟩ := stationary_parameters (pencilOp_stable hF hz) hle
  have he : insertRoot F (p k) ≤ insertRoot F y :=
    insertRoot_le (le_insertRoot _ _) (h0.contact_coords L h hu k)
  refine ⟨t,independent_height_parameters (h0.free_height L h hf hk) ?_,fun is => ht _ (hjet is)⟩
  exact (monomial_independence _ _).mpr
    (subfield_independent he ((monomial_independence _ _).mp hi))

end Ivrii.Formal.NullArc
