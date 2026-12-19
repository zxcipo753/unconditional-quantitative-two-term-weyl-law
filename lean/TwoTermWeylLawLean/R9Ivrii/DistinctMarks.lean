module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicLink

/-! # Strict growth at nonquadratic contacts and the middle of a four-mark interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

def DifferentMarks (P : Path n) : Prop :=
  ∀ e b a c, Start P e b → Start (P.suffix 1) a c →
    singleField P b ≠ singleField (P.suffix 1) c

theorem Valid.different_right (h : Valid 2 P) (ht : P.travel 1 ≠ 0)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1))
    (hr : NonquadricMirror (P.graph 1)) : DifferentMarks P := by
  intro e b a c hs hu he
  obtain ⟨F,hz,hir,hd⟩ := hr
  have hdeg := h.second_degree hs hu ha hz hir (by omega) ht
  let K := singleField P b
  let y := phaseEmb n (P.p 2 (a none))
  have hy : y ∈ K := by
    unfold K
    rw [he]
    exact (path_contains (q := 1) (P := P.suffix 1) («ι» := φ) (c := c) (K := ℂ)
      (fun r => ⟨(r : ℂ),phaseEmb_C n r⟩)).position 0 Nat.one_pos _
  have hint : IsIntegral K y := (isAlgebraic_algebraMap (A := PhaseAlg n) (⟨y,hy⟩ : K)).isIntegral
  exact ((minpoly.two_le_natDegree_iff hint).mp
    ((show 2 ≤ F.totalDegree - 1 by omega).trans hdeg)) ⟨⟨y,hy⟩,rfl⟩

theorem DifferentMarks.grows (hd : DifferentMarks P) (h : Valid 2 P) (hs : Start P e b)
    (ha : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    cut (PhaseFrac n) b P 2 ≠ cut (PhaseFrac n) b P 1 := by
  obtain ⟨a,c,hf,hc,hj⟩ := h.full_at 1 (by decide)
  have ht : Start (P.suffix 1) a c := ⟨hf,hc,hj⟩
  intro he
  exact hd e b a c hs ht (h.equal_pair hs ht
    (fun i hi hn => ha i hi (.inl ((h.nonalgebraic_at hi).mp hn)))
    (fun i hi hp => ha i hi (.inr hp)) he)

theorem four_light_ends (hn : 1 ≤ n) (h : Valid 4 P)
    (ha : ∀ i < 4, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hl : LightMark (P.p 1)) (hr : LightMark (P.p 4))
    (hd : DifferentMarks (P.suffix 1)) : ¬ Recovers P 4 := by
  rintro ⟨e,b,hs,hx⟩
  have hv := h.suffix (by decide : 1+2 ≤ 4)
  obtain ⟨a,c,hf,hc,hj⟩ := hv.full
  have ht : Start (P.suffix 1) a c := ⟨hf,hc,hj⟩
  have hp : ∀ i < 2, ¬ PlaneOrNonalgebraic ((P.suffix 1).graph i)
      ((P.suffix 1).p (i+1)) := fun i hi => ha (1+i) (by omega)
  have H := ht.algebraic_pair hn hv hp (hd.grows hv ht hp)
  exact (H.prepend hn (h.prefix (by decide)) ht hs hl).exclude_light hn h hs hr
    (scale_at_earlier_cut (PhaseFrac n) hs h (by decide : 1 ≤ 4) hx a)

end Ivrii.Formal
