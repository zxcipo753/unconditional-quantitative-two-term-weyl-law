module
public import TwoTermWeylLawLean.R9Ivrii.FourWord
public import TwoTermWeylLawLean.R9Ivrii.MarkedRegularWord

/-! # Arbitrarily separated nonquadratic mirrors

The intervening block need only be regular over its two boundary lines.
Over this block the two outside sheets retain their symmetric groups.
No disjointness assumption between the two normal closures is needed. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord

variable {M : Type} [Field M] [CharZero M] {K E T H L N D : Subfield M} {m r : ℕ}
  {δ ε : M}

theorem SymSplit.exclude_across_regular
    (s : SymSplit K H N m δ) (hm : 3 ≤ m)
    (t : SymSplit E L D r ε) (hr : 3 ≤ r)
    (hl : RegularOver K T) (ht : RegularOver E T)
    {z : M} (hz : z^2 ∈ K) (ho : z ∉ N) : z ∉ H ⊔ (T ⊔ L) := by
  have a := s.regular_base_change hl.1 hl.2
  have b := t.regular_base_change ht.1 ht.2
  have hkn := s.hEH.trans s.hHN
  have hfree := hl.free.algebraic_ext hkn (isAlgebraic_of_symSplit s)
  have hn : z ∉ N ⊔ T := by
    rw [sup_comm]
    intro hx
    apply ho
    apply hfree.regular_sup z hx
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := M) (⟨_,hkn hz⟩ : N)
  have hnot : z ∉ L ⊔ T := fun hx =>
    hn (le_sup_right (a := N) ((b.preservesSquares hr).2 z hx (hl.1 hz)))
  have he := a.exclude_sup hm (Or.inr b.simple) (hl.1 hz) hn hnot
  rw [sup_assoc,sup_comm L T,sup_left_idem] at he
  exact he

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

def NonquadricMirror (G : Graph n) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval G.plot F = 0 ∧
    Irreducible (complexifyPoly (Axis n) F) ∧ 3 ≤ F.totalDegree

theorem Valid.nonquadric_sheet (h : Valid 1 P) (hs : Start P e b)
    (hg : NonquadricMirror (P.graph 0)) :
    ∃ N m δ, 3 ≤ m ∧ SymSplit (lineField ℂ φ b).toSubfield
      (pathField ℂ φ b 1 P).toSubfield N m δ ∧ scale φ (P.u 0) e ∉ N := by
  obtain ⟨F,hz,hir,hd⟩ := hg
  obtain ⟨δ,s⟩ := h.symmetric_contact hs hz hir (by omega)
  obtain ⟨_,⟨w⟩⟩ := h.section_tangent hs hz hir (by omega)
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ b) :=
    ((independent_of_jacobian hs.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hy := (h.incidence 0 Nat.one_pos).section_root
    (fun j => (incident_shift_coordinates h hs.chart j).2) hz
  exact ⟨_,_,δ,hd,s,w.no_direction hc hir (by omega) hy
    (scale_square («ι» := φ) (phaseEmb_injective n)
      hs.first (fun i => (hs.chart i).1) (h.unit 0 (Nat.zero_le _)))⟩

theorem formal_separated (h : Valid (q+3) P) (hi : IdentityOnLines (q+3) P g)
    (hn : 1 ≤ n) (hl : NonquadricMirror (P.graph 0))
    (hr : NonquadricMirror (P.graph (1+q)))
    (hf : ∀ i < q, (P.graph (1+i)).nonalgebraic) : action (q+3) P g = 0 := by
  obtain ⟨e,b,he,hb,hj⟩ := h.full
  obtain ⟨a,c,ha,hc,hk⟩ := h.full_at 1 (by omega)
  have hs : Start P e b := ⟨he,hb,hj⟩
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hk⟩
  let Q := P.suffix 1
  have hv : Valid (q+1) Q := h.suffix (by omega : 1+(q+1) ≤ q+3)
  obtain ⟨f,d,hf',hd,hd'⟩ := hv.full_at q (by omega)
  have hu : Start (Q.suffix q) f d := ⟨hf',hd,hd'⟩
  have hr' : Start (Q.back q) f d := ⟨hf',hd,hd'⟩
  have h₀ := h.prefix (by omega : 1 ≤ q+3)
  have h₁ := hv.prefix (Nat.le_succ _)
  have h₂ := hv.suffix (by omega : q+1 ≤ q+1)
  obtain ⟨N,m,δ,hm,s,ho⟩ := h₀.back.nonquadric_sheet
    (show Start (P.back 1) a c from ⟨ha,hc,hk⟩) hl
  obtain ⟨D,r,ε,hrd,t,_⟩ := h₂.nonquadric_sheet hu hr
  have hreg := regular_path h₁ ht hf
  have hreg' := regular_path h₁.back hr' (fun i hi => hf (q-(i+1)) (by omega))
  rw [← pathField_reverse_C n h₁ ht.first ht.chart hf' hd] at hreg'
  have hsq := (scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    ht.first (fun i => (ht.chart i).1)).square (hv.unit 0 (Nat.zero_le _))
  by_contra hne
  have hx := orientation_at_cut_C (q := q+2) hn h hi hne hs (by omega : 1 ≤ q+2) a
  rw [pathField_split_C n (h.prefix (Nat.le_succ _)) (by omega : 1 ≤ q+2)
    he hb ha hc,pathField_reverse_C n h₀ he hb ha hc,show q+2-1 = q+1 by omega] at hx
  change scale φ (P.u 1) a ∈ _ ⊔ (pathField ℂ φ c (q+1) Q).toSubfield at hx
  rw [pathField_split_C n hv (Nat.le_succ _) ht.first ht.chart hf' hd,
    show q+1-q = 1 by omega] at hx
  exact s.exclude_across_regular hm t hrd hreg hreg' hsq ho hx

end Ivrii.Formal
