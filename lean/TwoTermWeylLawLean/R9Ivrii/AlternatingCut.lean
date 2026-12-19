module
public import TwoTermWeylLawLean.R9Ivrii.SharedAction

/-! # Successive free contacts separated by an algebraic contact -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


structure Striped (P : Path n) (g : Motion n) : Prop extends Eight P g where
  first : FreePos P 0

theorem Striped.parity (h : Striped P g) (hn : 1 ≤ n) :
    FreePos P 0 ∧ ¬ FreePos P 1 ∧ FreePos P 2 ∧ ¬ FreePos P 3 ∧
    FreePos P 4 ∧ ¬ FreePos P 5 ∧ FreePos P 6 ∧ ¬ FreePos P 7 := by
  have hp := h.alternates hn
  have h1 := (hp 0 (by decide)).mp h.first
  have h2 : FreePos P 2 := by by_contra he; exact h1 ((hp 1 (by decide)).mpr he)
  have h3 := (hp 2 (by decide)).mp h2
  have h4 : FreePos P 4 := by by_contra he; exact h3 ((hp 3 (by decide)).mpr he)
  have h5 := (hp 4 (by decide)).mp h4
  have h6 : FreePos P 6 := by by_contra he; exact h5 ((hp 5 (by decide)).mpr he)
  exact ⟨h.first,h1,h2,h3,h4,h5,h6,(hp 6 (by decide)).mp h6⟩

theorem Path.after_one (P : Path n) (i : ℕ) : (P.suffix i).suffix 1 = P.suffix (i+1) := by
  simp [Path.suffix,Nat.add_assoc]

set_option maxHeartbeats 400000 in
theorem Striped.free (h : Striped P g) (hn : 1 ≤ n) (hs : Start (P.suffix 3) e b) :
    FreeCut (PhaseFrac n) b (P.suffix 3) 3 := by
  obtain ⟨h0,_,_,h3,h4,h5,h6,h7⟩ := h.parity hn
  have hv := h.valid.suffix (by decide : 3+5 ≤ 8)
  have hw := h.valid.suffix (by decide : 4+4 ≤ 8)
  have hp := h.valid.prefix (by decide : 5 ≤ 8)
  obtain ⟨a,c,ha,hc,hj⟩ := hw.full
  obtain ⟨f,d,hf,hd,hk⟩ := h.valid.full_at 5 (by decide)
  have ht : Start (P.suffix 4) a c := ⟨ha,hc,hj⟩
  have hu : Start (P.suffix 5) f d := ⟨hf,hd,hk⟩
  have hr : Start (P.back 5) f d := ⟨hf,hd,hk⟩
  let K := cut (PhaseFrac n) c (P.suffix 4) 1
  let A := cut (PhaseFrac n) c (P.suffix 4) 4
  have hkB : K ≤ cut (PhaseFrac n) d (P.back 5) 5 := by
    unfold K cut
    rw [reverse_segment (PhaseFrac n) hp (by decide : 4+1 = 5) ha hc hf hd]
    exact path_mono _ _ _ (by decide : 1 ≤ 5)
  have hA : scale ι (P.u 5) f ∉ A := by
    intro hx
    obtain ⟨l,w,hl,hw',hj'⟩ := hw.back.full
    have hs' : Start ((P.suffix 4).back 4) l w := ⟨hl,hw',hj'⟩
    have hrev := (reversed_field (PhaseFrac n) hw ha hc hl hw').1
    have hm : scale ι (P.u 5) f ∈ cut (PhaseFrac n) w ((P.suffix 4).back 4) 4 := by
      unfold cut
      rw [← hrev]
      exact hx
    have hx' : scale ι (((P.suffix 4).back 4).u 0) l ∈ cut (PhaseFrac n) w ((P.suffix 4).back 4) 4 := by
      obtain ⟨_,hscaled⟩ := hs'.at_cut (PhaseFrac n) (hw.back.prefix (by decide : 3 ≤ 4))
      let J := cut (PhaseFrac n) w ((P.suffix 4).back 4) 4
      have ht : scale ι (((P.suffix 4).back 4).u 0) l * ι (P.u 5 (f none)) ∈ J :=
        path_mono ℝ ι w (by decide : 3 ≤ 4) (hscaled (f none))
      have hz : ι (P.u 5 (f none)) ≠ 0 := by
        intro he
        have hh := IsFractionRing.injective (R n) (PhaseFrac n) (he.trans (map_zero _).symm)
        exact hf (by rw [hh,map_zero])
      have hx'' := J.mul_mem ht hm
      unfold scale at hx''
      rw [mul_assoc,mul_inv_cancel₀ hz,mul_one] at hx''
      exact hx''
    obtain ⟨u,y,hq,hz⟩ := Recovers.trim (P := (P.suffix 4).back 4)
      ⟨l,w,hs',hx'⟩ hw.back (by decide : 3 ≤ 4) (fun i hi hj'' => by
        obtain rfl : i = 3 := by omega
        exact h4)
    exact three_nonplanar hn (hw.back.prefix (by decide)) hq (h.nonlinear hn 6 (by decide)) hz
  have hB : scale ι (P.u 5) f ∉ cut (PhaseFrac n) d (P.back 5) 5 := by
    intro hx
    have hh : Recovers (P.back 5) 5 := ⟨f,d,hr,hx⟩
    have hh' := hh.trim hp.back (by decide : 4 ≤ 5) (fun i hi hj' => by
      obtain rfl : i = 4 := by omega
      exact h0)
    have v := hp.back.prefix (by decide : 4 ≤ 5)
    obtain ⟨u,w,hs',hz⟩ := (hh'.reverse v).trim v.back (by decide : 3 ≤ 4)
      (fun i hi hj' => by
        obtain rfl : i = 3 := by omega
        exact h4)
    exact three_nonplanar hn (v.back.prefix (by decide)) hs' (h.nonlinear hn 2 (by decide)) hz
  by_contra hne
  refine split_shared (r := 5) (s := 3) h.valid h.closes h.nonzero hr hu
    (K := K) (by
      intro x hx
      unfold K cut
      rw [reverse_segment (PhaseFrac n) hp (by decide : 4+1 = 5) ha hc hf hd]
      exact line_le_path hx) hkB (path_mono _ _ _ (by decide : 1 ≤ 4))
    (by
      have hu' : Start ((P.suffix 4).suffix 1) f d := ⟨hf,hd,hk⟩
      have he := cut_prepend hw ht hu'
      rw [P.after_one] at he
      exact he) ?_ hA hB
  · intro x hx
    have hy : IsAlgebraic A x := isAlgebraic_algebraMap (A := PhaseFrac n) (⟨_,hx⟩ : A)
    have hz := ((algebraic_contact (PhaseFrac n) hw ha hc hj h7).2 x).mp hy
    have v := hw.prefix (by decide : 3 ≤ 4)
    obtain ⟨l,w,hl,_,_⟩ := v.full_at 2 (by decide)
    have he : IsAlgebraic (cut (PhaseFrac n) c (P.suffix 4) 2) (ι (P.p 7 (l none))) := by
      have htc : Start ((P.suffix 3).suffix 1) a c := ⟨ha,hc,hj⟩
      have eqv := cut_drop_alg (hv.prefix (by decide : 3 ≤ 5)) hs htc h3 (ι (P.p 7 (l none)))
      rw [P.after_one] at eqv
      apply eqv.mp
      by_contra hn'
      exact hne ⟨l none,hn'⟩
    rw [nonalgebraic_dependent_step (PhaseFrac n) v ha hc hj h6
      (show (P.suffix 4).u 2 (l none) ≠ 0 from fun he' => hl (by rw [he',map_zero])) he] at hz
    exact ((algebraic_contact (PhaseFrac n) (hw.prefix (by decide : 2 ≤ 4))
      ha hc hj h5).2 x).mp hz

end Ivrii.Formal
