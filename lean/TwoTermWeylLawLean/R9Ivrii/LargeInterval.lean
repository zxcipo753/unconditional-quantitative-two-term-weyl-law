module
public import TwoTermWeylLawLean.R9Ivrii.ResidualLayer
public import TwoTermWeylLawLean.R9Ivrii.SplitIntervals

/-! # Two-sided induction on mixed intervals with repeated high degrees -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {m : ℕ → ℕ}


def LargeContacts (P : Path n) (q : ℕ) (m : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ i < q, ContactSize P i (m i) ∧ (m i = 0 ∨ d ≤ m i)

variable {k : ℕ}

theorem LargeContacts.ends (hd : LargeContacts P (q+1) m (k+q)) (hk : 6 ≤ k)
    (hv : Valid (q+1) P) (hs : Start P e b) (ht : Start (P.suffix 1) a c) :
    ResidualLayer (marked P b q) (marked P b (q+1)) (m q) k ∧
    ResidualLayer (marked (P.suffix 1) c q) (marked P b (q+1)) (m 0) k := by
  induction q generalizing P m e b a c k with
  | zero =>
    have he := hd 0 (by omega)
    refine ⟨ResidualLayer.base (hv.first_layer hs he.1) he.2,ResidualLayer.base ?_ he.2⟩
    have hr : Start (P.back 1) a c := ⟨ht.first,ht.chart,ht.jac⟩
    unfold marked
    rw [pathField_reverse_C n hv hs.first hs.chart ht.first ht.chart,path_zero]
    have hh := hv.back.first_layer hr (show ContactSize (P.back 1) 0 (m 0) from
      he.1)
    unfold marked at hh
    rw [path_zero] at hh
    exact hh
  | succ q ih =>
    have hv' := hv.suffix (by omega : 1+(q+1) ≤ q+2)
    obtain ⟨f,d,hf,hl,hj⟩ := hv'.full_at 1 (by omega)
    have hu : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hl,hj⟩
    have hp := hv.prefix (by omega : q+1 ≤ q+2)
    have hl : LargeContacts P (q+1) m (k+1+q) := by
      rw [show k+1+q = k+(q+1) by omega]
      exact fun i hi => hd i (by omega)
    have hr : LargeContacts (P.suffix 1) (q+1) (fun i => m (1+i)) (k+1+q) := by
      rw [show k+1+q = k+(q+1) by omega]
      exact fun i hi => hd (1+i) (by omega)
    have left := (ih hl (by omega) hp hs ht).2
    have right := (ih hr (by omega) hv' ht hu).1
    rw [Nat.add_comm 1 q] at right
    have he : marked P b (q+2) = marked P b (q+1) ⊔ marked (P.suffix 1) c (q+1) := by
      unfold marked
      rw [pathField_split_C n hv (by omega : 1 ≤ q+2) hs.first hs.chart ht.first ht.chart,
        pathField_split_C n hp (by omega : 1 ≤ q+1) hs.first hs.chart ht.first ht.chart,
        Nat.add_sub_cancel,Nat.add_sub_cancel,sup_assoc,
        sup_eq_right.mpr (show (pathField ℂ φ c q (P.suffix 1)).toSubfield ≤
          (pathField ℂ φ c (q+1) (P.suffix 1)).toSubfield from path_mono _ _ _ (Nat.le_succ _))]
    constructor
    · rcases (hd (q+1) (by omega)).1 with ⟨hz,hg⟩|⟨hm,_⟩
      · rw [hz]
        exact .inl ⟨rfl,(hv.free_layer hs hg).resolve_right (by rintro ⟨hh,_⟩; omega) |>.2⟩
      rw [he,sup_comm]
      exact right.extend left hk (by omega)
    · rcases (hd 0 (by omega)).1 with ⟨hz,hg⟩|⟨hm,_⟩
      · rw [hz]
        exact .inl ⟨rfl,(hv.left_free_layer hs ht hg).resolve_right (by rintro ⟨hh,_⟩; omega) |>.2⟩
      rw [he]
      exact left.extend right hk (by omega)

theorem LargeContacts.stable (hd : LargeContacts P q m (q+5)) (hv : Valid q P)
    (hs : Start P e b) : StableSquares (marked P b 0) (marked P b q) := by
  induction q with
  | zero => exact .refl _
  | succ q ih =>
    obtain ⟨a,c,ha,hc,hj⟩ := hv.full_at 1 (by omega)
    have ht : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
    have hp : LargeContacts P q m (q+5) := by
      intro i hi
      obtain ⟨h1,h2⟩ := hd i (by omega)
      exact ⟨h1,by omega⟩
    apply (ih hp (hv.prefix (Nat.le_succ _))).trans
    rw [show q+1+5 = 6+q by omega] at hd
    rcases (hd.ends le_rfl hv hs ht).1 with ⟨_,hr⟩|he|⟨_,_,_,hm,_,s⟩
    · exact .regular hr
    · rw [he]; exact .refl _
    · exact .sheet s (by omega)

end Ivrii.Formal
