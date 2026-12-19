module
public import TwoTermWeylLawLean.R9Ivrii.DegreeLayer

/-! # Two-sided induction on mixed intervals with separated degrees -/
public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {m : ℕ → ℕ}

theorem Spaced.prefix (hd : Spaced P q m) {r : ℕ} (hr : r ≤ q) : Spaced P r m :=
  ⟨fun i hi => hd.1 i (by omega),
    fun i j hij hj => hd.2 i j hij (by omega)⟩

theorem Spaced.tail (hd : Spaced P (q+1) m) :
    Spaced (P.suffix 1) q (fun i => m (1+i)) :=
  ⟨fun i hi => hd.1 (1+i) (by omega),
    fun i j hij hj => hd.2 (1+i) (1+j) (by omega) (by omega)⟩

theorem Spaced.ends (hd : Spaced P (q+1) m) (hv : Valid (q+1) P)
    (hs : Start P e b) (ht : Start (P.suffix 1) a c) :
    ExactLayer (marked P b q) (marked P b (q+1)) (m q) ∧
    ExactLayer (marked (P.suffix 1) c q) (marked P b (q+1)) (m 0) := by
  induction q generalizing P m e b a c with
  | zero =>
    refine ⟨hv.first_layer hs (hd.1 0 (by decide)),?_⟩
    have hr : Start (P.back 1) a c := ⟨ht.first,ht.chart,ht.jac⟩
    unfold marked
    rw [pathField_reverse_C n hv hs.first hs.chart ht.first ht.chart,path_zero]
    have hh := hv.back.first_layer hr (show ContactSize (P.back 1) 0 (m 0) from
      hd.1 0 (by decide))
    unfold marked at hh
    rw [path_zero] at hh
    exact hh
  | succ q ih =>
    have hv' := hv.suffix (by omega : 1+(q+1) ≤ q+2)
    obtain ⟨f,d,hf,hl,hj⟩ := hv'.full_at 1 (by omega)
    have hu : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hl,hj⟩
    have hp := hv.prefix (by omega : q+1 ≤ q+2)
    have left := (ih (hd.prefix (by omega : q+1 ≤ q+2)) hp hs ht).2
    have right := (ih hd.tail hv' ht hu).1
    rw [Nat.add_comm 1 q] at right
    have he : marked P b (q+2) = marked P b (q+1) ⊔ marked (P.suffix 1) c (q+1) := by
      unfold marked
      rw [pathField_split_C n hv (by omega : 1 ≤ q+2) hs.first hs.chart ht.first ht.chart,
        pathField_split_C n hp (by omega : 1 ≤ q+1) hs.first hs.chart ht.first ht.chart,
        Nat.add_sub_cancel,Nat.add_sub_cancel,sup_assoc,
        sup_eq_right.mpr (show (pathField ℂ φ c q (P.suffix 1)).toSubfield ≤
          (pathField ℂ φ c (q+1) (P.suffix 1)).toSubfield from path_mono _ _ _ (Nat.le_succ _))]
    constructor
    · rcases hd.1 (q+1) (by omega) with ⟨hz,hg⟩|⟨hm,_⟩
      · rw [hz]
        exact hv.free_layer hs hg
      rw [he,sup_comm]
      exact right.extend left hm (fun h0 => (hd.2 0 (q+1) (by omega) (by omega) h0 hm).symm)
    · rcases hd.1 0 (by omega) with ⟨hz,hg⟩|⟨hm,_⟩
      · rw [hz]
        exact hv.left_free_layer hs ht hg
      rw [he]
      exact left.extend right hm (hd.2 0 (q+1) (by omega) (by omega) hm)

theorem Spaced.stable (hd : Spaced P q m) (hv : Valid q P) (hs : Start P e b) :
    StableSquares (marked P b 0) (marked P b q) := by
  induction q with
  | zero => exact .refl _
  | succ q ih =>
    obtain ⟨a,c,ha,hc,hj⟩ := hv.full_at 1 (by omega)
    have ht : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
    apply (ih (hd.prefix (Nat.le_succ _)) (hv.prefix (Nat.le_succ _))).trans
    rcases (hd.ends hv hs ht).1 with ⟨_,hr⟩|⟨hm,_,_,s⟩
    · exact .regular hr
    · exact .sheet s hm

end Ivrii.Formal
