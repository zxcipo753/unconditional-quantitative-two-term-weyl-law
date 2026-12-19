module
public import TwoTermWeylLawLean.R9Ivrii.ThreeNonplanar

/-! # A shortest direction-recovering interval has obstructions at both ends -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q r : ℕ} {P Q : Path n} {g : Motion n}

inductive IntervalOf (P : Path n) (q : ℕ) : Path n → ℕ → Prop where
  | whole : IntervalOf P q P q
  | shorten {Q : Path n} {r k : ℕ} : IntervalOf P q Q r → k ≤ r → IntervalOf P q Q k
  | reverse {Q : Path n} {r : ℕ} : IntervalOf P q Q r → IntervalOf P q (Q.back r) r

theorem IntervalOf.properties (h : IntervalOf P q Q r) (hv : Valid q P)
    (hp : ∀ i < q, ¬ IsHyperplaneStep P i) :
    r ≤ q ∧ Valid r Q ∧ ∀ i < r, ¬ IsHyperplaneStep Q i := by
  induction h with
  | whole => exact ⟨le_rfl,hv,hp⟩
  | shorten _ hl ih => exact ⟨hl.trans ih.1,ih.2.1.prefix hl,
      fun i hi => ih.2.2 i (hi.trans_le hl)⟩
  | @reverse A s _ ih =>
    refine ⟨ih.1,ih.2.1.back,?_⟩
    intro i hi he
    unfold IsHyperplaneStep at he
    rw [A.back_contact hi] at he
    exact ih.2.2 (s-(i+1)) (by omega) he

local notation "ι" => algebraMap (R n) (PhaseFrac n)
def Recovers (P : Path n) (q : ℕ) : Prop :=
  ∃ e b, Start P e b ∧ scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P q

def EndFork (P : Path n) (r : ℕ) : Prop :=
  ∃ e b, Start P e b ∧ RecoveryAt P b r

def TwoSidedRecovery (P : Path n) (q : ℕ) : Prop :=
  ∃ (Q : Path n) (r : ℕ), 3 ≤ r ∧ r < q ∧ IntervalOf P q Q (r+1) ∧
    EndFork Q r ∧ EndFork (Q.back (r+1)) r

theorem shortest_interval (hn : 1 ≤ n) (hv : Valid q P) (hq : 3 ≤ q)
    (hp : ∀ i < q, ¬ IsHyperplaneStep P i) (hr : Recovers P q) :
    TwoSidedRecovery P q := by
  classical
  let bad (s : ℕ) := 3 ≤ s ∧ ∃ Q, IntervalOf P q Q s ∧ Recovers Q s
  have hex : ∃ s, bad s := ⟨q,hq,P,.whole,hr⟩
  obtain ⟨r,hmin⟩ : ∃ r, Nat.find hex = r+1 := by
    have h3 : 3 ≤ Nat.find hex := (Nat.find_spec hex).1
    exact ⟨Nat.find hex - 1,by omega⟩
  have hbad := Nat.find_spec hex
  rw [hmin] at hbad
  obtain ⟨h3,Q,hI,e,b,hs,hx⟩ := hbad
  obtain ⟨hle,hv',_⟩ := hI.properties hv hp
  have end_test (A : Path n) (hA : IntervalOf P q A (r+1)) (hr' : Recovers A (r+1)) :
      3 ≤ r ∧ EndFork A r := by
    obtain ⟨a,c,ha,hy⟩ := hr'
    obtain ⟨_,hvA,hpA⟩ := hA.properties hv hp
    obtain ⟨i,hi,hi',_⟩ := recovery_after_three hn hvA ha h3 (hpA _ (by omega)) hy
    have ht : 3 ≤ r := by omega
    refine ⟨ht,a,c,ha,?_⟩
    obtain ⟨j,hj,hjr,hj',hlo,hz⟩ := first_recovery hn hvA ha (by omega) hy
    have hlow := Nat.find_min' hex (show bad (j+1) from
      ⟨by omega,A,hA.shorten hjr,a,c,ha,hz⟩)
    have heq : j = r := by omega
    subst j
    exact recovery_at hvA ha hj' hlo hy
  obtain ⟨h4,hleft⟩ := end_test Q hI ⟨e,b,hs,hx⟩
  obtain ⟨a,c,ha,hc,hj⟩ := hv'.full_at (r+1) le_rfl
  have hb : Start (Q.back (r+1)) a c := ⟨ha,hc,hj⟩
  have hx' := (reversed_field (PhaseFrac n) hv' hs.first hs.chart ha hc).2.mp hx
  exact ⟨Q,r,h4,hle,hI,hleft,(end_test _ hI.reverse ⟨a,c,hb,hx'⟩).2⟩

theorem RemainingPath.two_sided (h : RemainingPath q P g) (hn : 1 ≤ n)
    (hne : action (q+1) P g ≠ 0) : TwoSidedRecovery P q := by
  obtain ⟨e,b,he,hb,hj⟩ := h.valid.full
  have hs : Start P e b := ⟨he,hb,hj⟩
  exact shortest_interval hn (h.valid.prefix (Nat.le_succ _)) h.length
    (fun i hi => h.nonlinear i (by omega))
    ⟨e,b,hs,orientation_at_cut (PhaseFrac n) hn h.valid h.closes hne hs⟩

end Ivrii.Formal
