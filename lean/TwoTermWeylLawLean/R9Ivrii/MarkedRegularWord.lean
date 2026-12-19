module
public import TwoTermWeylLawLean.R9Ivrii.RegularWordModel

/-! # Realizing nonalgebraic words in the complex phase field -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc

namespace RegularWord

variable {M : Type} [Field M] [CharZero M] {K E H : Subfield M}

def RegularOver (K H : Subfield M) : Prop :=
  K ≤ H ∧ ∀ x ∈ H, IsAlgebraic K x → x ∈ K

omit [CharZero M] in
theorem RegularOver.free (h : RegularOver K H) : FreeOver K H K := by
  refine ⟨h.1, le_rfl, h.2, ?_⟩
  let _ : Algebra (↥K) M := RingHom.toAlgebra K.subtype
  have he : subfieldToIF (le_refl K) = ⊥ := by
    rw [eq_bot_iff]
    exact fun x hx => IntermediateField.mem_bot.mpr ⟨⟨x,hx⟩,rfl⟩
  change (subfieldToIF h.1).LinearDisjoint (subfieldToIF (le_refl K))
  rw [he]
  exact IntermediateField.LinearDisjoint.bot_right _

def letter : Letter Unit := ⟨(),1⟩

/-- A block regular over both boundary lines can be treated as a single
letter even when intermediate marks are redundant. -/
def block (hl : RegularOver K H) (hr : RegularOver E H) : Chain M [letter] where
  fld i j := if i = j then (if i = 0 then K else E) else H
  glue i j k hi hij hjk hk := by
    change k ≤ (1 : ℤ) at hk
    have hc : i = 0 ∧ j = 0 ∧ k = 0 ∨ i = 0 ∧ j = 0 ∧ k = 1 ∨
        i = 0 ∧ j = 1 ∧ k = 1 ∨ i = 1 ∧ j = 1 ∧ k = 1 := by omega
    rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [sup_eq_right.mpr hl.1,sup_eq_left.mpr hr.1]
  left i k hi hik hk := by
    change k ≤ (1 : ℤ) at hk
    obtain rfl : i = 0 := by omega
    obtain rfl : k = 1 := by omega
    exact hr.free
  right i k hi hik hk := by
    change k ≤ (1 : ℤ) at hk
    obtain rfl : i = 0 := by omega
    obtain rfl : k = 1 := by omega
    exact hl.free

variable {n q : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem regular_path (h : Valid q P) (hs : Start P e c)
    (ha : ∀ i < q, (P.graph i).nonalgebraic) :
    RegularOver (lineField ℂ φ c).toSubfield (pathField ℂ φ c q P).toSubfield := by
  refine ⟨line_le_path,?_⟩
  induction q with
  | zero => rw [path_zero]; exact fun _ hx _ => hx
  | succ q ih =>
    intro x hx halg
    apply ih (h.prefix (Nat.le_succ q)) (fun i hi => ha i (by omega)) x _ halg
    exact nonalg_step_closed_C n h hs.first hs.chart hs.jac
      ((h.nonalgebraic_at (Nat.lt_succ_self q)).mp (ha _ (Nat.lt_succ_self q)))
      x hx (algebraic_mono (show (lineField ℂ φ c).toSubfield ≤
        (pathField ℂ φ c q P).toSubfield from line_le_path) halg)

theorem modeled (h : Valid q P) (hs : Start P e c)
    (ha : ∀ i < q, (P.graph i).nonalgebraic) : ModeledPrefix P q c := by
  obtain ⟨a,b,hb,hl,hj⟩ := h.full_at q le_rfl
  have ht : Start (P.back q) a b := ⟨hb,hl,hj⟩
  have hr := regular_path h.back ht (fun i hi => ha (q-(i+1)) (by omega))
  rw [← pathField_reverse_C n h hs.first hs.chart hb hl] at hr
  let p := block (regular_path h hs ha) hr
  refine ⟨Unit, system, model (PhaseAlg n), [letter], p, freeEnds, rfl, le_rfl,?_⟩
  intro _ he
  cases he

theorem zero_action {g : Motion n} (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (ha : ∀ i < q, (P.graph i).nonalgebraic) :
    action (q+1) P g = 0 := by
  obtain ⟨e,c,he,hl,hj⟩ := h.full
  exact formal_of_modeled_prefix hn h hi he hl (independent_of_jacobian hj)
    (modeled (h.prefix (Nat.le_succ _)) (show Start P e c from ⟨he,hl,hj⟩) ha)

end RegularWord
end Ivrii.Formal
