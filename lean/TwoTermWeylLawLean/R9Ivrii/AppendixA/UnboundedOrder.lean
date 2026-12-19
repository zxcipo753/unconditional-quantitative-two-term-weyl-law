module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.LiftContact

/-! # No common smooth bound produces an exactly closed hyperreal orbit -/
@[expose] public section
noncomputable section
open MvPowerSeries
open scoped ContDiff
namespace Ivrii.AppendixA.Transfer
open Formal
variable {n q : ℕ}

theorem frequent_color {α : Type} [Finite α] (c : ℕ → α) :
    ∃ a, ∀ k, ∃ j ≥ k, c j = a := by
  classical
  let _ := Fintype.ofFinite α
  by_contra! hn
  choose m hm using hn
  let j := Finset.univ.sup m
  exact hm (c j) j (Finset.le_sup (f := m) (Finset.mem_univ _)) rfl

theorem cycle_of_arbitrary_jets (h : ∀ k, ∃ P : Formal.Path n, Valid q P ∧
    JetCloses P q k ∧ ∀ i < q, 0 < constantCoeff (P.travel i)) :
    FieldCycle ℝ* n q := by
  classical
  choose P hv hj ht using h
  have hfull (k) : ∃ e c, NullArc.Start (P k) e c := by
    obtain ⟨e,c,h1,h2,h3⟩ := (hv k).full
    exact ⟨e,c,h1,h2,h3⟩
  choose e c he using hfull
  obtain ⟨⟨b,a⟩,ha⟩ := frequent_color (fun k => (e k,fun i : Fin q => ((P k).graph i).axes))
  choose j hle hc using ha
  refine up_cycle (fun k => P (j k)) b (fun k => c (j k)) a ?_ ?_
    (fun k => hv (j k)) ?_ (fun k => ht (j k))
  · intro k
    have hb : e (j k) = b := congrArg Prod.fst (hc k)
    rw [← hb]
    exact he _
  · intro k i
    exact congrFun (congrArg Prod.snd (hc k)) i
  · intro k
    exact ⟨fun i => jet_eq_iff.mpr fun r hr => jet_eq_iff.mp ((hj (j k)).1 i) r (hr.trans (hle k)),
      fun i => jet_eq_iff.mpr fun r hr => jet_eq_iff.mp ((hj (j k)).2 i) r (hr.trans (hle k))⟩

theorem cycle_of_unbounded_order (hq : 0 < q)
    (hu : ¬ ∃ k, 0 < k ∧ Bounds (n+1) q k ∞) : FieldCycle ℝ* n q := by
  apply cycle_of_arbitrary_jets
  intro k
  have hb : ¬ Bounds (n+1) q (k+1) ∞ := fun h => hu ⟨k+1,Nat.succ_pos _,h⟩
  unfold Bounds at hb
  push Not at hb
  obtain ⟨Ω,h,z,hz,he⟩ := hb
  apply bounded_return_cycle h hq hz
  rintro ⟨i,hi,hd⟩
  exact he i (by omega) hd

end Ivrii.AppendixA.Transfer
