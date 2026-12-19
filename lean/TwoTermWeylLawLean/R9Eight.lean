module
public import TwoTermWeylLawLean.R9Obstruction
public import TwoTermWeylLawLean.R9Ivrii.PeriodEightWord
public import TwoTermWeylLawLean.R9Ivrii.NonCircularWord

/-! Short signed words and the minimal residual obstruction for Weyl jets. -/
@[expose] public section
noncomputable section
open MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
namespace Weyl.Jet.Bridge
variable {n q : ℕ}

theorem through_eight {d : ℕ} (hd : 2 ≤ d) (hq : 0 < q) (hl : q ≤ 8) :
    (failures d q).Nonempty := by
  cases d with
  | zero => omega
  | succ n => exact failure_of_signed hq fun _ hv hi => formal_upto_eight (by omega) hl hv hi

def signed (n q : ℕ) (a : Ivrii.Formal.R n) : Prop :=
  ∃ (P : Ivrii.Formal.Path n) (g : Motion n), Ivrii.Formal.Valid q P ∧
    IdentityOnLines q P g ∧ action q P g = a

/-- Minimal length is taken among signed words with exactly the original series action.
No positivity of the individual lengths in the shorter word is asserted. -/
structure Core (n q : ℕ) (P : Ivrii.Formal.Path n) (g : Motion n) : Prop where
  length : 9 ≤ q
  valid : Ivrii.Formal.Valid q P
  identity : IdentityOnLines q P g
  positive : 0 < constantCoeff (action q P g)
  minimal : ∀ j < q, ¬ signed n j (action q P g)
  curved : ∀ i < q, ¬ IsHyperplaneStep P i
  reduced : ∀ i, i+1 < q → P.p (i+2) = P.p (i+1) → P.u (i+2) ≠ P.u i
  exceptional : ∃ i, i+1 < q ∧ ¬ RegularMark (P.p (i+1))

theorem minimal_word (hn : 1 ≤ n) {a : Ivrii.Formal.R n} (ha : 0 < constantCoeff a)
    (h : signed n q a) : ∃ j ≤ q, ∃ P g, Core n j P g ∧ action j P g = a := by
  classical
  have hh : ∃ j, signed n j a := ⟨q,h⟩
  generalize hj : Nat.find hh = j
  have hjq : j ≤ q := hj ▸ Nat.find_min' hh h
  have hm : ∀ i < j, ¬ signed n i a := by rw [← hj]; exact fun _ => Nat.find_min hh
  have he : signed n j a := hj ▸ Nat.find_spec hh
  obtain ⟨P,g,hv,hi,rfl⟩ := he
  have hz : action j P g ≠ 0 := by intro he; rw [he,map_zero] at ha; exact lt_irrefl _ ha
  have hl : 9 ≤ j := by
    by_contra! hlt
    exact hz (formal_upto_eight hn (by omega) hv hi)
  refine ⟨j,hjq,P,g,⟨hl,hv,hi,ha,hm,?_,?_,?_⟩,rfl⟩
  · intro i hi' hp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨Q,f,hQ,hf,he⟩ := push_hyperplane hv hi hi' hp
    exact hm k (by omega) ⟨Q,f,hQ,hf,he⟩
  · intro i hi' hp hu
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    obtain ⟨Q,hQ,hf,he⟩ := cancel_identical hv hi hi' hp hu
    exact hm k (by omega) ⟨Q,g,hQ,hf,he⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    by_contra! he
    exact hz (formal_noncircular_prefix hn hv hi fun i hi' => he i (by omega))

theorem core_of_unbounded (hn : 1 ≤ n) (hq : 0 < q)
    (h : ¬ (failures (n+1) q).Nonempty) : ∃ j ≤ q, ∃ P g, Core n j P g := by
  obtain ⟨P,hv,hi,ha,_⟩ := closed_action hq h
  obtain ⟨j,hj,Q,g,hh,_⟩ := minimal_word (q:=q) hn ha ⟨P,identityMotion n,hv,hi,rfl⟩
  exact ⟨j,hj,Q,g,hh⟩

end Weyl.Jet.Bridge
