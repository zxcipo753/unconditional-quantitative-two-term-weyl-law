module
public import TwoTermWeylLawLean.R9Ivrii.OrbitDegree

/-! # Moving a compatible null arc across a large relative degree -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


variable {M : Type} [Field M] {K H N E T : Subfield M} {m r : ℕ} {δ ε : M}

def DegreeAtLeast (K H : Subfield M) (m : ℕ) := ∃ y ∈ H, m ≤ (minpoly K y).natDegree

theorem SymSplit.across [CharZero M] (s : SymSplit K H N m δ) (t : SymSplit K E T r ε)
    (hm : 3 ≤ m) (hr : 4 ≤ r) (hne : ¬ H ≤ E) :
    DegreeAtLeast E (H ⊔ E) (m-1) := by
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · obtain ⟨y,hy,h⟩ := (s.base_change t.hEH hd).degree_witness
    exact ⟨y,hy,by omega⟩
  have he : r = m := (s.degree_of_le t hm (by omega) hle).resolve_right (by omega)
  subst r
  obtain rfl := s.equal_closure t hle
  obtain ⟨y,hy,h⟩ := s.relative_witness t hne
  exact ⟨y,(le_sup_left : H ≤ H ⊔ E) hy,h⟩

theorem Valid.pass_degree (h : Valid (q+1) P) (hs : Start P e b)
    {j : Axis n} (hj : P.u q j ≠ 0)
    {F : MvPolynomial (Axis n) ℝ} (hz : MvPolynomial.aeval (P.p (q+1)) F = 0)
    (hg : gradient F (P.p (q+1)) ≠ 0)
    (hd : DegreeAtLeast (marked P b q) (marked P b (q+1)) m) (hm : F.totalDegree < 2*m) :
    Passable (PhaseFrac n) b P q j := by
  let E := cut (PhaseFrac n) b P q
  let y := ι (P.p (q+1) j)
  by_cases ha : IsAlgebraic E y
  swap
  · exact .inl ⟨j,ha⟩
  have he : cut (PhaseFrac n) b P (q+1) = insertRoot E y :=
    (algebraic_step (PhaseFrac n) h hs.first hs.chart hs.jac hj ha).1
  obtain ⟨v,hv,hv'⟩ := hd
  unfold marked at hv hv'
  rw [pathField_complex_eq] at hv hv'
  change v ∈ complexifySubfield n (cut (PhaseFrac n) b P (q+1)) at hv
  rw [he,complexify_insertRoot] at hv
  have hle := degree_le_of_map (K := complexifySubfield n E) (fracToAlg n)
    (fun _ hx => imaginaryBase_mem _ _ hx) ha
  have hal : IsAlgebraic (complexifySubfield n E) (fracToAlg n y) := by
    by_contra hne
    let ht := fracToAlg n
    obtain ⟨p,hp,hp'⟩ := ha
    let j' := (ht.comp E.subtype).codRestrict (complexifySubfield n E)
      (fun x => imaginaryBase_mem _ _ x.2)
    apply hne
    refine ⟨p.map j',Polynomial.map_ne_zero hp,?_⟩
    rw [Polynomial.aeval_def,← Polynomial.eval_map,Polynomial.map_map]
    change (p.map (ht.comp (algebraMap E (PhaseFrac n)))).eval (ht y) = 0
    rw [← Polynomial.map_map,Polynomial.eval_map_apply,Polynomial.eval_map,
      ← Polynomial.aeval_def,hp',map_zero]
  have hd' := hv'.trans ((degree_le_of_mem hal hv).trans hle)
  exact .inr ⟨F,hz,hg,.inr (hm.trans_le (Nat.mul_le_mul_left _ hd'))⟩

end Ivrii.Formal
