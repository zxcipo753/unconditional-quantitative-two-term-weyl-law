module
public import TwoTermWeylLawLean.R9Ivrii.ArbitraryStart
public import TwoTermWeylLawLean.R9Ivrii.ReverseFields

/-! ## A compatible two-sided arc anchored at an arbitrary prescribed contact -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n q r : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    {L : Type} [Field L] [Algebra ℝ L] [Algebra (R n) L] {x : L}
    [CharZero L] [IsFractionRing (R n) L] [IsScalarTower ℝ (R n) L]

local notation "ι" => algebraMap (R n) L

theorem BothEnds.step (H : BothEnds c P q a x) (hn : 1 ≤ n) (h : Valid (q+1) P)
    (h0 : Start P e c) (hc : Passable L c P q (a none)) : BothEnds c P (q+1) a x := by
  obtain ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi,ha⟩ := H
  rcases hc with hfree|hfinite
  · obtain ⟨B,hB,hBR,hBA,j,k,g,hk,hg,ha'⟩ := extend_free_cut hn h h0 hfree hf ha
    exact ⟨B,FractionRing (PowerSeries B),hB,inferInstance,hBR,hBA,inferInstance,inferInstance,
      g,(hk.real hf).extend hg,(hk.unoriented hx).extend hg,(hk.ray hi).extend hg,ha'⟩
  · obtain ⟨g,hg,ha'⟩ := extend_cut hn h h0 hfinite hf ha
    exact ⟨K,T,hK,hT,hR,hA,hS,hF,g,hf.extend hg,hx.extend hg,hi.extend hg,ha'⟩

theorem Start.chain (h0 : Start P e c) (hn : 1 ≤ n) (h : Valid q P) (hq : 1 ≤ q)
    (hc : ∀ i, 1 ≤ i → i < q → Passable L c P i (e none)) :
    BothEnds c P q e (scale ι (P.u 0) e) := by
  induction q,hq using Nat.le_induction with
  | base => exact h0.arbitrary L hn h
  | succ q hq ih =>
    exact (ih (h.prefix (Nat.le_succ q)) (fun i h1 h2 => hc i h1 (by omega))).step hn h h0
      (hc _ hq (Nat.lt_succ_self q))

theorem Start.pivot (h0 : Start P e c) (hn : 1 ≤ n) (h : Valid r P) (hr : 1 ≤ r)
    (hb : Start (P.back r) a b)
    (hc : ∀ i, 1 ≤ i → i < r → Passable L b (P.back r) i (a none)) :
    AtCut c P r a (scale ι (P.u r) a) := by
  have hp : (P.back r).p 0 = P.p r := by simp [Path.back]
  have hu : (P.back r).u 0 = P.u r := by simp [Path.back]
  have he := hb.first
  have hd := hb.chart
  rw [hu] at he
  simp only [hp,hu] at hd
  have ht : cut L c P r = cut L b (P.back r) r :=
    congrArg IntermediateField.toSubfield (reversed_field L h h0.first h0.chart he hd).1
  obtain ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi,_⟩ := hb.chain hn h.back hr hc
  rw [hu] at hx hi
  rw [hp] at hi
  unfold AtCut
  rw [ht]
  exact ⟨K,T,hK,hT,hR,hA,hS,hF,f,hf,hx,hi⟩

end Ivrii.Formal.NullArc
