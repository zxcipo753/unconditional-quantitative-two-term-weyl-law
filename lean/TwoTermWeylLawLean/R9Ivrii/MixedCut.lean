module
public import TwoTermWeylLawLean.R9Ivrii.FreeAdvance
public import TwoTermWeylLawLean.R9Ivrii.FirstFreeMark

/-! ## Induction with interspersed free and admissible algebraic contacts -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n q r : ℕ} {P : Path n} {e a : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] [Algebra ℝ L] [Algebra (R n) L] {x : L}

local notation "ι" => algebraMap (R n) L

def Passable (L : Type) [Field L] [Algebra ℝ L] [Algebra (R n) L]
    (c : Vars n → R n) (P : Path n) (q : ℕ) (k : Axis n) : Prop :=
  FreeCut L c P q ∨ Admissible L c P q k

variable [CharZero L] [IsFractionRing (R n) L] [IsScalarTower ℝ (R n) L]

theorem AtCut.step (H : AtCut c P q a x) (hn : 1 ≤ n) (h : Valid (q+1) P)
    (h0 : Start P e c) (hc : Passable L c P q (a none)) : AtCut c P (q+1) a x := by
  rcases hc with hfree|hfinite
  · exact H.free_step hn h h0 hfree
  obtain ⟨K,T,hK,hT,hr,hal,hS,hT',f,hf,hx,ha⟩ := H
  obtain ⟨g,hg,ha'⟩ := extend_cut hn h h0 hfinite hf ha
  exact ⟨K,T,hK,hT,hr,hal,hS,hT',g,hf.extend hg,hx.extend hg,ha'⟩

theorem AtCut.walk (H : AtCut c P r a x) (hn : 1 ≤ n) (h : Valid q P) (h0 : Start P e c)
    (hr : r ≤ q) (hc : ∀ i, r ≤ i → i < q → Passable L c P i (a none)) :
    AtCut c P q a x := by
  induction q,hr using Nat.le_induction with
  | base => exact H
  | succ q hq ih =>
    have ha := ih (h.prefix (Nat.le_succ q)) (fun i h1 h2 => hc i h1 (by omega))
    exact ha.step hn h h0 (hc _ hq (Nat.lt_succ_self q))

omit [CharZero L] in
theorem Start.initial (h0 : Start P e c) (hn : 1 ≤ n) (h : Valid q P) :
    AtCut c P 0 e (scale ι (P.u 0) e) := by
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨K,hK,hr,_,hA,_,_,hg⟩ := exists_center hn
  let T := FractionRing (PowerSeries K)
  obtain ⟨f,hf,hx,ha⟩ := h0.seed (L := L) (T := T) (h.unit 0 (Nat.zero_le _)) hg r
  exact ⟨K,T,hK,inferInstance,hr,hA,inferInstance,inferInstance,f,hf,hx,ha⟩

theorem Start.mixed_exclude (h0 : Start P e c) (hn : 1 ≤ n) (h : Valid q P)
    (hc : ∀ i < q, Passable L c P i (e none)) :
    scale ι (P.u 0) e ∉ cut L c P q :=
  ((h0.initial hn h).walk hn h h0 (Nat.zero_le _) (fun i _ hi => hc i hi)).exclude

theorem Start.first_free (h0 : Start P e c) (h : Valid (q+1) P)
    (hp : ∀ i < q, ¬ AlgebraicIndependent ℝ (P.p (i+1)))
    (ht : AlgebraicIndependent ℝ (P.p (q+1))) : FreeCut L c P q := by
  obtain ⟨a,_,ha,_,_⟩ := h.full_at q (Nat.le_succ _)
  have hk : P.u q (a none) ≠ 0 := fun he => ha (by rw [he,map_zero])
  exact ⟨_,first_free_height L h h0.first h0.chart h0.jac hp ht hk⟩

end Ivrii.Formal.NullArc
