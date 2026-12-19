module
public import TwoTermWeylLawLean.R9Ivrii.ExtendCut
public import TwoTermWeylLawLean.R9Ivrii.CutSeed

/-! ## Compatible finite branches on any consecutive admissible segment -/

public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n q r : ℕ} {P : Path n} {e a : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]
    {K T : Type} [Field K] [Field T] [Algebra ℝ K] [IsAlgClosed K]
    [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T]

local notation "ι" => algebraMap (R n) L

theorem Start.walk (h0 : Start P e c) (hn : 1 ≤ n) (h : Valid q P) (hr : r ≤ q)
    (hc : ∀ i, r ≤ i → i < q → Admissible L c P i (a none))
    {f : cut L c P r →+* T} (hf : OverReals K f) {x : L} (hx : Unoriented f x)
    (ha : RayImage K f a (ι ∘ P.p r) (ι ∘ P.u r)) :
    ∃ g : cut L c P q →+* T, OverReals K g ∧ Unoriented g x ∧
      RayImage K g a (ι ∘ P.p q) (ι ∘ P.u q) := by
  induction q,hr using Nat.le_induction with
  | base => exact ⟨f,hf,hx,ha⟩
  | succ q hq ih =>
    obtain ⟨g,hg,hx',ha'⟩ := ih (h.prefix (Nat.le_succ q)) (fun i h1 h2 => hc i h1 (by omega))
    obtain ⟨l,hl,ha''⟩ := extend_cut hn h h0 (hc q hq (Nat.lt_succ_self q)) hg ha'
    exact ⟨l,hg.extend hl,hx'.extend hl,ha''⟩

theorem Start.exclude (h0 : Start P e c) (hn : 1 ≤ n) (h : Valid q P)
    (hc : ∀ i < q, Admissible L c P i (e none)) :
    scale ι (P.u 0) e ∉ cut L c P q := by
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨B,hB,hr,_,_,a,b,hg⟩ := exists_center hn
  let S := FractionRing (PowerSeries B)
  obtain ⟨f,hf,hx,ha⟩ := h0.seed (L := L) (T := S) (h.unit 0 (Nat.zero_le _)) hg r
  obtain ⟨_,_,hx',_⟩ := h0.walk hn h (Nat.zero_le _) (fun i _ hi => hc i hi) hf hx ha
  exact hx'.exclude

end Ivrii.Formal.NullArc
