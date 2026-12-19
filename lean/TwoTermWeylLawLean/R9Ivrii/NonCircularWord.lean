module
public import TwoTermWeylLawLean.R9Ivrii.InitialArc
public import TwoTermWeylLawLean.R9Ivrii.DoubleFormal

/-! ## Arbitrarily long words of noncircular mirrors and an unrestricted last mirror

Every initial contact may use a different polynomial. There are no degree,
convexity, or separation assumptions and no restriction on the closing
Euclidean motion. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n}

theorem formal_noncircular_prefix (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g)
    (hp : ∀ i < q, RegularMark (P.p (i+1))) : action (q+1) P g = 0 := by
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  obtain ⟨K,M,_,_,_,_,_,_,o,φ,inj,harc,hle,hne⟩ :=
    start_arc hn (h.unit 0 (Nat.zero_le _)) he ha (independent_of_jacobian hc)
  have hs := (path_support hn (h.prefix (Nat.le_succ q)) inj o (in_fractions o) hp harc).2
  have hm := hs.close_chart hn h hi inj he ha hle
  by_contra h0
  apply hne
  exact support_recovery (ι := φ.toRingHom) inj h hm
    (fun j => hle (scale_rational_direction (K := ℝ) inj he (fun i => (ha i).1) j)) hi h0

theorem formal_noncircular (hn : 1 ≤ n) (h : Valid q P)
    (hi : IdentityOnLines q P g)
    (hp : ∀ i < q, RegularMark (P.p (i+1))) : action q P g = 0 := by
  cases q with
  | zero => exact formal_upto_two hn (by decide) h hi
  | succ q => exact formal_noncircular_prefix hn h hi (fun i hq => hp i (by omega))

end Ivrii.Formal
