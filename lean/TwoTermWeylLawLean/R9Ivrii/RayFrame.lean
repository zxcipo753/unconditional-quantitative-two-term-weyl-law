module
public import TwoTermWeylLawLean.R9Ivrii.FrameTransport
import Mathlib.Tactic.Ring

/-! ## The prefix field is stable also in the incoming ray coordinates -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {p u : V n} {e a : Axes n}
    {c b : Vars n → R n} {L : Type} [Field L] {F : Subfield L}

theorem ray_coordinates_mem {ι : R n →+* L} {x : L}
    (inj : Function.Injective ι) (hp : Anchored ι F p u) (hu : Scaled ι F x u)
    (hx : x ≠ 0) (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none)) :
    ∀ j, ι (c j) ∈ F := by
  have hd : x * ι (u (e none)) ≠ 0 := mul_ne_zero hx fun he =>
    hb (by rw [inj (he.trans (map_zero ι).symm),map_zero])
  have hs (i) : ι (c (.inl i)) ∈ F := by
    have h := F.div_mem (hu (e (some i))) (hu (e none))
    rwa [(ha i).1,map_mul,mul_left_comm,mul_div_cancel_right₀ _ hd] at h
  obtain ⟨t,ht⟩ := hp
  rintro (i|i)
  · exact hs _
  have he : c (.inr i) = (p + t • u) (e (some i)) - c (.inl i) * (p + t • u) (e none) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,(ha i).1,(ha i).2]
    ring
  rw [he,map_sub,map_mul]
  exact F.sub_mem (ht _) (F.mul_mem (hs i) (ht _))

variable (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem incoming_frame (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p (q+1) (a (some i)) = b (.inr i) + b (.inl i) * P.p (q+1) (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    let H := (pathField ℝ ι c q P).toSubfield
    (∀ j, ι (b j) ∈ H) ∧ ∃ W : Vars n → Weights n, ∃ D : Vars n → Derivation ℤ L L,
      TotalFrame W ∧ (∀ i f, D i (ι f) = ι (vary (W i) f)) ∧
      (∀ i j, D i (ι (b j)) = (Pi.single i 1 : Vars n → L) j) ∧ DiffClosed D H := by
  intro ι H
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨hp,hu,hx⟩ := path_incoming h inj (K := ℝ) (fun r => ⟨r,phase_constants n L r⟩) he ha
  have hm := ray_coordinates_mem inj hp hu hx hb hl
  obtain ⟨W,D,hW,hD,_,hs⟩ := stable_prefixes L h he ha hc
  obtain ⟨V,E,hV,hE,hd,_⟩ := line_derivations L hj
  exact ⟨hm,V,E,hV,hE,hd,derivation_base_change (c := ι ∘ b) (hs q (Nat.le_succ q))
    hm hd (fraction_span hW hD hE)⟩

end Ivrii.Formal
