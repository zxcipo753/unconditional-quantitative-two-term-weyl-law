module
public import TwoTermWeylLawLean.R9Ivrii.EulerDegree
public import Mathlib.Algebra.Polynomial.Lifts

/-! ## Polynomials over a subfield in a common ambient variable -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L : Type} [Field L] {M H : Subfield L} {p q : L[X]} {y a : L}

def Over (M : Subfield L) (p : L[X]) : Prop := ∀ i, p.coeff i ∈ M

theorem over_iff : Over M p ↔ ∃ s : Polynomial M, s.map (algebraMap M L) = p := by
  change Over M p ↔ p ∈ lifts (algebraMap M L)
  rw [lifts_iff_coeff_lifts]
  exact ⟨fun h i => ⟨⟨_,h i⟩,rfl⟩,fun h i => by obtain ⟨r,hr⟩ := h i; rw [← hr]; exact r.2⟩

theorem Over.const (ha : a ∈ M) : Over M (C a) := by
  intro i
  rw [coeff_C]
  split
  · exact ha
  · exact M.zero_mem

theorem over_X (M : Subfield L) : Over M X :=
  over_iff.mpr ⟨X,map_X _⟩

theorem Over.sub (hp : Over M p) (hq : Over M q) : Over M (p-q) := by
  intro i
  rw [coeff_sub]
  exact M.sub_mem (hp i) (hq i)

theorem Over.add (hp : Over M p) (hq : Over M q) : Over M (p+q) := by
  intro i
  rw [coeff_add]
  exact M.add_mem (hp i) (hq i)

theorem Over.mul (hp : Over M p) (hq : Over M q) : Over M (p*q) := by
  intro i
  rw [coeff_mul]
  exact M.sum_mem fun j _ => M.mul_mem (hp _) (hq _)

theorem Over.divX (hp : Over M p) : Over M p.divX := by
  intro i
  rw [coeff_divX]
  exact hp _

theorem Over.eval_trans (hy : Transcendental M y) (hp : Over M p)
    (he : p.eval y = 0) : p = 0 := by
  obtain ⟨s,rfl⟩ := over_iff.mp hp
  have hs : aeval y s = 0 := by rwa [aeval_def,← eval_map]
  have hz := transcendental_iff_injective.mp hy (hs.trans (map_zero _).symm)
  rw [hz,Polynomial.map_zero]

theorem Over.eval_mem (hp : Over M p) (hle : M ≤ H) (hy : y ∈ H) : p.eval y ∈ H := by
  rw [eval_eq_sum]
  exact H.sum_mem fun i _ => H.mul_mem (hle (hp i)) (H.pow_mem hy _)

theorem rational_pair {z : L} (hz : z ∈ insertRoot M y) :
    ∃ p q : L[X], Over M p ∧ Over M q ∧ q ≠ 0 ∧ z * q.eval y = p.eval y := by
  by_cases h0 : z = 0
  · exact ⟨C 0,C 1,Over.const M.zero_mem,Over.const M.one_mem,by simp,by simp [h0]⟩
  obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff M z).mp hz
  have hq : aeval y q ≠ 0 := fun hh => h0 (by rw [he,hh,div_zero])
  let f := algebraMap M L
  refine ⟨p.map f,q.map f,over_iff.mpr ⟨p,rfl⟩,over_iff.mpr ⟨q,rfl⟩,?_,?_⟩
  · intro hh
    apply hq
    rw [aeval_def,← eval_map,hh,eval_zero]
  · rw [eval_map,eval_map]
    exact (eq_div_iff hq).mp he

end Ivrii.Formal
