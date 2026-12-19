module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.Consequences

/-! # Computing the least uniform order by unbounded search

A test of each individual smooth bound suffices. Its running time and
the order at which it first succeeds need no computable majorant.
Transferring successful tests to finite regularity is a separate input. -/

public section
open scoped ContDiff
namespace Ivrii.AppendixA

theorem first_success (f : ℕ × ℕ → ℕ → Bool) (hc : Computable₂ f)
    (ht : ∀ p, ∃ k, f p k = true) :
    ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      ∀ d q, IsLeast {k | f (d,q) k = true} (N d q) := by
  let N (p : ℕ × ℕ) := Nat.find (ht p)
  have hm (p : ℕ × ℕ) : N p ∈ Nat.rfind (f p) := by
    refine Nat.mem_rfind.mpr ⟨⟨trivial,Nat.find_spec (ht p)⟩,?_⟩
    intro m hl
    exact ⟨trivial,Bool.eq_false_iff.mpr (Nat.find_min (ht p) hl)⟩
  have hN : Computable N := (Partrec.rfind hc.partrec₂).of_eq_tot hm
  exact ⟨fun d q => N (d,q), hN,fun d q =>
    ⟨Nat.find_spec (ht (d,q)),fun _ hk => Nat.find_min' (ht (d,q)) hk⟩⟩

/-- A bounded-order decision procedure may return either answer outside the
geometric range. On admissible inputs the zero test must fail. -/
theorem uniform_of_test (f : ℕ × ℕ → ℕ → Bool) (hc : Computable₂ f)
    (hs : ∀ d, 2 ≤ d → ∀ q, 0 < q → ∀ k,
      f (d,q) k = true ↔ 0 < k ∧ Bounds d q k ∞)
    (ht : ∀ d, 2 ≤ d → ∀ q, 0 < q → ∃ k, 0 < k ∧ Bounds d q k ∞)
    (hr : ∀ d, 2 ≤ d → ∀ q, 0 < q → ∀ k, 0 < k → Bounds d q k ∞ →
      Bounds d q k (↑(k+1))) : UniformFiniteOrder := by
  let valid := fun p : ℕ × ℕ => decide (2 ≤ p.1 ∧ 0 < p.2)
  have hv : Computable valid :=
    ((Primrec.nat_le.comp (Primrec.const 2) Primrec.fst).and
      (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)).decide.to_comp
  let g := fun p k => cond (valid p) (f p k) true
  have hg : Computable₂ g :=
    Computable.cond (hv.comp Computable.fst) hc (Computable.const true)
  have halt (p : ℕ × ℕ) : ∃ k, g p k = true := by
    by_cases h : 2 ≤ p.1 ∧ 0 < p.2
    · obtain ⟨k,hk⟩ := ht _ h.1 _ h.2
      exact ⟨k,by simpa [g,valid,h] using (hs _ h.1 _ h.2 k).mpr hk⟩
    · exact ⟨0,by simp only [g,valid,decide_eq_false h,Bool.cond_false]⟩
  obtain ⟨N,hN,hmin⟩ := first_success g hg halt
  refine ⟨N,hN,?_⟩
  intro d hd q hq
  have he : {k | g (d,q) k = true} = {k | 0 < k ∧ Bounds d q k ∞} := by
    ext k
    simp [g,valid,hd,hq,hs d hd q hq]
  have ho : Optimal d q (N d q) := by
    have h := hmin d q
    rw [he] at h
    exact h
  have hb := hr d hd q hq _ ho.1.1 ho.1.2
  exact ⟨ho,hb,fun Ω hΩ => sectionMeasure_fixed_eq_zero (hb Ω hΩ)⟩

theorem uniform_iff_decidable_bounds :
    UniformFiniteOrder ↔
    (∃ f : ℕ × ℕ → ℕ → Bool, Computable₂ f ∧
      ∀ d, 2 ≤ d → ∀ q, 0 < q → ∀ k, f (d,q) k = true ↔ 0 < k ∧ Bounds d q k ∞) ∧
    (∀ d, 2 ≤ d → ∀ q, 0 < q → ∃ k, 0 < k ∧ Bounds d q k ∞) ∧
    (∀ d, 2 ≤ d → ∀ q, 0 < q → ∀ k, 0 < k → Bounds d q k ∞ → Bounds d q k (↑(k+1))) := by
  constructor
  · rintro ⟨N,hN,hall⟩
    let f (p : ℕ × ℕ) (k : ℕ) := decide (N p.1 p.2 ≤ k)
    have hc : Computable₂ f :=
      (Primrec.nat_le.decide.to_comp).comp (Computable.comp hN Computable.fst) Computable.snd
    refine ⟨⟨f,hc,?_⟩,fun d hd q hq => ⟨_,(hall d hd q hq).1.1⟩,?_⟩
    · intro d hd q hq k
      have ho := (hall d hd q hq).1
      simp only [f,decide_eq_true_eq]
      refine ⟨fun hk => ⟨ho.1.1.trans_le hk,?_⟩,fun hk => ho.2 hk⟩
      intro Ω hΩ z hz
      obtain ⟨i,hi,he⟩ := ho.1.2 Ω hΩ z hz
      exact ⟨i,hi.trans hk,he⟩
    · intro d hd q hq k hk hb Ω hΩ z hz
      obtain ⟨ho,hb',_⟩ := hall d hd q hq
      have hle : N d q ≤ k := ho.2 ⟨hk,hb⟩
      obtain ⟨i,hi,he⟩ := hb' Ω (domain_mono hΩ (by exact_mod_cast Nat.succ_le_succ hle)) z hz
      exact ⟨i,hi.trans hle,he⟩
  · rintro ⟨⟨f,hc,hs⟩,ht,hr⟩
    exact uniform_of_test f hc hs ht hr

end Ivrii.AppendixA
