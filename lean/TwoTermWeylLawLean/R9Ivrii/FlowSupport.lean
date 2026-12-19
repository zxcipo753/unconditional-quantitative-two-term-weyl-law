module
public import TwoTermWeylLawLean.R9Ivrii.ResidueIndependent

/-! ## The two graph expansions retain coefficients from the graph field -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.Transport

variable {K L M I : Type} [Field K] [CharZero K] [Field L] [Field M]

theorem flow_support (f : L →+* K) (A : Derivation ℤ L L) (n : ℕ) (x : L) :
    coeff n (flow f A x) ∈ f.fieldRange := by
  induction n generalizing x with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,flow_initial]
    exact RingHom.mem_fieldRange.mpr ⟨_,rfl⟩
  | succ n ih =>
    have h := congrArg (coeff n) (flow_vertical f A x)
    rw [coeff_derivative] at h
    have hz : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [(eq_div_iff hz).mpr h]
    exact f.fieldRange.div_mem (ih _) (f.fieldRange.add_mem (RingHom.mem_fieldRange.mpr ⟨n,map_natCast f n⟩)
      f.fieldRange.one_mem)

omit [CharZero K] in
theorem from_series {f : L →+* K} (p : PowerSeries K) (h : ∀ n, coeff n p ∈ f.fieldRange) :
    ∃ q : PowerSeries L, PowerSeries.map f q = p := by
  choose a ha using fun n => RingHom.mem_fieldRange.mp (h n)
  refine ⟨mk a,PowerSeries.ext fun n => ?_⟩
  rw [coeff_map,coeff_mk,ha]

theorem independent_over_flows (f : L →+* K) (A : Derivation ℤ L L)
    {v : I → PowerSeries K} (hv : AlgebraicIndependent f.fieldRange (constantCoeff ∘ v))
    (ρ : PowerSeries K →+* M) (hi : Function.Injective ρ) :
    ∃ H : Subfield M, (∀ x : L, ρ (flow f A x) ∈ H) ∧
      (∀ x : L, ρ (rev (flow f A x)) ∈ H) ∧ AlgebraicIndependent H (ρ ∘ v) := by
  obtain ⟨H,hm,hh⟩ := series_transcendence hv ρ hi
  refine ⟨H,fun x => ?_,fun x => ?_,hh⟩
  · obtain ⟨p,hp⟩ := from_series (f := f) (flow f A x) (fun n => flow_support f A n x)
    rw [← hp]
    exact hm p
  · have he (n) : coeff n (rev (flow f A x)) ∈ f.fieldRange := by
      rw [rev,coeff_rescale]
      exact f.fieldRange.mul_mem (f.fieldRange.pow_mem
        (f.fieldRange.neg_mem f.fieldRange.one_mem) _) (flow_support _ _ _ _)
    obtain ⟨p,hp⟩ := from_series _ he
    rw [← hp]
    exact hm p

end Ivrii.Formal.Transport
