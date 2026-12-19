module
public import TwoTermWeylLawLean.R9Ivrii.GenericEmbedding
public import TwoTermWeylLawLean.R9Ivrii.SeriesSwitch
public import Mathlib.RingTheory.Localization.Module

/-! ## Lifting independence from the coefficient field

In a relation over the smaller series field, comparing successive
coefficients eliminates all terms, starting at degree zero. -/

public section
noncomputable section
open PowerSeries Set
namespace Ivrii.Formal.Transport

variable {I L K M : Type} [Field L] [Field K] [Field M]
    {f : L →+* K} {v : I → PowerSeries K}

theorem coeff_first {n : ℕ} {p : PowerSeries L} {q : PowerSeries K}
    (h : ∀ i < n, coeff i p = 0) :
    coeff n (PowerSeries.map f p * q) = f (coeff n p) * constantCoeff q := by
  rw [coeff_mul,Finset.sum_eq_single (n,0)]
  · rw [coeff_map,coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i,j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hn : ¬ (i = n ∧ j = 0) := fun h => hne (Prod.ext h.1 h.2)
    rw [coeff_map,h i (by omega),map_zero,zero_mul]
  · simp

theorem residue_relation (h : LinearIndependent f.fieldRange (constantCoeff ∘ v))
    {s : Finset I} {p : I → PowerSeries L}
    (he : ∑ i ∈ s, PowerSeries.map f (p i) * v i = 0) : ∀ j ∈ s, p j = 0 := by
  have ht (n : ℕ) : ∀ j ∈ s, coeff n (p j) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let a (i : I) : f.fieldRange :=
        ⟨_,RingHom.mem_fieldRange.mpr ⟨coeff n (p i),rfl⟩⟩
      have ha : ∑ i ∈ s, a i • (constantCoeff ∘ v) i = 0 := by
        have h0 := congrArg (coeff n) he
        rw [map_sum,map_zero] at h0
        refine (Finset.sum_congr rfl fun i hi => ?_).trans h0
        exact (coeff_first (fun k hk => ih k hk i hi)).symm
      intro j hj
      have hz : f (coeff n (p j)) = 0 :=
        congrArg Subtype.val (linearIndependent_iff'.mp h s a ha j hj)
      exact f.injective (hz.trans (map_zero _).symm)
  exact fun j hj => PowerSeries.ext fun n => (ht n j hj).trans (map_zero _).symm

theorem series_independent (h : LinearIndependent f.fieldRange (constantCoeff ∘ v))
    (ρ : PowerSeries K →+* M) (hi : Function.Injective ρ) :
    let g := ρ.comp (PowerSeries.map f)
    let _ := g.toAlgebra
    LinearIndependent (PowerSeries L) (ρ ∘ v) := by
  intro g
  let _ := g.toAlgebra
  apply linearIndependent_iff'.mpr
  intro s p hp j hj
  apply residue_relation (p := p) (s := s) h _ j hj
  apply hi
  rw [map_sum,map_zero]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hp
  rw [map_mul]
  rfl

theorem series_transcendence (h : AlgebraicIndependent f.fieldRange (constantCoeff ∘ v))
    (ρ : PowerSeries K →+* M) (hi : Function.Injective ρ) :
    ∃ H : Subfield M, (∀ p : PowerSeries L, ρ (PowerSeries.map f p) ∈ H) ∧
      AlgebraicIndependent H (ρ ∘ v) := by
  let g := ρ.comp (PowerSeries.map f)
  have hg : Function.Injective g := hi.comp (PowerSeries.map_injective f f.injective)
  let F := FractionRing (PowerSeries L)
  let u : F →+* M := IsFractionRing.lift hg
  have hu : ∀ p, u (algebraMap (PowerSeries L) F p) = g p :=
    IsFractionRing.lift_algebraMap hg
  let _ : Algebra (PowerSeries L) M := g.toAlgebra
  let _ : Algebra F M := u.toAlgebra
  let _ : IsScalarTower (PowerSeries L) F M := IsScalarTower.of_algebraMap_eq
    (fun p => (hu p).symm)
  refine ⟨u.fieldRange,fun p => RingHom.mem_fieldRange.mpr ⟨_,hu p⟩,?_⟩
  apply independent_fieldRange (K := F)
  rw [monomial_independence,← LinearIndependent.iff_fractionRing (PowerSeries L) F]
  let w (d : I →₀ ℕ) := d.prod fun i k => v i ^ k
  have hh : LinearIndependent f.fieldRange (constantCoeff ∘ w) := by
    simpa only [Function.comp_def,w,Finsupp.prod,map_prod,map_pow] using
      (monomial_independence _ _).mp h
  simpa only [Function.comp_def,w,Finsupp.prod,map_prod,map_pow] using
    series_independent hh ρ hi

end Ivrii.Formal.Transport
