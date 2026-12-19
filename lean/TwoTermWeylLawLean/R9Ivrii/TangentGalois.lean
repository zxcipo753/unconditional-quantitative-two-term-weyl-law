module
public import TwoTermWeylLawLean.R9Ivrii.TangentLift

/-! # The full symmetric action from the tangent specialization -/

public section
noncomputable section
namespace Ivrii.Formal
open Polynomial Equiv

theorem numbered_factorization {K N : Type} [Field K] [Field N] [Algebra K N]
    {m : ℕ} {f : K[X]} [IsSplittingField K N f] (hf : f.Separable)
    {x : Fin m → N} (hx : Function.Injective x) (hr : ∀ t : N, aeval t f = 0 ↔ t ∈ Set.range x) :
    f.map (algebraMap K N) = C (algebraMap K N f.leadingCoeff) * ∏ j, (X - C (x j)) := by
  classical
  have he : (f.map (algebraMap K N)).roots = (Finset.univ : Finset (Fin m)).val.map x := by
    apply (Multiset.Nodup.ext (nodup_roots hf.map)
      ((Multiset.nodup_map_iff_of_injective hx).mpr Finset.univ.nodup)).mpr
    intro t
    rw [mem_roots (Polynomial.map_ne_zero hf.ne_zero),IsRoot,eval_map,← aeval_def,hr]
    simp [Set.mem_range]
  have h := (IsSplittingField.splits N f).eq_prod_roots
  rw [leadingCoeff_map,he,Multiset.map_map,Finset.prod_map_val] at h
  exact h

namespace TangentSlice
variable {n : ℕ} {L : Type} [Field L] [CharZero L] [Algebra ℂ L] [Algebra ℝ L]
    [IsScalarTower ℝ ℂ L] [IsAlgClosed L] {c : Vars n → L} {i : Fin n} {y : L}
    (w : TangentSlice c y i) (e : Axes n) {F : MvPolynomial (Axis n) ℝ}

include w in
theorem symmetric (hc : AlgebraicIndependent ℂ c)
    (hir : Irreducible (complexifyPoly (Axis n) F)) (hd : 2 ≤ F.totalDegree)
    (hy : (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0)
    (N : IntermediateField (sectionBase c) L)
    [IsSplittingField (sectionBase c) N (lineSectionPolyC e (sectionCoords c)
      (complexifyPoly (Axis n) F))]
    (x : Fin F.totalDegree → N) (hx : Function.Injective x)
    (hr : ∀ t : N, aeval t (lineSectionPolyC e (sectionCoords c) (complexifyPoly (Axis n) F)) = 0 ↔
      t ∈ Set.range x) (hg : Algebra.adjoin (sectionBase c) (Set.range x) = ⊤) :
    ∃ ρ : (N ≃ₐ[sectionBase c] N) ≃* Perm (Fin F.totalDegree), ∀ σ j, σ (x j) = x (ρ σ j) := by
  let G := complexifyPoly (Axis n) F
  let f := lineSectionPolyC e (sectionCoords c) G
  let T := FractionRing (PowerSeries L)
  let j := algebraMap (PowerSeries L) T
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hd' : 2 ≤ G.totalDegree := by rw [complex_degree]; exact hd
  have hf : Irreducible f := (lineSectionPolyC_irreducible e hc hir hd').1
  let _ : Normal (sectionBase c) N := Normal.of_isSplittingField f
  have root (k) : aeval (x k) f = 0 := (hr _).mpr (Set.mem_range_self k)
  apply symmetric_of_root_action hx hg
  · intro σ k
    exact (hr _).mp ((aeval_algHom_apply σ (x k) f).trans ((congrArg σ (root k)).trans (map_zero σ)))
  · intro k l a b hkl hab
    exact section_pair_in_field e hc hir hd' N _ _ _ _ (root k) (root l) (root a) (root b)
      (hx.ne hkl) (hx.ne hab)
  obtain ⟨p,ts,hp,hn,ht,hrd,hord,he⟩ := w.monic_family e hc hir hd hy
  let d := perturb w.params i
  have hi : AlgebraicIndependent ℂ (j ∘ d) :=
    (w.perturb_free hc).map' (f := IsScalarTower.toAlgHom ℂ (PowerSeries L) T) hj
  obtain ⟨emb,hemb⟩ := rational_rename hc hi
  have hsplit := numbered_factorization hf.separable hx hr
  apply galois_has_transposition_of_ordinary_tangent hd hf.ne_zero hx hsplit hg
    emb.toRingHom hp hn ht hrd hord
  let q := lineSectionPolyC e d G
  have hm : f.map emb.toRingHom = q.map j := by
    have hu : emb ∘ sectionCoords c = j ∘ d := funext hemb
    rw [show f = _ from rfl,lineSectionPolyC_map emb,hu]
    exact (lineSectionPolyC_map (IsScalarTower.toAlgHom ℂ (PowerSeries L) T) e d G).symm
  have hl := congrArg Polynomial.leadingCoeff hm
  rw [leadingCoeff_map,leadingCoeff_map_of_injective hj] at hl
  rw [hm,hl,show q = C q.leadingCoeff * p from he,Polynomial.map_mul,map_C]
  rw [leadingCoeff_mul,hp.leadingCoeff,mul_one,leadingCoeff_C]

end TangentSlice
end Ivrii.Formal
