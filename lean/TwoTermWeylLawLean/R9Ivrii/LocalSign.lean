module
public import TwoTermWeylLawLean.R9Ivrii.OtherSection

/-! # Detecting the sign of a single mirror by specialization -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Polynomial Equiv NullArc

variable {M : Type} [Field M] {n m : ℕ}

theorem SymSplit.sign_root [CharZero M] {K H N : Subfield M} {δ : M}
    (s : SymSplit K H N m δ) :
    ∃ z ∈ N, z^2 = δ ∧ z ∉ K := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let L : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨_,_,ρ,_,d,_,_,hd,he,ha,_⟩ := s.exists_galois
  refine ⟨d,d.2,he,fun h => ?_⟩
  have hm := s.hm
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let τ := ρ.symm (swap a b)
  have hfix : τ d = d := τ.commutes ⟨d,h⟩
  have heq := ha τ
  rw [ρ.apply_symm_apply,Perm.sign_swap (by simp [a,b] : a ≠ b),hfix] at heq
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul] at heq
  have hneg : (d : M) = -(d : M) := congrArg Subtype.val heq
  have h2 : (2 : M) * d = 0 := by linear_combination hneg
  exact hd (Subtype.ext ((mul_eq_zero.mp h2).resolve_left two_ne_zero))

namespace TangentSlice
variable [Algebra ℂ M] {c : Vars n → M} {y : M} {i : Fin n}
    {w : TangentSlice c y i} {j : sectionBase c →ₐ[ℂ] LocalField M}

def LocalSquare (j : sectionBase c →ₐ[ℂ] LocalField M) (a : M) : Prop :=
  ∃ ha : a ∈ sectionBase c, ∃ s, s^2 = j ⟨a,ha⟩

theorem LocalSquare.square {a : M} (ha : a ∈ sectionBase c) : LocalSquare j (a^2) := by
  exact ⟨by rw [sq]; exact (sectionBase c).mul_mem ha ha,j ⟨a,ha⟩,(map_pow j _ _).symm⟩

theorem LocalSquare.one : LocalSquare j 1 :=
  ⟨(sectionBase c).one_mem,1,by change (1 : LocalField M)^2 = j 1; rw [map_one,one_pow]⟩

theorem LocalSquare.mul {a b : M} (ha : LocalSquare j a) (hb : LocalSquare j b) :
    LocalSquare j (a*b) := by
  obtain ⟨ha,s,hs⟩ := ha
  obtain ⟨hb,t,ht⟩ := hb
  refine ⟨(sectionBase c).mul_mem ha hb,s*t,?_⟩
  rw [mul_pow,hs,ht,← map_mul]
  rfl

theorem LocalSquare.div {a b : M} (ha : LocalSquare j a) (hb : LocalSquare j b) :
    LocalSquare j (a/b) := by
  obtain ⟨ha,s,hs⟩ := ha
  obtain ⟨hb,t,ht⟩ := hb
  refine ⟨(sectionBase c).div_mem ha hb,s/t,?_⟩
  rw [div_pow,hs,ht,← map_div₀]
  rfl

theorem LocalSquare.of_sqEq {a b : M} (hb : LocalSquare j b)
    (he : SqEq (sectionBase c).toSubfield a b) : LocalSquare j a := by
  obtain ⟨z,hz,_,rfl⟩ := he
  exact (LocalSquare.square hz).mul hb

theorem LocalSquare.of_splits [IsAlgClosed M] (e : Axes n)
    {F : MvPolynomial (Axis n) ℂ}
    (hs : ((lineSectionPolyC e (sectionCoords c) F).map j.toRingHom).Splits)
    {z : M} (hz : z ∈ (sectionClosure e c F).toSubfield)
    (h2 : z^2 ∈ sectionBase c) : LocalSquare j (z^2) := by
  let K := sectionBase c
  let f := lineSectionPolyC e (sectionCoords c) F
  let N := IntermediateField.adjoin K (f.rootSet M)
  let _ : IsSplittingField K N f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let _ : Algebra K (LocalField M) := j.toRingHom.toAlgebra
  let r := IsSplittingField.lift N f (F := LocalField M) hs
  refine ⟨h2, r ⟨z,hz⟩,?_⟩
  rw [← map_pow]
  exact r.commutes ⟨_,h2⟩

variable [CharZero M] [IsAlgClosed M] [Algebra ℝ M] [IsScalarTower ℝ ℂ M]
    (e : Axes n) (hc : AlgebraicIndependent ℂ c)
    {F : MvPolynomial (Axis n) ℝ} (hf : Irreducible (complexifyPoly (Axis n) F))
    (hd : 2 ≤ F.totalDegree) (hy : (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0)

include hc hf hd hy in
theorem Specializes.sign (h : w.Specializes j) {H : Subfield M} {δ : M}
    (s : SymSplit (sectionBase c).toSubfield H
      (sectionClosure e c (complexifyPoly (Axis n) F)).toSubfield m δ) :
    ¬ LocalSquare j δ := by
  obtain ⟨z,hz,rfl,ho⟩ := s.sign_root
  rintro ⟨h2,t,ht⟩
  exact ho (h.descend e hc hf hd hy hz h2 ht)

include hc hf hd hy in
theorem Specializes.other_sign (h : w.Specializes j) {H : Subfield M} {δ : M}
    {G : MvPolynomial (Axis n) ℝ} (hg : Irreducible (complexifyPoly (Axis n) G))
    (hdg : 2 ≤ G.totalDegree)
    (hne : ¬ complexifyPoly (Axis n) F ∣ complexifyPoly (Axis n) G)
    (s : SymSplit (sectionBase c).toSubfield H
      (sectionClosure e c (complexifyPoly (Axis n) G)).toSubfield m δ) :
    LocalSquare j δ := by
  obtain ⟨z,hz,rfl,_⟩ := s.sign_root
  have hn := different_root e hc hf (by rw [complex_degree]; exact hd) hg
    (by rw [complex_degree]; exact hdg) hne hy
  exact LocalSquare.of_splits e (h.other_splits e hc hg hdg hn) hz s.hΔE

end TangentSlice
end Ivrii.Formal
