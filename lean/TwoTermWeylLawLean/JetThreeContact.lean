module

public import TwoTermWeylLawLean.JetThreeCalculus

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Tri

open Variation TrivSqZeroExt

variable {d k : ℕ}

variable {J P : V k → V d} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zero_shift (x : V k) (Y : Z k) :
    delta x (fun _ => (0 : ℝ)) Y = 0 := by
  have hh : der (fun _ : V k => (0 : ℝ)) Y.1 = fun _ => 0 := by ext; simp [der]
  rw [delta,changeD,hh]
  simp [der]
  rfl

theorem normal_span (hp : ContDiff ℝ ∞ P) (hj : ContDiff ℝ ∞ J)
    (hn : ∀ i, same 2 (fun s => ⟪J s,der P (axis i) s⟫) (fun _ => 0)) (y : V k) :
    same 2 (fun s => ⟪J s,der P y s⟫) (fun _ => 0) := by
  have ha (i : Fin k) : Match 2 (fun s => ⟪J s,der P (axis i) s⟫) (fun _ => 0) :=
    ⟨(hj.inner ℝ (smooth_der hp _)).contDiffAt,contDiffAt_const,hn i⟩
  have aux (S : Finset (Fin k)) :
      Match 2 (fun s => ∑ i ∈ S, y i * ⟪J s,der P (axis i) s⟫) (fun _ => 0) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Match.refl contDiffAt_const
    | @insert i S hi ih =>
      have h := ((Match.refl (contDiffAt_const (c := y i))).smul (ha i)).add ih
      simpa only [Finset.sum_insert hi, smul_eq_mul,mul_zero,add_zero] using h
  have he (s : V k) : ⟪J s,der P y s⟫ = ∑ i, y i * ⟪J s,der P (axis i) s⟫ := by
    unfold der
    conv_lhs => rw [← axis_expansion y, map_sum,inner_sum]
    simp only [map_smul,real_inner_smul_right]
  simp_rw [he]
  exact (aux _).eqs

theorem derivative_eq (f : V k → E)
    (x y : V k) : changeD x f (y,0) = val x (der f y) := by
  simp [changeD,val,show der f 0 0 = 0 by simp [der]]

theorem symm_const (hp : ContDiff ℝ ∞ P) (hj : ContDiff ℝ ∞ J)
    (hn : ∀ y, same 2 (fun s => ⟪J s,der P y s⟫) (fun _ => 0)) (x y z : V k) :
    dot (changeD x J (y,0)) (changeD x P (z,0)) =
      dot (changeD x J (z,0)) (changeD x P (y,0)) := by
  have h (a b : V k) :
      dot (val x J) (val x (der (der P b) a)) +
        dot (changeD x J (a,0)) (changeD x P (b,0)) = 0 := by
    rw [derivative_eq P x b,← derivative_eq (der P b) x a,
      ← dot_shift x (a,0) hj (smooth_der hp b),delta]
    rw [change_same (hj.inner ℝ (smooth_der hp b)) contDiff_const (hn b)]
    exact zero_shift _ _
  have h₁ := h y z
  rw [der_symm hp y z] at h₁
  exact add_left_cancel (h₁.trans (h z y).symm)

theorem contact (hp : ContDiff ℝ ∞ P) (hj : ContDiff ℝ ∞ J)
    (hn : ∀ i, same 2 (fun s => ⟪J s,der P (axis i) s⟫) (fun _ => 0))
    (x : V k) (Y Z' : Z k) :
    dot (val x J) (changeD x P Y) = 0 ∧
    dot (changeD x J Y) (changeD x P Z') = dot (changeD x J Z') (changeD x P Y) := by
  have hn' := normal_span hp hj hn
  have hw (y : V k) : ⟪J 0,der P y 0⟫ = 0 := (hn' y).1
  have h0 : dot (val x J) (val x (der P Y.1)) = 0 := by
    rw [← val_dot x hj (smooth_der hp _),scalar,val_same x ((hn' Y.1).lower (by decide))]
    simp [val,der]
    rfl
  have h := symm_const hp hj hn' x
  have he (y z : V k) : ⟪der J y 0,der P z 0⟫ = ⟪der J z 0,der P y 0⟫ :=
    congrArg fst (h y z)
  constructor
  · apply TrivSqZeroExt.ext
    · exact hw _
    · have h' := congrArg snd h0
      simp only [dot,changeD,val,snd_zero,snd_mk,inner_add_right,hw,add_zero] at h' ⊢
      exact h'
  apply TrivSqZeroExt.ext
  · exact he _ _
  · have h' := congrArg snd (h Y.1 Z'.1)
    simp only [dot,changeD,snd_mk,show der P 0 0 = 0 by simp [der],
      show der J 0 0 = 0 by simp [der],add_zero,inner_add_right,inner_add_left] at h' ⊢
    linear_combination h' + he Y.1 Z'.2 + he Y.2 Z'.1

variable {A B : Lines d →L[ℝ] V d} {M N : V d}

theorem onto_pair (h : Joint A B) (hm : M ≠ 0) (hn : N ≠ 0)
    (ha : ∀ t, ⟪M,A t⟫ = 0) (hb : ∀ t, ⟪N,B t⟫ = 0) {a b : V d}
    (ha' : ⟪M,a⟫ = 0) (hb' : ⟪N,b⟫ = 0) : ∃ t, A t = a ∧ B t = b := by
  have hA := h.rank hm hn ha (fun t => (real_inner_comm _ _).trans (hb t))
  have h' : Joint B A := fun t h1 h2 => h t h2 h1
  have hB := h'.rank hn hm hb (fun t => (real_inner_comm _ _).trans (ha t))
  let L := A.toLinearMap.rangeRestrict.prod B.toLinearMap.rangeRestrict
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    exact fun t ht => h t (congrArg (fun p => p.1.val) ht) (congrArg (fun p => p.2.val) ht)
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_prod,hA,hB,finrank_euclideanSpace_fin,two_mul])).mp hi
  obtain ⟨p,hp⟩ := h.onto hm hn ha (fun t => (real_inner_comm _ _).trans (hb t)) a ha'
  obtain ⟨q,hq⟩ := h'.onto hn hm hb (fun t => (real_inner_comm _ _).trans (ha t)) b hb'
  obtain ⟨t,ht⟩ := hs (A.toLinearMap.rangeRestrict p,B.toLinearMap.rangeRestrict q)
  exact ⟨t,(congrArg (fun z => z.1.val) ht).trans hp,(congrArg (fun z => z.2.val) ht).trans hq⟩

end Weyl.Jet.Tri
