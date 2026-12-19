module
public import TwoTermWeylLawLean.R9Realize

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Ivrii.AppendixA.Diff Set
namespace Descent
variable {T : Model n} {P : Cycle ℝ* n q} (a : Descent P T)

theorem jacobian (hq : 0 < q) :
    constantCoeff (gram (jac (T.m ∘ a.p 1) (T.m ∘ a.u 0))) ≠ 0 := by
  obtain ⟨g,hg,he⟩ := jac_map T (a.p 1) (a.u 0)
  rw [← he]
  apply a.nz
  rw [hg,a.pos _ hq,a.vel _ (Nat.zero_le _)]
  exact Or.inl rfl

theorem unit (i : ℕ) (hi : i ≤ q) :
    (T.m ∘ a.u i) ⬝ᵥ (T.m ∘ a.u i) = 1 := by
  have h : a.u i ⬝ᵥ a.u i = 1 := by
    apply T.B.subtype_injective
    rw [RingHom.map_dotProduct,a.vel i hi,P.unit i hi,map_one]
  rw [← RingHom.map_dotProduct,h,map_one]

theorem line (i : ℕ) (hi : i < q) :
    T.m ∘ a.p (i+1) = T.m ∘ a.p i + T.m (a.t i) • (T.m ∘ a.u i) := by
  funext b
  have h : a.p (i+1) b = a.p i b + a.t i * a.u i b := by
    apply T.B.subtype_injective
    rw [map_add,map_mul,a.travel i hi]
    change (T.B.subtype ∘ a.p (i+1)) b = (T.B.subtype ∘ a.p i) b +
      P.t i * (T.B.subtype ∘ a.u i) b
    rw [a.pos _ hi,a.pos _ hi.le,a.vel _ hi.le,P.line i hi]
    rfl
  simp only [Function.comp_apply,h,map_add,map_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem jump (i : ℕ) (hi : i < q) :
    T.B.subtype ∘ (a.u i - a.u (i+1)) = P.u i - P.u (i+1) := by
  rw [← a.vel _ hi.le,← a.vel _ hi]
  funext b
  exact map_sub _ _ _

theorem turn (i : ℕ) (hi : i < q) :
    constantCoeff ((T.m ∘ a.u i) ⬝ᵥ ((T.m ∘ a.u i) - T.m ∘ a.u (i+1))) ≠ 0 := by
  have he : T.m ∘ a.u i - T.m ∘ a.u (i+1) = T.m ∘ (a.u i - a.u (i+1)) := by
    funext b; exact (map_sub T.m _ _).symm
  rw [he,← RingHom.map_dotProduct]
  apply a.nz
  rw [RingHom.map_dotProduct,a.vel _ hi.le,a.jump i hi]
  exact Or.inr ⟨⟨i,hi⟩,rfl⟩

theorem tangent (i : ℕ) (hi : i < q) (j : Vars n) :
    ((T.m ∘ a.u i) - T.m ∘ a.u (i+1)) ⬝ᵥ
      (fun b => pderiv j ((T.m ∘ a.p (i+1)) b)) = 0 := by
  let v := fun b => delta T j (a.p (i+1) b)
  have hm : (a.u i - a.u (i+1)) ⬝ᵥ v = 0 := by
    apply T.B.subtype_injective
    rw [RingHom.map_dotProduct,a.jump i hi,map_zero]
    have hv : T.B.subtype ∘ v = fun b => pderiv j (P.p (i+1) b) := by
      rw [← a.pos _ hi]; rfl
    rw [hv,P.tangent i hi]
  have he : T.m ∘ a.u i - T.m ∘ a.u (i+1) = T.m ∘ (a.u i - a.u (i+1)) := by
    funext b; exact (map_sub T.m _ _).symm
  have hv : (fun b => pderiv j ((T.m ∘ a.p (i+1)) b)) = T.m ∘ v :=
    funext fun b => T.deriv j _
  rw [hv,he,← RingHom.map_dotProduct,hm,map_zero]

end Descent
end Weyl.Jet.Bridge
