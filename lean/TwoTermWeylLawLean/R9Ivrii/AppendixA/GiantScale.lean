module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleSection
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.UltraPoints

/-! # A scale dominating all coefficients and polynomial evaluations -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {ι : Type} (U : Ultrafilter ι)
local notation "G" => Germ (U : Filter ι) K

variable (K) in
def diag : K →+* G where
  toFun x := Germ.const x
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem large_scale (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (L : Type) (_ : Field L) (_ : LinearOrder L) (_ : IsStrictOrderedRing L)
      (f : K →+* L) (s : Scale L), (∀ a, |f a| ≤ s.b) ∧
      (CrossRoot K → CrossRoot L) ∧ (RealBase K → RealBase L) := by
  let V := Ultrafilter.of (atTop : Filter K)
  let b : Germ (V : Filter K) K := ultra K V id
  have hb (x : K) : diag K V x ≤ b :=
    Germ.coe_le.mpr ((eventually_ge_atTop x).filter_mono (Ultrafilter.of_le _))
  have h2 : 2 ≤ b := by simpa only [map_ofNat] using hb 2
  refine ⟨_,inferInstanceAs (Field (Germ (V : Filter K) K)),inferInstance,inferInstance,
    diag K V,⟨b,h2⟩,?_,ultra_cross V,ultra_base V⟩
  intro a
  change |(Germ.const a : Germ (V : Filter K) K)| ≤ b
  rw [← Germ.const_abs]
  exact hb _

variable {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    {s : Scale L} {f : K →+* L}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_bound (h : ∀ a, |f a| ≤ s.b) (p : K[X]) :
    |p.eval₂ f s.b⁻¹| ≤ s.b := by
  suffices ∃ a, |p.eval₂ f s.b⁻¹| ≤ f a from by
    obtain ⟨a,ha⟩ := this
    exact ha.trans ((le_abs_self _).trans (h a))
  induction p using Polynomial.induction_on with
  | C c =>
    rw [eval₂_C]
    rcases le_total 0 (f c) with hc|hc
    · exact ⟨c,(abs_of_nonneg hc).le⟩
    exact ⟨-c,by rw [map_neg,abs_of_nonpos hc]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by rw [eval₂_add,map_add]; exact (abs_add_le ..).trans (add_le_add ha hb)⟩
  | monomial n c ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a,?_⟩
    rw [pow_succ,← mul_assoc,eval₂_mul,eval₂_X,abs_mul,abs_of_pos (inv_pos.mpr s.pos)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ s.one_le)).trans ha

end Ivrii.AppendixA.Diff
