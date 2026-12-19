module
public import TwoTermWeylLawLean.R9Ivrii.IntegralCenter

/-! ## Simultaneous specialization at the origin of a one-parameter arc -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.NullArc

structure Origin (K M : Type) [Field K] [Field M] [Algebra (PowerSeries K) M] where
  inj : Function.Injective (algebraMap (PowerSeries K) M)
  ev : integralClosure (PowerSeries K) M →+* K
  value : ∀ x, ev (algebraMap (PowerSeries K) _ x) = PowerSeries.constantCoeff x

namespace Origin

variable {K M : Type} [Field K] [Field M] [Algebra (PowerSeries K) M]

theorem exists_origin [IsAlgClosed K] (h : Function.Injective (algebraMap (PowerSeries K) M)) :
    Nonempty (Origin K M) := by
  obtain ⟨ρ,hρ⟩ := integral_center h
  exact ⟨⟨h,ρ,hρ⟩⟩

variable (o : Origin K M)

def Res (x : M) (a : K) : Prop :=
  ∃ r : integralClosure (PowerSeries K) M, (r : M) = x ∧ o.ev r = a

theorem series (x : PowerSeries K) :
    o.Res (algebraMap (PowerSeries K) M x) (PowerSeries.constantCoeff x) :=
  ⟨algebraMap _ _ x,rfl,o.value x⟩

theorem constant (a : K) : o.Res (algebraMap (PowerSeries K) M (PowerSeries.C a)) a := by
  simpa only [PowerSeries.constantCoeff_C] using o.series (PowerSeries.C a)

theorem zero : o.Res 0 0 := ⟨0,rfl,map_zero _⟩

theorem one : o.Res 1 1 := ⟨1,rfl,map_one _⟩

theorem integral {x : M} (h : IsIntegral (PowerSeries K) x) : ∃ a, o.Res x a :=
  ⟨_,⟨x,h⟩,rfl,rfl⟩

variable {o} {x y : M} {a b : K}

theorem Res.unique (h : o.Res x a) (h' : o.Res x b) : a = b := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,he,rfl⟩ := h'
  exact congrArg _ (Subtype.ext he.symm)

theorem Res.ne_zero (h : o.Res x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha (h.unique o.zero)

theorem Res.add (h : o.Res x a) (h' : o.Res y b) : o.Res (x+y) (a+b) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := h'
  exact ⟨r+s,rfl,map_add _ _ _⟩

theorem Res.sub (h : o.Res x a) (h' : o.Res y b) : o.Res (x-y) (a-b) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := h'
  exact ⟨r-s,rfl,map_sub _ _ _⟩

theorem Res.mul (h : o.Res x a) (h' : o.Res y b) : o.Res (x*y) (a*b) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := h'
  exact ⟨r*s,rfl,map_mul _ _ _⟩

theorem Res.pow (h : o.Res x a) (n : ℕ) : o.Res (x^n) (a^n) := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact ⟨r^n,rfl,map_pow _ _ _⟩

theorem Res.sum {I : Type} {s : Finset I} {f : I → M} {g : I → K}
    (h : ∀ i ∈ s, o.Res (f i) (g i)) : o.Res (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using o.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

open Polynomial in
theorem Res.eval (h : o.Res x a) (p : Polynomial (PowerSeries K)) :
    o.Res (aeval x p) (eval₂ PowerSeries.constantCoeff a p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,eval₂_add]
    exact hp.add hq
  | monomial n r =>
    rw [aeval_monomial,eval₂_monomial]
    exact (o.series r).mul (h.pow n)

end Origin
end Ivrii.Formal.NullArc
