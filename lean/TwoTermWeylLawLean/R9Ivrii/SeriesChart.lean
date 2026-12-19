module
public import TwoTermWeylLawLean.R9Ivrii.SecantMotion

/-! ## The fraction field at the diagonal of a chord -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal
open Transport

structure SeriesChart {K : Type} [Field K] (D : Derivation ℤ K K)
    (M : Type) [Field M] where
  ι : PowerSeries K →+* M
  inj : Function.Injective ι
  frac : ∀ z : M, ∃ p q, ι q ≠ 0 ∧ z = ι p / ι q
  U : Derivation ℤ M M
  V : Derivation ℤ M M
  hd : ∀ s, U (ι s) = ι (horizontal D s)
  vd : ∀ s, V (ι s) = ι (d⁄dX s)
  swap : M →+* M
  flip : ∀ s, swap (ι s) = ι (rev s)

namespace SeriesChart

variable {K M : Type} [Field K] [Field M] {D : Derivation ℤ K K}

theorem exists_chart [CharZero K] (D : Derivation ℤ K K) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M), Nonempty (SeriesChart D M) := by
  let M := FractionRing (PowerSeries K)
  let ι := algebraMap (PowerSeries K) M
  let _ : CharZero M := charZero_of_injective_algebraMap (ι.comp C).injective
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨U,hU⟩ := fraction_extension (A := PowerSeries K) M (horizontal D)
  obtain ⟨V,hV⟩ := fraction_extension (A := PowerSeries K) M (vertical (K := K))
  have he : Function.Injective (ι.comp rev) := hi.comp
    (Function.LeftInverse.injective (show Function.LeftInverse rev rev from rev_invol))
  let τ : M →+* M := IsFractionRing.lift he
  refine ⟨M,inferInstance,inferInstance,⟨ι,hi,?_,U,V,hU,hV,τ,
    IsFractionRing.lift_algebraMap he⟩⟩
  intro z
  obtain ⟨p,q,hq,hz⟩ := IsFractionRing.div_surjective (PowerSeries K) z
  exact ⟨p,q,IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq,hz.symm⟩

variable (J : SeriesChart D M)

theorem commute (x : M) : J.U (J.V x) = J.V (J.U x) := by
  have h (p) : J.U (J.V (J.ι p)) = J.V (J.U (J.ι p)) := by
    rw [J.vd,J.hd,J.hd,J.vd,horizontal_commute]
  obtain ⟨p,q,hn,he⟩ := J.frac x
  have hh := commutator_product J.U J.V x (J.ι q)
  rw [(eq_div_iff hn).mp he,h p,h q,sub_self,sub_self,mul_zero,zero_add] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hn)

theorem invol (x : M) : J.swap (J.swap x) = x := by
  obtain ⟨p,q,_,rfl⟩ := J.frac x
  rw [map_div₀,map_div₀,J.flip,J.flip,J.flip,J.flip,rev_invol,rev_invol]

def t : M := J.ι X

theorem t_ne : J.t ≠ 0 :=
  fun h => X_ne_zero (J.inj (h.trans (map_zero _).symm))

theorem flip_t : J.swap J.t = -J.t := by rw [t,J.flip,rev_X,map_neg]

def rise := J.U + J.V
def fall := J.U - J.V

theorem rise_apply (x : M) : J.rise x = J.U x + J.V x := rfl
theorem fall_apply (x : M) : J.fall x = J.U x - J.V x := rfl

theorem rise_t : J.rise J.t = 1 := by
  rw [rise_apply,t,J.hd,J.vd,horizontal_X,derivative_X,map_zero,map_one,zero_add]

theorem fall_t : J.fall J.t = -1 := by
  rw [fall_apply,t,J.hd,J.vd,horizontal_X,derivative_X,map_zero,map_one,zero_sub]

theorem rise_fall (z : M) : J.rise (J.fall z) = J.fall (J.rise z) := by
  rw [rise_apply,fall_apply,fall_apply,rise_apply,map_sub,map_sub,map_add,map_add,J.commute]
  abel

end SeriesChart
end Ivrii.Formal
