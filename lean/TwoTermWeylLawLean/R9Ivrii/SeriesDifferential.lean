module
public import TwoTermWeylLawLean.R9Ivrii.RayTransport
public import TwoTermWeylLawLean.R9Ivrii.FractionVariation

/-! ## Parameter differentiation of univariate Taylor series -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.Transport

variable {K : Type} [Field K] (D : Derivation ℤ K K)

def coefficientAdd : PowerSeries K →+ PowerSeries K where
  toFun f := mk fun n => D (coeff n f)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

def horizontal : Derivation ℤ (PowerSeries K) (PowerSeries K) :=
  Derivation.mk' (coefficientAdd D).toIntLinearMap (by
    intro f g
    change mk (fun n => D (coeff n (f*g))) =
      f * mk (fun n => D (coeff n g)) + g * mk (fun n => D (coeff n f))
    rw [mul_comm g]
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk,coeff_mul,map_sum,Derivation.leibniz,smul_eq_mul,map_add,
      Finset.sum_add_distrib,mul_comm (D _) _])

theorem coeff_horizontal (f : PowerSeries K) (n : ℕ) :
    coeff n (horizontal D f) = D (coeff n f) := coeff_mk n (fun i => D (coeff i f))

theorem center_horizontal (f : PowerSeries K) :
    constantCoeff (horizontal D f) = D (constantCoeff f) := by
  simp only [← coeff_zero_eq_constantCoeff_apply,coeff_horizontal]

theorem horizontal_C (v : K) : horizontal D (C v) = C (D v) := by
  ext n
  rw [coeff_horizontal,coeff_C,coeff_C]
  split <;> simp

theorem horizontal_X : horizontal D X = 0 := by
  ext n
  rw [coeff_horizontal,coeff_X,map_zero]
  split <;> simp [Derivation.map_one_eq_zero]

theorem horizontal_commute (f : PowerSeries K) :
    d⁄dX (horizontal D f) = horizontal D (d⁄dX f) := by
  ext n
  rw [coeff_derivative,coeff_horizontal,coeff_horizontal,coeff_derivative,
    Derivation.leibniz,map_add,Derivation.map_one_eq_zero,Derivation.map_natCast,
    add_zero,smul_zero,zero_add,smul_eq_mul,mul_comm]

def vertical : Derivation ℤ (PowerSeries K) (PowerSeries K) :=
  Derivation.mk' derivative.toLinearMap.toAddMonoidHom.toIntLinearMap
    (fun _ _ => derivative.leibniz _ _)

theorem vertical_apply (f : PowerSeries K) : vertical f = d⁄dX f := rfl

open TrivSqZeroExt in
theorem fraction_extension {A : Type} [CommRing A] [IsDomain A] [Algebra ℤ A] (M : Type)
    [Field M] [Algebra A M] [IsFractionRing A M] (d : Derivation ℤ A A) :
    ∃ e : Derivation ℤ M M, ∀ x, e (algebraMap A M x) = algebraMap A M (d x) := by
  let f : A →+* TrivSqZeroExt M M :=
    { toFun := fun x => (algebraMap A M x,algebraMap A M (d x))
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_one' := by apply TrivSqZeroExt.ext <;> simp
      map_add' := by intros; apply TrivSqZeroExt.ext <;> simp <;> rfl
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · simp
          rfl
        · simp only [TrivSqZeroExt.snd_mk,Derivation.leibniz,smul_eq_mul,map_add,map_mul]
          rw [mul_comm (algebraMap A M y)]
          rfl }
  have hu (x : nonZeroDivisors A) : IsUnit (f x) := by
    rw [isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors x.2
  let g : M →+* TrivSqZeroExt M M := IsLocalization.lift hu
  have hf (x : A) : g (algebraMap A M x) = f x := IsLocalization.lift_eq hu x
  have h1 (x : M) : (g x).fst = x := by
    have he : (fstHom M M M).toRingHom.comp g = RingHom.id M := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      ext t
      change (g (algebraMap A M t)).fst = algebraMap A M t
      rw [hf]
      rfl
    exact DFunLike.congr_fun he x
  let v : M →+ M := (sndHom M M).toAddMonoidHom.comp g.toAddMonoidHom
  have hd (x y : M) : v.toIntLinearMap (x*y) =
      x • v.toIntLinearMap y + y • v.toIntLinearMap x := by
    change (g (x*y)).snd = x • (g y).snd + y • (g x).snd
    rw [map_mul,snd_mul,h1,h1,op_smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_comm _ y]
  refine ⟨Derivation.mk' v.toIntLinearMap hd,fun a => ?_⟩
  change (g (algebraMap A M a)).snd = _
  rw [hf]
  rfl

end Ivrii.Formal.Transport
