module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.SeriesRealPoints
public import TwoTermWeylLawLean.R9Ivrii.PathReduction

/-! # Square roots of series with positive hyperreal constant term -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
open Formal
open Transfer
open scoped ContDiff
variable {n q : ℕ}

theorem root_unit : ∃ f : MvPowerSeries (Fin 1) ℝ, f^2 = 1 + X 0 := by
  let a : Fin 1 → MvPowerSeries (Fin 1) ℝ := fun i => X i * X i + (X i + X i)
  have hz (i) : constantCoeff (a i) = 0 := by simp [a]
  have hd : (Matrix.of fun i j => constantCoeff (pderiv j (a i))).det ≠ 0 := by
    rw [Matrix.det_fin_one,Matrix.of_apply]
    simp only [a,map_add,Derivation.leibniz,smul_eq_mul,pderiv_X_self,map_mul,constantCoeff_X,
      map_one]
    norm_num
  obtain ⟨b,hb,h,_⟩ := mvPowerSeries_formal_inverse hz hd
  have hs := hasSubst_of_constantCoeff_zero hb
  have he := h 0
  simp only [a,subst_add hs,subst_mul hs,subst_X hs] at he
  exact ⟨1 + b 0,by rw [← he]; ring⟩

theorem hyper_root {x : ℝ*} (h : 0 < x) : ∃ y : ℝ*, y^2 = x := by
  obtain ⟨a,rfl⟩ := Hyperreal.ofSeq_surjective x
  have hp := (Hyperreal.ofSeq_lt_ofSeq (f := fun _ => 0) (g := a)).mp h
  refine ⟨val (fun i => Real.sqrt (a i)),?_⟩
  rw [← map_pow]
  exact Filter.Germ.coe_eq.mpr (hp.mono fun i hi => Real.sq_sqrt hi.le)

theorem positive_root {σ : Type} {x : MvPowerSeries σ ℝ*} (hx : 0 < constantCoeff x) :
    ∃ y, y^2 = x := by
  obtain ⟨y,hy⟩ := hyper_root hx
  obtain ⟨f,hf⟩ := root_unit
  let m : ℝ →+* ℝ* := diag ℝ (Filter.hyperfilter ℕ)
  let a : Fin 1 → MvPowerSeries σ ℝ* := fun _ => C ((constantCoeff x)⁻¹) * x - 1
  have h0 (i) : constantCoeff (a i) = 0 := by
    simp only [a,map_sub,map_mul,constantCoeff_C,map_one,inv_mul_cancel₀ hx.ne',sub_self]
  have hs := hasSubst_of_constantCoeff_zero h0
  refine ⟨C y * substAlgHom hs (MvPowerSeries.map m f),?_⟩
  rw [mul_pow,← map_pow,hy,← map_pow,← map_pow,hf,map_add,map_one,map_X,map_add,map_one,
    substAlgHom_apply,subst_X hs]
  unfold a
  rw [add_sub_cancel,← mul_assoc,← map_mul,mul_inv_cancel₀ hx.ne',map_one,one_mul]

end Ivrii.AppendixA.Diff
