module

public import TwoTermWeylLawLean.JetLineForm
public import TwoTermWeylLawLean.JetSymmetry

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

open scoped InnerProductSpace

def Joint (P U : Lines d →L[ℝ] V d) : Prop :=
  ∀ x, P x = 0 → U x = 0 → x = 0

variable {P U W Q : Lines d →L[ℝ] V d} {N u w : V d}

theorem proper_range (hn : N ≠ 0) (he : ∀ x, ⟪P x,N⟫ = 0) :
    Module.finrank ℝ P.toLinearMap.range < d := by
  have hh : P.toLinearMap.range ≠ ⊤ := by
    intro ht
    obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp ht N
    change P x = N at hx
    exact hn (inner_self_eq_zero.mp (hx ▸ he x : ⟪N,N⟫ = 0))
  simpa using Submodule.finrank_lt hh

theorem Joint.dimension (h : Joint P U) :
    2 * (d-1) ≤ Module.finrank ℝ P.toLinearMap.range + Module.finrank ℝ U.toLinearMap.range := by
  let T := P.toLinearMap.rangeRestrict.prod U.toLinearMap.rangeRestrict
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact h x (congrArg (fun p => (p.1).val) hx) (congrArg (fun p => (p.2).val) hx)
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [Module.finrank_prod,Lines,V,finrank_euclideanSpace_fin] using hh

theorem Joint.rank (h : Joint P U) (hn : N ≠ 0) (hu : u ≠ 0)
    (hp : ∀ x, ⟪N,P x⟫ = 0) (hv : ∀ x, ⟪U x,u⟫ = 0) :
    Module.finrank ℝ P.toLinearMap.range = d-1 := by
  have h₁ := proper_range (P := P) hn (fun x => (real_inner_comm _ _).trans (hp x))
  have h₂ := proper_range hu hv
  have h₃ := h.dimension
  omega

theorem Joint.onto (h : Joint P U) (hn : N ≠ 0) (hu : u ≠ 0)
    (hp : ∀ x, ⟪N,P x⟫ = 0) (hv : ∀ x, ⟪U x,u⟫ = 0)
    (v : V d) (he : ⟪N,v⟫ = 0) : ∃ x, P x = v := by
  have ht : P.toLinearMap.range ≤ (ℝ ∙ N)ᗮ := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hp x)
  have hi : (ℝ ∙ N)ᗮ ≠ ⊤ := by
    intro hh
    have hN : N ∈ (ℝ ∙ N)ᗮ := hh.symm ▸ Submodule.mem_top
    exact hn (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hN))
  have hr := Submodule.finrank_lt hi
  rw [finrank_euclideanSpace_fin] at hr
  have hh := h.rank hn hu hp hv
  have hf := Submodule.eq_of_le_of_finrank_le ht (by omega)
  have ha : v ∈ P.toLinearMap.range := hf.symm ▸
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he
  exact ha

theorem Joint.drift (h : Joint P U) (hp : ∀ x, ⟪N,P x⟫ = 0) (hn : ⟪N,u⟫ ≠ 0)
    {f : ℝ} (he : ∀ x, ∃ a : ℝ, Q x = P x + (f • U x + a • u)) : Joint Q U := by
  intro x hq hu
  obtain ⟨a,ha⟩ := he x
  rw [hq,hu,smul_zero,zero_add] at ha
  have ht := congrArg (fun v => ⟪N,v⟫) ha
  rw [inner_zero_right,inner_add_right,hp,zero_add,real_inner_smul_right] at ht
  rw [(mul_eq_zero.mp ht.symm).resolve_right hn,zero_smul,add_zero] at ha
  exact h x ha.symm hu

/-- A symmetric jump pairing is enough to pass injectivity across
a formal reflection. No common defining hypersurface is required. -/
theorem Joint.bounce (h : Joint P U) (hp : ∀ x, ⟪N,P x⟫ = 0)
    (hv : ∀ x, ⟪U x,u⟫ = 0) (hn : ⟪N,u⟫ ≠ 0)
    (he : ∀ x y, ⟪U x - W x,P y⟫ = ⟪U y - W y,P x⟫) : Joint P W := by
  have hN : N ≠ 0 := fun ht => hn (by rw [ht,inner_zero_left])
  have hu : u ≠ 0 := fun ht => hn (by rw [ht,inner_zero_right])
  intro x hP hW
  let c := ⟪N,U x⟫ / ⟪N,u⟫
  obtain ⟨y,hy⟩ := h.onto hN hu hp hv (U x - c • u)
    (by rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hn,sub_self])
  have hs := he x y
  rw [hW,sub_zero,hy,hP,inner_zero_right,inner_sub_right,real_inner_smul_right,
    hv,mul_zero,sub_zero] at hs
  exact h x hP (inner_self_eq_zero.mp hs)

end Jet
end Weyl
