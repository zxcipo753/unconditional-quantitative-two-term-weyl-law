module
public import TwoTermWeylLawLean.R9Ivrii.OrdinarySection

/-! # Factoring the reduction of the monic section -/

public section
noncomputable section
namespace Ivrii.Formal.TangentSlice
open Polynomial

variable {L : Type} [Field L] [IsAlgClosed L] {f : L[X]} {y : L}

theorem factor_double (hm : f.Monic) (hy : f.eval y = 0)
    (h1 : (derivative f).eval y = 0) (h2 : (derivative (derivative f)).eval y ≠ 0)
    (hs : ∀ z, z ≠ y → f.eval z = 0 → (derivative f).eval z ≠ 0) :
    ∃ ts : List L, ts.Nodup ∧ y ∉ ts ∧
      f = (X - C y)^2 * (ts.map (fun t => X - C t)).prod := by
  classical
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show f.IsRoot y from hy)
  have hpy : p.IsRoot y := by
    simpa [hp,IsRoot,derivative_mul] using h1
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hpy
  have he : f = (X - C y)^2 * q := by rw [hp,hq,sq,mul_assoc]
  have hq0 : q.eval y ≠ 0 := by
    intro hz
    apply h2
    simp [hp,hq,derivative_mul,hz]
  have hqm : q.Monic := ((monic_X_sub_C y).pow 2).of_mul_monic_left (he ▸ hm)
  have hn : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra! h
    obtain ⟨hz,hz'⟩ := (one_lt_rootMultiplicity_iff_isRoot hqm.ne_zero).mp h
    change q.eval z = 0 at hz
    change (derivative q).eval z = 0 at hz'
    apply hs z (by rintro rfl; contradiction) (by rw [he,eval_mul,hz,mul_zero])
    rw [he,derivative_mul,eval_add,eval_mul,eval_mul,hz,hz',mul_zero,mul_zero,add_zero]
  refine ⟨q.roots.toList,Multiset.coe_nodup.mp (by rwa [Multiset.coe_toList]),?_,?_⟩
  · simpa [mem_roots hqm.ne_zero,IsRoot] using hq0
  · have hsplit := (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
    rw [he]
    congr 1
    conv => lhs; rw [hsplit]
    rw [← Multiset.coe_toList q.roots,Multiset.map_coe,Multiset.prod_coe,Multiset.coe_toList]

theorem factor_scaled {a : L} (ha : a ≠ 0) (hm : (C a * f).Monic)
    (hy : f.eval y = 0) (h1 : (derivative f).eval y = 0)
    (h2 : (derivative (derivative f)).eval y ≠ 0)
    (hs : ∀ z, z ≠ y → f.eval z = 0 → (derivative f).eval z ≠ 0) :
    ∃ ts : List L, ts.Nodup ∧ y ∉ ts ∧
      C a * f = (X - C y)^2 * (ts.map (fun t => X - C t)).prod := by
  apply factor_double hm
  · simp [hy]
  · simp [h1,derivative_mul]
  · simpa [derivative_mul,ha] using h2
  · intro z hz he
    have h : f.eval z = 0 := by simpa [ha] using he
    simpa [derivative_mul,ha] using hs z hz h

end Ivrii.Formal.TangentSlice
