module
public import TwoTermWeylLawLean.R9Ivrii.NewConstant

/-! ## Changing independent ray coordinates inside the preceding field -/

public section
noncomputable section
namespace Ivrii.Formal

variable {L I : Type} [Field L] {F : Subfield L} {D D' : I → Derivation ℤ L L}

theorem derivation_base_change [Fintype I] [DecidableEq I] (hf : DiffClosed D F)
    {c : I → L} (hc : ∀ j, c j ∈ F)
    (hd : ∀ i j, D' i (c j) = (Pi.single i 1 : I → L) j)
    (hspan : ∀ i, ∃ r : I → L, ∀ z, D' i z = ∑ j, r j * D j z) :
    DiffClosed D' F := by
  choose r hr using hspan
  let A : Matrix I I L := Matrix.of fun i j => D i (c j)
  let B : Matrix I I L := Matrix.of r
  have hba : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change ∑ k, r i k * D k (c j) = _
    rw [← hr,hd]
    simp [Pi.single_apply,eq_comm]
  have hab : A * B = 1 := mul_eq_one_comm.mp hba
  have hm (i) : ∀ j, r i j ∈ F := by
    apply linear_descent (A := fun j k => D k (c j)) (u := r i)
    · exact fun j k => hf k _ (hc j)
    · intro j
      simp_rw [mul_comm (D _ _),← hr,hd]
      by_cases hh : j = i
      · rw [hh,Pi.single_eq_same]; exact F.one_mem
      · rw [Pi.single_eq_of_ne hh]; exact F.zero_mem
    · intro j
      refine ⟨fun k => r k j,fun k => ?_⟩
      have ht := congrArg (fun M : Matrix I I L => M k j) hab
      simp only [Matrix.mul_apply,Matrix.one_apply,A,B,Matrix.of_apply] at ht
      simpa only [mul_comm] using ht
  intro i z hz
  rw [hr]
  exact F.sum_mem fun j _ => F.mul_mem (hm i j) (hf j z hz)

variable {n : ℕ} [Algebra (R n) L] [IsFractionRing (R n) L]
    {W W' : Vars n → Weights n} {d d' : Vars n → Derivation ℤ L L}

theorem fraction_span (hw : TotalFrame W)
    (hd : ∀ i f, d i (algebraMap (R n) L f) = algebraMap (R n) L (vary (W i) f))
    (hd' : ∀ i f, d' i (algebraMap (R n) L f) = algebraMap (R n) L (vary (W' i) f))
    (i : Vars n) : ∃ r : Vars n → L, ∀ z, d' i z = ∑ j, r j * d j z := by
  obtain ⟨b,hb⟩ := hw (W' i)
  let ι := algebraMap (R n) L
  let δ : Derivation ℤ L L := ∑ j, ι (b j) • d j
  have he (x) : δ x = ∑ j, ι (b j) * d j x := by
    change (δ : L →ₗ[ℤ] L) x = _
    unfold δ
    rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply]
    rfl
  have hh (f) : d' i (ι f) = δ (ι f) := by
    rw [he,hd',hb,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hd,map_mul]
  refine ⟨fun j => ι (b j),fun z => ?_⟩
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (R n) z
  rw [← he,Derivation.leibniz_div,Derivation.leibniz_div,hh,hh]

end Ivrii.Formal
