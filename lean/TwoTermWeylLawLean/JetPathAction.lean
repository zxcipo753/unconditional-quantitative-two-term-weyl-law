module

public import TwoTermWeylLawLean.JetInfinitePath

@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Infinite

variable {d q : ℕ} {A K : Type} [CommRing A] [Algebra ℚ A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

def action := ∑ i ∈ Finset.range q, p.l (i+1)

theorem action_pos (hq : 1 ≤ q) : 0 < e p.action := by
  rw [action,map_sum]
  exact Finset.sum_pos (fun i hi => p.length_pos (i+1)
    ⟨Nat.succ_pos _,Finset.mem_range.mp hi⟩) (Finset.nonempty_range_iff.mpr (by omega))

theorem square (i : ℕ) (hi : i ∈ Icc 1 q) :
    p.l i ^ 2 = ∑ b, (p.P (if i = q then 1 else i+1) b - p.P i b)^2 := by
  simp_rw [p.edge i hi,mul_pow]
  rw [← Finset.mul_sum,show ∑ b, p.u i b ^ 2 = 1 by simp only [sq,p.unit i hi.2],mul_one]

theorem flight_deriv (i : ℕ) (hi : i ∈ Icc 1 q) (a : Fin (2*(d-1))) :
    D a (p.l i) = ∑ b, p.u i b *
      (D a (p.P (if i = q then 1 else i+1) b) - D a (p.P i b)) := by
  have h := congrArg (D a) (p.unit i hi.2)
  rw [map_sum,Derivation.map_one_eq_zero] at h
  simp only [Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib] at h
  have hz : ∑ b, p.u i b * D a (p.u i b) = 0 := by
    apply (smul_eq_zero.mp (show (2:ℚ) • (∑ b, p.u i b * D a (p.u i b)) = 0 by
      rw [two_smul]; exact h)).resolve_left
    norm_num
  calc
    _ = D a (p.l i) * (∑ b, p.u i b * p.u i b) + p.l i * (∑ b, p.u i b * D a (p.u i b)) := by
      rw [hz,p.unit i hi.2,mul_one,mul_zero,add_zero]
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [← map_sub,p.edge i hi,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      ring

/-- Stationarity is an exact differential identity, including the wrap
from the last flight to the first contact. -/
theorem action_constant (hq : 1 ≤ q) (a : Fin (2*(d-1))) : D a p.action = 0 := by
  let f := fun i => ∑ b, p.u i b * D a (p.P (if i = q then 1 else i+1) b)
  have h (i : ℕ) (hi : i ∈ Finset.range q) : D a (p.l (i+1)) = f (i+1) - f i := by
    have hi' := Finset.mem_range.mp hi
    have hm : i+1 ∈ Icc 1 q := ⟨by omega,hi'⟩
    have hh := p.normal (i+1) hm a
    simp only [Nat.add_sub_cancel,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at hh
    rw [p.flight_deriv _ hm]
    simp only [mul_sub,Finset.sum_sub_distrib,f,ite_eq_right hi'.ne,hh]
  rw [action,map_sum,Finset.sum_congr rfl h,Finset.sum_range_sub]
  simp only [f,p.close,ite_true,ite_eq_right (show 0 ≠ q by omega),zero_add,sub_self]

theorem no_zero_sum (I : Finset (Fin q)) (hi : I.Nonempty) :
    (∑ i ∈ I, p.l (i.val+1)) ≠ 0 := by
  intro he
  have hp : 0 < ∑ i ∈ I, e (p.l (i.val+1)) :=
    Finset.sum_pos (fun i _ => p.length_pos _ ⟨Nat.succ_pos _,i.isLt⟩) hi
  rw [← map_sum,he,map_zero] at hp
  exact lt_irrefl _ hp

end Path

end Weyl.Jet.Infinite
