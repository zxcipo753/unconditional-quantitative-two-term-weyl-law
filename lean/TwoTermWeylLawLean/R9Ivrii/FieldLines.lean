module
public import TwoTermWeylLawLean.R9Ivrii.FullItinerary
public import TwoTermWeylLawLean.R9Ivrii.TangentField
import Mathlib.Tactic.Ring

/-! ## Lines over a supporting field

A point on the line is known, and a common unknown scale makes its
direction rational. Incidence and two-ray intersection do not require
the scale itself to belong to the field. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {L : Type} [Field L] {ι : R n →+* L} {F : Subfield L} {x : L}
    {p u v N : V n} {e : Axes n} {c : Vars n → R n}

def CoordsIn (ι : R n →+* L) (F : Subfield L) (p : V n) : Prop :=
  ∀ j, ι (p j) ∈ F

def Anchored (ι : R n →+* L) (F : Subfield L) (p u : V n) : Prop :=
  ∃ s : R n, CoordsIn ι F (p + s • u)

theorem CoordsIn.sub (hu : CoordsIn ι F u) (hv : CoordsIn ι F v) :
    CoordsIn ι F (u-v) := by
  intro j
  rw [Pi.sub_apply,map_sub]
  exact F.sub_mem (hu j) (hv j)

theorem CoordsIn.dot (hu : CoordsIn ι F u) (hv : CoordsIn ι F v) :
    ι (u ⬝ᵥ v) ∈ F := by
  simp only [dotProduct,map_sum,map_mul]
  exact F.sum_mem fun j _ => F.mul_mem (hu j) (hv j)

theorem CoordsIn.anchor (hp : CoordsIn ι F p) (u : V n) : Anchored ι F p u :=
  ⟨0,by rw [zero_smul,add_zero]; exact hp⟩

theorem Anchored.shift (hp : Anchored ι F p u) (t : R n) : Anchored ι F (p+t • u) u := by
  obtain ⟨s,hs⟩ := hp
  exact ⟨s-t,by rw [add_assoc,← add_smul,add_sub_cancel]; exact hs⟩

theorem initial_anchor (he : constantCoeff (u (e none)) ≠ 0)
    (hc : ∀ i : Fin n, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hf : ∀ i, ι (c i) ∈ F) : Anchored ι F p u := by
  let t := -(p (e none) * (u (e none))⁻¹)
  have ht : p (e none) + t * u (e none) = 0 := by
    dsimp only [t]
    rw [neg_mul,mul_assoc,MvPowerSeries.inv_mul_cancel _ he,mul_one,add_neg_cancel]
  refine ⟨t,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases i with
  | none => rw [ht,map_zero]; exact F.zero_mem
  | some i =>
    rw [(hc i).1,(hc i).2,add_assoc,mul_left_comm t,← mul_add,ht,mul_zero,add_zero]
    exact hf _

theorem scaled_pair (hu : Scaled ι F x u) (hv : Scaled ι F x v) : x^2 * ι (u ⬝ᵥ v) ∈ F := by
  simp only [dotProduct,map_sum,map_mul,Finset.mul_sum,sq]
  apply F.sum_mem
  intro i _
  rw [mul_mul_mul_comm]
  exact F.mul_mem (hu i) (hv i)

theorem Scaled.square (hu : Scaled ι F x u) (h : u ⬝ᵥ u = 1) : x^2 ∈ F := by
  have he := scaled_pair hu hu
  rwa [h,map_one,mul_one] at he

theorem Scaled.pair (hu : Scaled ι F x u) (hv : Scaled ι F x v)
    (h : u ⬝ᵥ u = 1) (hx : x ≠ 0) : ι (u ⬝ᵥ v) ∈ F := by
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero 2 hx)] using
    F.div_mem (scaled_pair hu hv) (hu.square h)

theorem Scaled.mul_vector (hu : Scaled ι F x u) (h : u ⬝ᵥ u = 1) (hx : x ≠ 0)
    {t : R n} (ht : x * ι t ∈ F) : CoordsIn ι F (t • u) := by
  intro j
  rw [Pi.smul_apply,smul_eq_mul,map_mul]
  have he := F.div_mem (F.mul_mem ht (hu j)) (hu.square h)
  rwa [mul_mul_mul_comm x (ι t) x _,← sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 hx)] at he

theorem Anchored.hit (inj : Function.Injective ι) (hp : Anchored ι F p u)
    (hu : Scaled ι F x u) (h : u ⬝ᵥ u = 1) (hx : x ≠ 0) (hn : CoordsIn ι F N)
    (ho : ι (N ⬝ᵥ p) ∈ F) (ht : constantCoeff (u ⬝ᵥ N) ≠ 0) : CoordsIn ι F p := by
  obtain ⟨s,hs⟩ := hp
  have hm := hn.dot hs
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm N u,map_add,map_mul] at hm
  have hd := mul_ne_zero hx (show ι (u ⬝ᵥ N) ≠ 0 from
    fun he => ht (by rw [inj (he.trans (map_zero ι).symm),map_zero]))
  have hs' : x * ι s ∈ F := by
    have ha := F.div_mem (F.mul_mem (hu.square h) (F.sub_mem hm ho)) (scaled_dot hu hn)
    rw [add_sub_cancel_left, sq, mul_mul_mul_comm x x (ι s) _,mul_div_cancel_right₀ _ hd] at ha
    exact ha
  have he := hs.sub (hu.mul_vector h hx hs')
  rwa [add_sub_cancel_right] at he

theorem Anchored.intersection (inj : Function.Injective ι) (hp : Anchored ι F p u)
    (hp' : Anchored ι F p v) (hu : Scaled ι F x u) (hv : Scaled ι F x v)
    (h : u ⬝ᵥ u = 1) (h' : v ⬝ᵥ v = 1) (hx : x ≠ 0)
    (hm : 1 - u ⬝ᵥ v ≠ 0) (hs : 1 + u ⬝ᵥ v ≠ 0) : CoordsIn ι F p := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hp'
  have hd := ha.sub hb
  rw [add_sub_add_left_eq_sub] at hd
  have h1 := scaled_dot hu hd
  have h2 := scaled_dot hv hd
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,h,smul_eq_mul,mul_one,smul_eq_mul,
    map_sub,map_mul] at h1
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,h',smul_eq_mul,smul_eq_mul,
    mul_one,dotProduct_comm v u,map_sub,map_mul] at h2
  let c := ι (u ⬝ᵥ v)
  have hc : c ∈ F := hu.pair hv h hx
  have he : 1 - c^2 ≠ 0 := by
    have hz : ι ((1 - u ⬝ᵥ v) * (1 + u ⬝ᵥ v)) ≠ 0 :=
      fun h0 => mul_ne_zero hm hs (inj (h0.trans (map_zero ι).symm))
    rw [map_mul,map_sub,map_add,map_one] at hz
    rw [← one_pow 2 (M := L),sq_sub_sq]
    exact fun h0 => hz ((mul_comm _ _).trans h0)
  have hh : x * ι a ∈ F := by
    have hm' := F.div_mem (F.sub_mem h1 (F.mul_mem hc h2)) (F.sub_mem F.one_mem (F.pow_mem hc 2))
    have hi : x * (ι a - ι b * c) - c * (x * (ι a * c - ι b)) =
        x * ι a * (1-c^2) := by ring
    change (x * (ι a - ι b * c) - c * (x * (ι a * c - ι b))) / (1-c^2) ∈ F at hm'
    rwa [hi,mul_div_cancel_right₀ _ he] at hm'
  have hi := ha.sub (hu.mul_vector h hx hh)
  rwa [add_sub_cancel_right] at hi

end Ivrii.Formal
