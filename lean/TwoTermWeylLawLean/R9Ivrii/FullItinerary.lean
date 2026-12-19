module
public import TwoTermWeylLawLean.R9Ivrii.RayRank

/-! ## Every intermediate ray has full slope/intercept rank

A unit transverse reflection is its own inverse. The central kernel
of the reflected ray at the mark is therefore trivial. Induction keeps
all intermediate line parameters available in both the signed and
coincident-contact cases. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {u v N p : V n} {G : Graph n} {w : Weights n}

theorem center_normal_ne (ht : constantCoeff (u ⬝ᵥ N) ≠ 0)
    (hr : (N ⬝ᵥ N) • (u-v) = (2 * (u ⬝ᵥ N)) • N) :
    constantCoeff (N ⬝ᵥ N) ≠ 0 := by
  intro hz
  have he := congrArg (fun t => constantCoeff (u ⬝ᵥ t)) hr
  simp only [dotProduct_smul,smul_eq_mul,map_mul,hz,zero_mul,map_ofNat] at he
  exact mul_ne_zero (mul_ne_zero two_ne_zero ht) ht he.symm

theorem reflected_stationary (hn : constantCoeff (N ⬝ᵥ N) ≠ 0)
    (hr : (N ⬝ᵥ N) • (u-v) = (2 * (u ⬝ᵥ N)) • N)
    (hu : centerVec (variation w u) = 0) (hd : centerVec (variation w N) = 0) :
    centerVec (variation w v) = 0 := by
  have he := congrArg (fun t => centerVec (variation w t)) hr
  simp only [variation_smul,variation_sub,center_add,center_smul,center_sub,
    Derivation.leibniz,smul_eq_mul,vary_two,mul_zero,add_zero,vary_dot,map_add,
    map_mul,center_dot,hu,hd,dotProduct_zero,smul_zero,zero_smul,
    mul_zero,zero_sub,smul_neg,neg_eq_zero] at he
  rw [center_dot] at hn
  exact (smul_eq_zero.mp he).resolve_left hn

theorem Full.reflect (hf : Full p u) (hg : G.Incident p) (hv : v ⬝ᵥ v = 1)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hr : (G.normal p ⬝ᵥ G.normal p) • (u-v) = (2 * (u ⬝ᵥ G.normal p)) • G.normal p) :
    Full p v := by
  let N := G.normal p
  have hN : constantCoeff (N ⬝ᵥ N) ≠ 0 := center_normal_ne ht hr
  have hn : N ⬝ᵥ N ≠ 0 := fun he => hN (he ▸ map_zero constantCoeff)
  have he : v ⬝ᵥ N = -(u ⬝ᵥ N) := eq_neg_of_add_eq_zero_right (reflection_pair hn hr)
  have hv' : constantCoeff (v ⬝ᵥ N) ≠ 0 := by rw [he,map_neg]; exact neg_ne_zero.mpr ht
  have hr' : (N ⬝ᵥ N) • (v-u) = (2 * (v ⬝ᵥ N)) • N := by
    rw [← neg_sub u v,smul_neg,he,mul_neg,neg_smul]
    exact congrArg Neg.neg hr
  apply full_of_contact_kernel hg hv hv'
  intro w hp hw
  exact hf.kernel hp (reflected_stationary hN hr' hw (center_stationary_normal hg hp))

theorem Valid.full_at (h : Valid q P) (i : ℕ) (hi : i ≤ q) : Full (P.p i) (P.u i) := by
  induction i with
  | zero => exact h.full
  | succ i ih =>
    have hf : Full (P.p (i+1)) (P.u i) := by
      rw [h.line i hi]
      exact (ih (Nat.le_of_succ_le hi)).shift _
    exact hf.reflect (h.incidence i hi) (h.unit (i+1) hi) (h.transverse i hi)
      (h.reflection i hi)

def Path.suffix (P : Path n) (i : ℕ) : Path n where
  p k := P.p (i+k)
  u k := P.u (i+k)
  travel k := P.travel (i+k)
  graph k := P.graph (i+k)

theorem Valid.suffix (h : Valid q P) {i k : ℕ} (hi : i+k ≤ q) :
    Valid k (P.suffix i) where
  full := h.full_at i (by omega)
  unit j hj := h.unit (i+j) (by omega)
  line j hj := h.line (i+j) (by omega)
  incidence j hj := h.incidence (i+j) (by omega)
  transverse j hj := h.transverse (i+j) (by omega)
  reflection j hj := h.reflection (i+j) (by omega)

theorem Valid.angle_ne (hn : 1 ≤ n) (h : Valid q P) (i : ℕ) (hi : i < q) :
    1 - P.u i ⬝ᵥ P.u (i+1) ≠ 0 ∧ 1 + P.u i ⬝ᵥ P.u (i+1) ≠ 0 :=
  by
    have h1 : Valid 1 (P.suffix i) := h.suffix (i := i) (k := 1) hi
    have hh := first_angle_ne hn h1 Nat.one_pos
    simpa only [Path.suffix,Nat.add_zero] using hh

end Ivrii.Formal
