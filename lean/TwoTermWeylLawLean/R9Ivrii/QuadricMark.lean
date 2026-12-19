module
public import TwoTermWeylLawLean.R9Ivrii.Secant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## Quadric contacts in the formal series model

A mark on Q has position on the quadric and the same tangent hyperplane.
The multiplier between the polynomial gradient and the graph normal is
an arbitrary nonzero series. No rationality of any of these data is
included in the definition. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {n q i : ℕ} {P : Path n} {e : Axes n} {Q : Quadric n}

def Quadric.rel (Q : Quadric n) (e : Axes n) (p : V n) (j : Coord n) : R n :=
  p (e j) - algebraMap ℝ (R n) (Q.point j)

def Quadric.At (Q : Quadric n) (e : Axes n) (p N : V n) : Prop :=
  Q.value (Q.rel e p) = 0 ∧ ∃ k : R n, k ≠ 0 ∧
    ∀ j, Q.gradient (Q.rel e p) j = k * N (e j)

def Quadric.Word (Q : Quadric n) (e : Axes n) (P : Path n) (q : ℕ) : Prop :=
  ∀ i < q, Q.At e (P.p (i+1)) ((P.graph i).normal (P.p (i+1)))

variable {L : Type} [Field L] [Algebra ℝ L] {F : Subfield L} {φ : R n →ₐ[ℝ] L}
  {p N : V n}

theorem Quadric.At.map (h : Q.At e p N) (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ) :
    Q.value (φ ∘ Q.rel e p) = 0 ∧ ∃ k : L, k ≠ 0 ∧
      ∀ j, Q.gradient (φ ∘ Q.rel e p) j = k * φ (N (e j)) := by
  obtain ⟨hval,k,hk,hg⟩ := h
  refine ⟨?_,φ k,fun hz => hk (inj (hz.trans (map_zero _).symm)),fun j => ?_⟩
  · simpa only [value, form, lin, Function.comp_apply, map_add, map_sum, map_mul,
      AlgHom.commutes, map_zero] using congrArg φ hval
  · simpa only [gradient, Function.comp_apply, map_add, map_sum, map_mul,
      AlgHom.commutes] using congrArg φ (hg j)

theorem Quadric.rel_mem_iff (Q : Quadric n) (e : Axes n) (φ : R n →ₐ[ℝ] L)
    (hc : ∀ a : ℝ, algebraMap ℝ L a ∈ F) (p : V n) :
    (∀ j, (φ ∘ Q.rel e p) j ∈ F) ↔ ∀ j, φ (p j) ∈ F := by
  simp only [Function.comp_apply, rel, map_sub, AlgHom.commutes]
  constructor
  · intro h j
    obtain ⟨a,rfl⟩ := e.surjective j
    simpa only [sub_add_cancel] using F.add_mem (h a) (hc (Q.point a))
  · exact fun h _ => F.sub_mem (h _) (hc _)

theorem Quadric.At.normal_mem {G : Graph n} (h : Q.At e p (G.normal p))
    (inj : Function.Injective φ) (hc : ∀ a : ℝ, algebraMap ℝ L a ∈ F)
    (hp : ∀ j, φ (p j) ∈ F) : ∀ j, φ (G.normal p j) ∈ F := by
  obtain ⟨_,k,hk,hg⟩ := h.map φ inj
  have hw := (Q.rel_mem_iff e φ hc p).mpr hp
  have hm : k ∈ F := by
    have he := hg (e.symm (G.axes none))
    rw [Equiv.apply_symm_apply, Graph.normal, Equiv.symm_apply_apply, map_one, mul_one] at he
    rw [← he]
    exact Q.gradient_mem hc hw _
  intro j
  obtain ⟨a,rfl⟩ := e.surjective j
  have he : φ (G.normal p (e a)) = Q.gradient (φ ∘ Q.rel e p) a / k :=
    (eq_div_iff hk).mpr (by rw [hg, mul_comm])
  rw [he]
  exact F.div_mem (Q.gradient_mem hc hw a) hm

theorem Quadric.At.transverse (h : Q.At e (P.p (i+1)) ((P.graph i).normal (P.p (i+1))))
    (inj : Function.Injective φ) (hv : Valid q P) (hi : i < q)
    {s : L} (hs : s ≠ 0) :
    Q.gradient (φ ∘ Q.rel e (P.p (i+1))) ⬝ᵥ (fun j => s * φ (P.u i (e j))) ≠ 0 := by
  obtain ⟨_,k,hk,hg⟩ := h.map φ inj
  let N := (P.graph i).normal (P.p (i+1))
  have hn : φ (P.u i ⬝ᵥ N) ≠ 0 := by
    intro hz
    have he := inj (hz.trans (map_zero φ).symm)
    apply hv.transverse i hi
    change MvPowerSeries.constantCoeff (P.u i ⬝ᵥ N) = 0
    rw [he, map_zero]
  have he : Q.gradient (φ ∘ Q.rel e (P.p (i+1))) ⬝ᵥ (fun j => s * φ (P.u i (e j))) =
      k*s*φ (P.u i ⬝ᵥ N) := by
    simp only [dotProduct, hg, map_sum, map_mul, Finset.mul_sum]
    rw [← Equiv.sum_comp e (fun j => k*s*(φ (P.u i j) * φ (N j)))]
    apply Finset.sum_congr rfl
    intros
    dsimp only [N]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero hk hs) hn

theorem Quadric.next_mem (h : Q.Word e P q) (hv : Valid q P) (hi : i+1 < q)
    (inj : Function.Injective φ) (hc : ∀ a : ℝ, algebraMap ℝ L a ∈ F)
    (hp : ∀ j, φ (P.p (i+1) j) ∈ F)
    {s : L} (hs : s ≠ 0) (hu : Scaled φ.toRingHom F s (P.u (i+1))) :
    ∀ j, φ (P.p (i+1+1) j) ∈ F := by
  have hw := (Q.rel_mem_iff e φ hc _).mpr hp
  apply (Q.rel_mem_iff e φ hc _).mp
  refine Quadric.secant (Q := Q) (t := φ (P.travel (i+1)) / s) hc hw
    (fun j => hu (e j)) ?_ ((h i (Nat.lt_of_succ_lt hi)).map φ inj).1
    ((h (i+1) hi).map φ inj).1 ((h (i+1) hi).transverse inj hv hi hs)
  funext j
  simp only [Function.comp_apply, rel, hv.line _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_add, map_mul, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  field_simp
  ring

end Ivrii.Formal
