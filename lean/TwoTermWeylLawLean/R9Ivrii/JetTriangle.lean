module
public import TwoTermWeylLawLean.R9Ivrii.JetParameter
import Mathlib.Tactic.LinearCombination

/-! ## Second-order triangle data from the return map -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n}

structure TriangleJet (u v A : V n) (L a b : R n) : Prop where
  left : u ⬝ᵥ u = 1
  right : v ⬝ᵥ v = 1
  perimeter_ne : constantCoeff L ≠ 0
  unit_a : constantCoeff a ≠ 0
  unit_b : constantCoeff b ≠ 0
  stationary : ∀ w, vary w L = 0
  product : a*b = 2*(1 + u ⬝ᵥ v)
  derivative : ∀ w, jet 2 (L * (b * vary w a)) = jet 2 (2*L*(u ⬝ᵥ variation w v) +
    sideFactor a b * pairingDiff (u+v) A w)

theorem triangle_jet (h : Valid 3 P) (hc : JetCloses P 3 2)
    (ht : ∀ i < 3, 0 < constantCoeff (P.travel i)) :
    ∃ L a b, TriangleJet (P.u 0) (P.u 1) (P.p 1) L a b := by
  let L : R n := C (constantCoeff (perimeter P))
  let x := P.travel 1
  let z := P.travel 0
  let t := P.u 0 ⬝ᵥ P.u 1
  have hx : constantCoeff x ≠ 0 := (ht 1 (by decide)).ne'
  have hz : constantCoeff z ≠ 0 := (ht 0 (by decide)).ne'
  have hl : constantCoeff L = constantCoeff (perimeter P) := by simp [L]
  have hl' : constantCoeff L ≠ 0 := by
    rw [hl,perimeter,map_add,map_add]
    exact (add_pos (add_pos (ht 1 (by decide)) (ht 2 (by decide))) (ht 0 (by decide))).ne'
  have hp : jet 2 (perimeter P) = jet 2 L := jet_perimeter h hc
  obtain ⟨h₁,h₂⟩ := central_sides h hc (fun i hi => (ht i hi).ne')
  rw [map_sub,← hl,← map_sub] at h₁ h₂
  have hu := h.unit 0 (by decide)
  have hv := h.unit 1 (by decide)
  have he := jet_closure h hc
  have hm : jet 2 (2*x*z*(1-t)) = jet 2 (L*(2*x+2*z-L)) := by
    refine (jet_triangle_metric hu hv (h.unit 2 (by decide)) he).trans ?_
    change jet 2 (perimeter P * (2*x+2*z-perimeter P)) = _
    simp only [map_mul,map_sub,hp]
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := jet_sides hx hz h₁ h₂ hm
  have hd (w : Weights n) : vary w L = 0 := vary_const w _
  refine ⟨L,a,b,hu,hv,hl',ha',hb',hd,hab,fun w => ?_⟩
  have ht' := tangential_components h (i := 0) (by decide) w
  apply jet_parameter_diff hx hz ha hb hm w (hd w) ht'
  have hv' := jet_triangle_variation hv he (h.line 1 (by decide)) w ht'
    (tangential_components h (i := 1) (by decide) w)
  change jet 2 ((perimeter P - z*(1-t)) * vary w x +
    x*z*(P.u 0 ⬝ᵥ variation w (P.u 1)) + perimeter P*(P.u 1 ⬝ᵥ variation w (P.p 1))) = 0 at hv'
  simp only [map_add,map_mul,map_sub,hp] at hv' ⊢
  exact hv'

end Ivrii.Formal
