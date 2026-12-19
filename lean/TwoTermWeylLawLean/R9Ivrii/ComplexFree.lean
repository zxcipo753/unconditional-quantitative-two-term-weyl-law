module
public import TwoTermWeylLawLean.R9Ivrii.TheoremB

/-! # Linear disjointness of marked fields after complexification -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {K H E : Subfield (PhaseFrac n)} {I : Type}

theorem complexify_independent {v : I → PhaseFrac n} (hv : LinearIndependent K v) :
    LinearIndependent (complexifySubfield n K) (fracToAlg n ∘ v) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g he i hi
  choose a b ha hb hd using fun j => complexifySubfield_decomp n (g j).property
  have hh : fracToAlg n (∑ j ∈ s, a j * v j) +
      fracToAlg n (∑ j ∈ s, b j * v j) * phaseI n =
      fracToAlg n 0 + fracToAlg n 0 * phaseI n := by
    rw [map_zero, zero_mul, add_zero, ← he, map_sum, map_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, hd, Function.comp_apply, map_mul, map_mul,
      add_mul, mul_right_comm (fracToAlg n (b j))]
  obtain ⟨hu,hw⟩ := complexifySubfield_decomp_unique n hh
  have h1 := hv s (fun j => ⟨_,ha j⟩) hu i hi
  have h2 := hv s (fun j => ⟨_,hb j⟩) hw i hi
  have h3 : a i = 0 := congrArg Subtype.val h1
  have h4 : b i = 0 := congrArg Subtype.val h2
  exact Subtype.ext ((hd i).trans (by rw [h3,h4,map_zero,zero_mul,add_zero]; rfl))

private theorem complexify_span (h : K ≤ H) (B : Module.Basis I K (overBase h)) :
    let A := overBase (complexifySubfield_mono n h)
    let w : I → A := fun i =>
      ⟨_, imaginaryBase_mem (fracToAlg n) (phaseI n) (show (B i).val ∈ H from (B i).2)⟩
    ⊤ ≤ Submodule.span (complexifySubfield n K) (Set.range w) := by
  intro A w z _
  let f : overBase h → A := fun x =>
    ⟨_, imaginaryBase_mem (fracToAlg n) (phaseI n) (show x.val ∈ H from x.2)⟩
  let S := Submodule.span (complexifySubfield n K) (Set.range w)
  have hf (x : overBase h) : f x ∈ S := by
    have hx : x ∈ Submodule.span K (Set.range B) := by rw [B.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact Submodule.subset_span (Set.mem_range_self i)
    | zero =>
      rw [show f 0 = 0 from Subtype.ext (map_zero _)]
      exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [show f (x+y) = f x + f y from Subtype.ext (map_add _ _ _)]
      exact S.add_mem hx hy
    | smul a x _ hx =>
      let c : complexifySubfield n K := ⟨_,imaginaryBase_mem (fracToAlg n) (phaseI n) a.2⟩
      rw [show f (a • x) = c • f x from Subtype.ext (map_mul (fracToAlg n) a.val x.val)]
      exact S.smul_mem c hx
  obtain ⟨a,b,ha,hb,hz⟩ := complexifySubfield_decomp n (show z.val ∈ complexifySubfield n H from z.2)
  let t : complexifySubfield n K := ⟨phaseI n,root_mem _ _⟩
  rw [show z = f ⟨a,ha⟩ + t • f ⟨b,hb⟩ from Subtype.ext (hz.trans (by
    rw [mul_comm _ (phaseI n)]; rfl))]
  exact S.add_mem (hf _) (S.smul_mem _ (hf _))

theorem FreeOver.complexify (d : FreeOver K H E) :
    FreeOver (complexifySubfield n K) (complexifySubfield n H) (complexifySubfield n E) := by
  have h := d.hKH
  have h' := complexifySubfield_mono n h
  refine ⟨h', complexifySubfield_mono n d.hKE, complexify_rel_alg_closed n h d.hreg, ?_⟩
  let B := Module.Basis.ofVectorSpace K (overBase h)
  let A := overBase h'
  let w : _ → A := fun i =>
    ⟨_, imaginaryBase_mem (fracToAlg n) (phaseI n) (show (B i).val ∈ H from (B i).2)⟩
  have hi : LinearIndependent (complexifySubfield n K) w :=
    LinearIndependent.of_comp A.val.toLinearMap (complexify_independent
      (B.linearIndependent.map' (overBase h).val.toLinearMap
        (LinearMap.ker_eq_bot.mpr (overBase h).val.injective)))
  let B' := Module.Basis.mk hi (complexify_span h B)
  change A.LinearDisjoint (overBase (complexifySubfield_mono n d.hKE))
  have dis : (overBase h).LinearDisjoint (overBase d.hKE) := d.hld
  apply IntermediateField.LinearDisjoint.of_basis_left B'
  have he : LinearIndependent E ((overBase h).val ∘ B) :=
    dis.linearIndependent_left B.linearIndependent
  simp only [B',Module.Basis.coe_mk]
  exact complexify_independent he

end Ivrii.Formal
