module

public import TwoTermWeylLawLean.SemialgPoly
public import TwoTermWeylLawLean.BranchNonvanish

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open RealQE

/-! ## Finite-dimensional jet coordinates for box configurations -/

abbrev dimIn (d : ℕ) := d + (d - 1)

abbrev BoxIdx (d q n : ℕ) :=
  Fin (dimIn d) ⊕
  (Fin q × Mon d (n + 2)) ⊕
  Mon (dimIn d) n ⊕
  (Fin q × Mon (dimIn d) n) ⊕
  (Fin q × Fin d × Mon (dimIn d) n) ⊕
  (Fin (q + 1) × Fin d × Mon (dimIn d) n) ⊕
  (Fin q × Fin d × Mon (dimIn d) n) ⊕
  (Fin q × Mon (dimIn d) n) ⊕
  Mon (dimIn d) n ⊕
  (Fin d × Mon (dimIn d) n) ⊕
  (Fin d × Mon (dimIn d) n)

section

variable {d q n : ℕ}

abbrev vz (v : BoxIdx d q n → ℝ) : Input d :=
  WithLp.toLp 2 fun t => v (Sum.inl t)

abbrev vr (v : BoxIdx d q n → ℝ) (i : Fin q) : Mon d (n + 2) → ℝ :=
  fun α => v (Sum.inr (Sum.inl (i, α)))

abbrev vs0 (v : BoxIdx d q n → ℝ) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inl α)))

abbrev vl (v : BoxIdx d q n → ℝ) (i : Fin q) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, α)))))

abbrev vP (v : BoxIdx d q n → ℝ) (i : Fin q) (j : Fin d) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, α))))))

abbrev vu (v : BoxIdx d q n → ℝ) (i : Fin (q + 1)) (j : Fin d) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, α)))))))

abbrev vG (v : BoxIdx d q n → ℝ) (i : Fin q) (j : Fin d) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, α))))))))

abbrev vW (v : BoxIdx d q n → ℝ) (i : Fin q) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, α)))))))))

abbrev vcl (v : BoxIdx d q n → ℝ) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl α)))))))))

abbrev vdef1 (v : BoxIdx d q n → ℝ) (j : Fin d) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, α)))))))))))

abbrev vdef2 (v : BoxIdx d q n → ℝ) (j : Fin d) : Mon (dimIn d) n → ℝ :=
  fun α => v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, α)))))))))))

end

/-! ## Affine and quadratic input jets -/

def unitMon {m k : ℕ} (hk : 1 ≤ k) (t : Fin m) : Mon m k :=
  ⟨fun i => if i = t then ⟨1,by omega⟩ else 0, by
    have hsum : ∑ i : Fin m, (if i = t then (⟨1,by omega⟩ : Fin (k + 1)) else 0).val = 1 := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ t)).elim
    rw [hsum]; exact hk⟩

theorem unitMon_ne_zeroMon {m k : ℕ} (hk : 1 ≤ k) (t : Fin m) :
    unitMon hk t ≠ zeroMon m k := by
  intro h
  have ht := congrArg (fun α : Mon m k => (α.1 t).val) h
  simp [unitMon,zeroMon] at ht

def linJet {m k : ℕ} (hk : 1 ≤ k) (c : ℝ) (t : Fin m) : Mon m k → ℝ :=
  fun α => if α = zeroMon m k then c else if α = unitMon hk t then 1 else 0

theorem evalJet_linJet {m k : ℕ} (hk : 1 ≤ k) (c : ℝ) (t : Fin m) (h : V m) :
    evalJet (linJet hk c t) h = c + h t := by
  unfold evalJet linJet
  have hne : unitMon hk t ≠ zeroMon m k := unitMon_ne_zeroMon hk t
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroMon m k))]
  have hmem : unitMon hk t ∈ Finset.univ.erase (zeroMon m k) :=
    Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have h0 : (if zeroMon m k = zeroMon m k then c else if zeroMon m k = unitMon hk t then 1 else 0) *
      monFun (fun i => ((zeroMon m k).1 i).val) h = c := by
    simp [monFun,zeroMon]
  have h1 : (if unitMon hk t = zeroMon m k then c else if unitMon hk t = unitMon hk t then 1 else 0) *
      monFun (fun i => ((unitMon hk t).1 i).val) h = h t := by
    simp only [hne,↓reduceIte,one_mul]
    unfold monFun unitMon
    rw [Finset.prod_eq_single t]
    · simp
    · intro i _ hni; simp [hni]
    · intro h'; exact (h' (Finset.mem_univ t)).elim
  have hrest : ∑ α ∈ (Finset.univ.erase (zeroMon m k)).erase (unitMon hk t),
      (if α = zeroMon m k then c else if α = unitMon hk t then 1 else 0) *
        monFun (fun i => (α.1 i).val) h = 0 := by
    apply Finset.sum_eq_zero
    intro α hα
    have h1' : α ≠ unitMon hk t := (Finset.mem_erase.mp hα).1
    have h0' : α ≠ zeroMon m k := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
    simp [h0',h1']
  rw [h0,h1,hrest,add_zero]

def posJet {d n : ℕ} (hn : 1 ≤ n) (z : Input d) (j : Fin d) : Mon (dimIn d) n → ℝ :=
  linJet hn (z ⟨j.val,by omega⟩) ⟨j.val,by change j.val < d + (d - 1); omega⟩

def slopeJet {d n : ℕ} (hn : 1 ≤ n) (z : Input d) (j : Fin (d - 1)) : Mon (dimIn d) n → ℝ :=
  linJet hn (z ⟨d + j.val,by omega⟩) ⟨d + j.val,by change d + j.val < d + (d - 1); omega⟩

def quadSlopeJet {d n : ℕ} (hn : 1 ≤ n) (z : Input d) : Mon (dimIn d) n → ℝ :=
  fun α => constJet 1 α + ∑ j : Fin (d - 1), mulJet (slopeJet hn z j) (slopeJet hn z j) α

def graphJet {d n : ℕ} (hn : 1 ≤ n) (z : Input d) (j : Fin d) : Mon (dimIn d) n → ℝ :=
  if h : j.val < d - 1 then slopeJet hn z ⟨j.val,h⟩ else constJet 1

def shiftP {d m n : ℕ} (P : Fin d → Mon m n → ℝ) (j : Fin d) : Mon m n → ℝ :=
  subJet (P j) (constJet (P j (zeroMon m n)))

def prevP {d q n : ℕ} (hn : 1 ≤ n) (v : BoxIdx d q n → ℝ) (i : Fin q) (j : Fin d) :
    Mon (dimIn d) n → ℝ :=
  if h : i.val = 0 then posJet hn (vz v) j else vP v ⟨i.val - 1,by omega⟩ j

theorem evalJet_posJet {d n : ℕ} (hn : 1 ≤ n) (z h : Input d) (j : Fin d) :
    evalJet (posJet hn z j) h = position d (z + h) j := by
  rw [posJet,evalJet_linJet]
  simp [position,coord,show j.val < dimIn d by dsimp only [dimIn]; omega]

theorem evalJet_slopeJet {d n : ℕ} (hn : 1 ≤ n) (z h : Input d) (j : Fin (d - 1)) :
    evalJet (slopeJet hn z j) h = slope d (z + h) j := by
  rw [slopeJet,evalJet_linJet]
  simp [slope,coord]

theorem evalJet_graphJet {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (z h : Input d) (j : Fin d) :
    evalJet (graphJet hn z j) h = graph (d := d) (slope d (z + h)) j := by
  rw [graph_eq (by omega)]
  unfold graphJet
  split_ifs with hj
  · rw [evalJet_slopeJet]
    have hne : j ≠ ⟨d - 1,by omega⟩ := fun h' => by
      have := congrArg Fin.val h'; dsimp only at this; omega
    simp [horizontal_apply,vertical,axis,coord,hj,hne]
  · rw [evalJet_const]
    have hje : j = ⟨d - 1,by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hje]
    simp [horizontal_apply,vertical,axis,coord]

theorem evalJet_quadSlopeJet_same {d n : ℕ} (hn : 1 ≤ n) (z : Input d) :
    same n (evalJet (quadSlopeJet hn z)) (fun h => 1 + ‖slope d (z + h)‖ ^ 2) := by
  have heq : evalJet (quadSlopeJet hn z) =
      fun h => 1 + ∑ j : Fin (d - 1), evalJet (mulJet (slopeJet hn z j) (slopeJet hn z j)) h := by
    funext h
    unfold evalJet quadSlopeJet
    simp_rw [add_mul,Finset.sum_add_distrib]
    congr 1
    · exact evalJet_const 1 h
    · simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
  rw [heq]
  have hnorm : (fun h : Input d => 1 + ‖slope d (z + h)‖ ^ 2) =
      fun h => 1 + ∑ j : Fin (d - 1), (evalJet (slopeJet hn z j) h) ^ 2 := by
    funext h
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalJet_slopeJet,Real.norm_eq_abs,sq_abs]
  rw [hnorm]
  have hsum : ∀ s : Finset (Fin (d - 1)),
      Match n (fun h => ∑ j ∈ s, evalJet (mulJet (slopeJet hn z j) (slopeJet hn z j)) h)
        (fun h => ∑ j ∈ s, (evalJet (slopeJet hn z j) h) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using Match.refl (j := n) (f := fun _ : Input d => (0 : ℝ)) contDiffAt_const
    | @insert a s ha ih =>
      have ht : Match n (evalJet (mulJet (slopeJet hn z a) (slopeJet hn z a)))
          (fun h => (evalJet (slopeJet hn z a) h) ^ 2) :=
        ⟨(evalJet_smooth _).contDiffAt,((evalJet_smooth _).pow 2).contDiffAt,
          by simpa [sq] using evalJet_mul_same (slopeJet hn z a) (slopeJet hn z a)⟩
      have hadd := ht.add ih
      have h1 : (fun h => ∑ j ∈ insert a s, evalJet (mulJet (slopeJet hn z j) (slopeJet hn z j)) h) =
          fun h => evalJet (mulJet (slopeJet hn z a) (slopeJet hn z a)) h +
            ∑ j ∈ s, evalJet (mulJet (slopeJet hn z j) (slopeJet hn z j)) h :=
        funext fun h => Finset.sum_insert ha
      have h2 : (fun h => ∑ j ∈ insert a s, (evalJet (slopeJet hn z j) h) ^ 2) =
          fun h => (evalJet (slopeJet hn z a) h) ^ 2 +
            ∑ j ∈ s, (evalJet (slopeJet hn z j) h) ^ 2 :=
        funext fun h => Finset.sum_insert ha
      rwa [h1,h2]
  exact ((Match.refl (f := fun _ : Input d => (1 : ℝ)) contDiffAt_const).add (hsum Finset.univ)).eqs

/-! ## Semialgebraic jet system `BoxPred` -/

def BoxPred {d q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (U : ℝ) (v : BoxIdx d q n → ℝ) : Prop :=
  (∑ j : Fin d, (position d (vz v) j) ^ 2 ≤ U ^ 2) ∧
  (∑ j : Fin (d - 1), (slope d (vz v) j) ^ 2 ≤ 4 * (d : ℝ)) ∧
  (0 ≤ vs0 v (zeroMon (dimIn d) n)) ∧
  (∀ α, mulJet (mulJet (vs0 v) (vs0 v)) (quadSlopeJet hn (vz v)) α = constJet 1 α) ∧
  (∀ j : Fin d, ∀ α, vu v 0 j α = mulJet (vs0 v) (graphJet hn (vz v) j) α) ∧
  (∀ i : Fin q,
    (∀ α : Mon d (n + 2),
      -U ≤ (∏ t : Fin d, ((α.1 t).val.factorial : ℝ)) * vr v i α ∧
      (∏ t : Fin d, ((α.1 t).val.factorial : ℝ)) * vr v i α ≤ U) ∧
    (∑ j : Fin d, (vG v i j (zeroMon (dimIn d) n)) ^ 2 = 1) ∧
    (∑ j : Fin d, (vP v i j (zeroMon (dimIn d) n)) ^ 2 ≤ U ^ 2) ∧
    (1 ≤ U * vl v i (zeroMon (dimIn d) n) ∧ vl v i (zeroMon (dimIn d) n) ≤ U) ∧
    (1 ≤ U ^ 2 * (∑ j : Fin d, vu v i.castSucc j (zeroMon (dimIn d) n) *
      vG v i j (zeroMon (dimIn d) n)) ^ 2) ∧
    (∀ j : Fin d, ∀ α, vP v i j α = prevP hn v i j α + mulJet (vl v i) (vu v i.castSucc j) α) ∧
    (∀ α, compJet (vr v i) (shiftP (vP v i)) α = 0) ∧
    (∀ j : Fin d, ∀ α, vG v i j α = compJet (derivJet j (vr v i)) (shiftP (vP v i)) α) ∧
    (∀ α, mulJet (vW v i) (fun β => ∑ j : Fin d, mulJet (vG v i j) (vG v i j) β) α = constJet 1 α) ∧
    (∀ j : Fin d, ∀ α, vu v i.succ j α = vu v i.castSucc j α -
      2 * mulJet (mulJet (vW v i)
        (fun β => ∑ t : Fin d, mulJet (vu v i.castSucc t) (vG v i t) β)) (vG v i j) α)) ∧
  (∀ α, vcl v α = ∑ j : Fin d,
    mulJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)) (vu v (Fin.last q) j) α) ∧
  (1 ≤ U * vcl v (zeroMon (dimIn d) n)) ∧
  (∀ j : Fin d, ∀ α, vdef1 v j α = vu v (Fin.last q) j α - vu v 0 j α) ∧
  (∀ j : Fin d, ∀ α, vdef2 v j α =
    vP v ⟨0,hq⟩ j α - vP v ⟨q - 1,by omega⟩ j α - mulJet (vcl v) (vu v (Fin.last q) j) α)

theorem boxPred_mono {d q n : ℕ} {hq : 1 ≤ q} {hn : 1 ≤ n} {U₁ U₂ : ℝ} {v : BoxIdx d q n → ℝ}
    (hU₁ : 0 < U₁) (hle : U₁ ≤ U₂) (h : BoxPred hq hn U₁ v) : BoxPred hq hn U₂ v := by
  have hU₂ : 0 < U₂ := lt_of_lt_of_le hU₁ hle
  have hsq : U₁ ^ 2 ≤ U₂ ^ 2 := by nlinarith
  obtain ⟨hpos,hsl,hs0p,hs0eq,hu0,hstep,hcl,hcllo,hd1,hd2⟩ := h
  refine ⟨hpos.trans hsq,hsl,hs0p,hs0eq,hu0,fun i => ?_,hcl,?_,hd1,hd2⟩
  · obtain ⟨hbr,hgn,hPn,⟨hll,hlu⟩,htr,hPeq,hreq,hGeq,hWeq,hueq⟩ := hstep i
    have hlpos : 0 < vl v i (zeroMon (dimIn d) n) := by nlinarith
    refine ⟨fun α => ⟨by linarith [(hbr α).1],by linarith [(hbr α).2]⟩,
      hgn,hPn.trans hsq,⟨by nlinarith,hlu.trans hle⟩,
      by nlinarith [hsq,sq_nonneg (∑ j : Fin d, vu v i.castSucc j (zeroMon (dimIn d) n) * vG v i j (zeroMon (dimIn d) n))],
      hPeq,hreq,hGeq,hWeq,hueq⟩
  · have hclpos : 0 < vcl v (zeroMon (dimIn d) n) := by nlinarith
    nlinarith

/-! ## Finite grid index and maximal defect derivative `defectMax` -/

abbrev GridVec (d n : ℕ) :=
  {a : Fin (dimIn d) → Fin (n + 1) //
    (∃ t : Fin (dimIn d), (a t).val ≠ 0) ∧
    ∀ h : d - 1 < dimIn d, (a ⟨d - 1,h⟩).val = 0}

def gridToInput {d n : ℕ} (a : GridVec d n) : Input d :=
  WithLp.toLp 2 fun t => ((a.1 t).val : ℝ)

theorem gridToInput_grid {d n : ℕ} (hd : 2 ≤ d) (a : GridVec d n) :
    grid d n (gridToInput a) := by
  refine ⟨?_,?_,?_⟩
  · intro h0
    obtain ⟨t,ht⟩ := a.2.1
    have hct := congrArg (fun x : Input d => x t) h0
    simp only [gridToInput,PiLp.toLp_apply,PiLp.zero_apply,Nat.cast_eq_zero] at hct
    exact ht hct
  · have hlt : d - 1 < dimIn d := by dsimp only [dimIn]; omega
    simp [gridToInput,coord,hlt,a.2.2 hlt]
  · intro i
    exact ⟨(a.1 i).val,Nat.lt_succ_iff.mp (a.1 i).isLt,rfl⟩

theorem grid_exists_vec {d n : ℕ} {v : Input d} (hv : grid d n v) :
    ∃ a : GridVec d n, gridToInput a = v := by
  obtain ⟨hne,hcoord,hnat⟩ := hv
  choose f hf_le hf_eq using hnat
  have hex : ∃ t : Fin (dimIn d), f t ≠ 0 := by
    by_contra! h0
    apply hne
    ext t
    rw [hf_eq t,h0 t,Nat.cast_zero]; rfl
  have hd1 : ∀ h : d - 1 < dimIn d, f ⟨d - 1,h⟩ = 0 := by
    intro h
    have hc : v ⟨d - 1,h⟩ = 0 := by simpa [coord,h] using hcoord
    rw [hf_eq ⟨d - 1,h⟩,Nat.cast_eq_zero] at hc
    exact hc
  refine ⟨⟨fun t => ⟨f t,Nat.lt_succ_of_le (hf_le t)⟩,hex,hd1⟩,?_⟩
  ext t
  exact (hf_eq t).symm

abbrev GridIdx (d n : ℕ) := Fin (n + 1) × GridVec d n × Fin d × Bool

theorem gridIdx_nonempty {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (Finset.univ : Finset (GridIdx d n)).Nonempty := by
  obtain ⟨v,hv⟩ := grid_nonempty hd hn
  obtain ⟨a,_⟩ := grid_exists_vec hv
  exact ⟨(⟨0,Nat.succ_pos n⟩,a,⟨0,by omega⟩,false),Finset.mem_univ _⟩

def defectEntry {d q n : ℕ} (v : BoxIdx d q n → ℝ) (idx : GridIdx d n) : ℝ :=
  let r := idx.1.val
  let w : Input d := ‖gridToInput idx.2.1‖⁻¹ • gridToInput idx.2.1
  let i := idx.2.2.1
  let c := if idx.2.2.2 then vdef2 v i else vdef1 v i
  (r.factorial : ℝ) * ∑ α : Mon (dimIn d) n,
    if deg α = r then c α * monFun (fun t => (α.1 t).val) w else 0

def defectMax {d q n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (v : BoxIdx d q n → ℝ) : ℝ :=
  (Finset.univ : Finset (GridIdx d n)).sup' (gridIdx_nonempty hd hn) fun idx => |defectEntry v idx|

theorem defectMax_eq_iff {d q n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (v : BoxIdx d q n → ℝ) (y : ℝ) :
    y = defectMax hd hn v ↔
      (∀ idx : GridIdx d n, -y ≤ defectEntry v idx ∧ defectEntry v idx ≤ y) ∧
      (∃ idx : GridIdx d n, defectEntry v idx = y ∨ -defectEntry v idx = y) := by
  constructor
  · rintro rfl
    refine ⟨fun idx => ?_,?_⟩
    · have hle : |defectEntry v idx| ≤ defectMax hd hn v :=
        Finset.le_sup' (f := fun j => |defectEntry v j|) (Finset.mem_univ idx)
      exact abs_le.mp hle
    · obtain ⟨idx,_,hmax⟩ :=
        Finset.exists_mem_eq_sup' (gridIdx_nonempty hd hn) (fun j => |defectEntry v j|)
      refine ⟨idx,?_⟩
      rcases le_or_gt 0 (defectEntry v idx) with hnn | hneg
      · left; rw [abs_of_nonneg hnn] at hmax; exact hmax.symm
      · right; rw [abs_of_neg hneg] at hmax; exact hmax.symm
  · rintro ⟨hall,⟨idx₀,hidx₀⟩⟩
    apply le_antisymm
    · have h1 : y = |defectEntry v idx₀| := by
        have hle : |defectEntry v idx₀| ≤ y := abs_le.mpr (hall idx₀)
        rcases hidx₀ with he | he
        · rw [he] at hle ⊢; exact (abs_of_nonneg (by linarith [abs_nonneg y])).symm
        · have hy : 0 ≤ y := le_trans (abs_nonneg _) hle
          rw [show defectEntry v idx₀ = -y by linarith,abs_neg,abs_of_nonneg hy]
      rw [h1]
      exact Finset.le_sup' (f := fun j => |defectEntry v j|) (Finset.mem_univ idx₀)
    · exact Finset.sup'_le _ _ fun idx _ => abs_le.mpr (hall idx)

/-! ## Polynomiality, semialgebraicity, and closedness of `BoxPred` -/

section

variable {d q n : ℕ}

private theorem isPolyFun_linJet {ι : Type} {m k : ℕ} (hk : 1 ≤ k)
    {c : (ι → ℝ) → ℝ} (hc : IsPolyFun c) (t : Fin m) (α : Mon m k) :
    IsPolyFun (fun x => linJet hk (c x) t α) := by
  unfold linJet
  split_ifs
  · exact hc
  · exact isPolyFun_const 1
  · exact isPolyFun_const 0

private theorem isPolyFun_posJet {ι : Type} (hn : 1 ≤ n)
    {z : (ι → ℝ) → Input d} (hz : ∀ t, IsPolyFun (fun x => z x t))
    (j : Fin d) (α : Mon (dimIn d) n) :
    IsPolyFun (fun x => posJet hn (z x) j α) :=
  isPolyFun_linJet hn (hz ⟨j.val,by omega⟩) _ α

private theorem isPolyFun_slopeJet {ι : Type} (hn : 1 ≤ n)
    {z : (ι → ℝ) → Input d} (hz : ∀ t, IsPolyFun (fun x => z x t))
    (j : Fin (d - 1)) (α : Mon (dimIn d) n) :
    IsPolyFun (fun x => slopeJet hn (z x) j α) :=
  isPolyFun_linJet hn (hz ⟨d + j.val,by omega⟩) _ α

private theorem isPolyFun_quadSlopeJet {ι : Type} (hn : 1 ≤ n)
    {z : (ι → ℝ) → Input d} (hz : ∀ t, IsPolyFun (fun x => z x t))
    (α : Mon (dimIn d) n) :
    IsPolyFun (fun x => quadSlopeJet hn (z x) α) := by
  unfold quadSlopeJet
  refine isPolyFun_add (isPolyFun_constJet (isPolyFun_const 1) α) ?_
  apply isPolyFun_sum; intro j _
  exact isPolyFun_mulJet (isPolyFun_slopeJet hn hz j) (isPolyFun_slopeJet hn hz j) α

private theorem isPolyFun_graphJet {ι : Type} (hn : 1 ≤ n)
    {z : (ι → ℝ) → Input d} (hz : ∀ t, IsPolyFun (fun x => z x t))
    (j : Fin d) (α : Mon (dimIn d) n) :
    IsPolyFun (fun x => graphJet hn (z x) j α) := by
  unfold graphJet
  split_ifs with h
  · exact isPolyFun_slopeJet hn hz ⟨j.val,h⟩ α
  · exact isPolyFun_constJet (isPolyFun_const 1) α

private theorem isPolyFun_shiftP {ι : Type} {m k : ℕ}
    {P : (ι → ℝ) → Fin d → Mon m k → ℝ} (hP : ∀ j α, IsPolyFun (fun x => P x j α))
    (j : Fin d) (α : Mon m k) : IsPolyFun (fun x => shiftP (P x) j α) :=
  isPolyFun_subJet (hP j) (isPolyFun_constJet (hP j (zeroMon m k))) α

private theorem isPolyFun_defectEntry {ι : Type}
    {v : (ι → ℝ) → BoxIdx d q n → ℝ} (hv : ∀ idx, IsPolyFun (fun x => v x idx))
    (idx : GridIdx d n) : IsPolyFun (fun x => defectEntry (v x) idx) := by
  unfold defectEntry
  refine isPolyFun_mul (isPolyFun_const _) (isPolyFun_sum Finset.univ _ fun α _ => ?_)
  by_cases hd : deg α = idx.1.val
  · simp only [hd,↓reduceIte]
    refine isPolyFun_mul ?_ (isPolyFun_const _)
    cases idx.2.2.2
    · exact hv _
    · exact hv _
  · simp only [hd,↓reduceIte]
    exact isPolyFun_const 0

theorem defectMax_continuous (hd : 2 ≤ d) (hn : 1 ≤ n) :
    Continuous (defectMax (q := q) hd hn) := by
  unfold defectMax
  have haux : ∀ (s : Finset (GridIdx d n)) (hs : s.Nonempty),
      Continuous fun v : BoxIdx d q n → ℝ => s.sup' hs fun idx => |defectEntry v idx| := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa using (isPolyFun_continuous (isPolyFun_defectEntry (fun idx => isPolyFun_proj idx) a)).abs
    | cons a s ha hs' ih =>
      have heq : (fun v : BoxIdx d q n → ℝ => (s.cons a ha).sup' (Finset.cons_nonempty ha) fun idx => |defectEntry v idx|) =
          fun v => max |defectEntry v a| (s.sup' hs' fun idx => |defectEntry v idx|) := by
        funext v; exact Finset.sup'_cons (H := hs') (fun idx => |defectEntry v idx|)
      rw [heq]
      exact (isPolyFun_continuous (isPolyFun_defectEntry (fun idx => isPolyFun_proj idx) a)).abs.max ih
  exact haux Finset.univ (gridIdx_nonempty hd hn)

theorem boxPred_isClosed (hq : 1 ≤ q) (hn : 1 ≤ n) (U : ℝ) :
    IsClosed {v : BoxIdx d q n → ℝ | BoxPred hq hn U v} := by
  have hp : ∀ idx : BoxIdx d q n, IsPolyFun (fun v : BoxIdx d q n → ℝ => v idx) := isPolyFun_proj
  have hz : ∀ t : Fin (dimIn d), IsPolyFun (fun v : BoxIdx d q n → ℝ => vz v t) := fun t => hp _
  have hc_le : ∀ {f g : (BoxIdx d q n → ℝ) → ℝ}, IsPolyFun f → IsPolyFun g →
      IsClosed {v | f v ≤ g v} := fun hf hg =>
    isClosed_le (isPolyFun_continuous hf) (isPolyFun_continuous hg)
  have hc_eq : ∀ {f g : (BoxIdx d q n → ℝ) → ℝ}, IsPolyFun f → IsPolyFun g →
      IsClosed {v | f v = g v} := fun hf hg =>
    isClosed_eq (isPolyFun_continuous hf) (isPolyFun_continuous hg)
  have hc_and : ∀ {P Q : (BoxIdx d q n → ℝ) → Prop},
      IsClosed {v | P v} → IsClosed {v | Q v} → IsClosed {v | P v ∧ Q v} := fun h1 h2 => by
    rw [Set.ofPred_and]; exact h1.inter h2
  have hc_all : ∀ {α : Type} {P : α → (BoxIdx d q n → ℝ) → Prop},
      (∀ a, IsClosed {v | P a v}) → IsClosed {v | ∀ a, P a v} := fun h => by
    rw [Set.ofPred_forall]; exact isClosed_iInter h
  have hpos_p : ∀ j : Fin d, IsPolyFun (fun v : BoxIdx d q n → ℝ => position d (vz v) j) := fun j => by
    have heq : (fun v : BoxIdx d q n → ℝ => position d (vz v) j) = fun v => vz v ⟨j.val,by omega⟩ := by
      funext v; simp [position,coord,show j.val < dimIn d by dsimp only [dimIn]; omega]
    rw [heq]; exact hz _
  have hsl_p : ∀ j : Fin (d - 1), IsPolyFun (fun v : BoxIdx d q n → ℝ => slope d (vz v) j) := fun j => by
    have heq : (fun v : BoxIdx d q n → ℝ => slope d (vz v) j) = fun v => vz v ⟨d + j.val,by omega⟩ := by
      funext v; simp [slope,coord]
    rw [heq]; exact hz _
  have hprev_p : ∀ i j α, IsPolyFun (fun v : BoxIdx d q n → ℝ => prevP hn v i j α) := fun i j α => by
    unfold prevP; split_ifs
    · exact isPolyFun_posJet hn hz j α
    · exact hp _
  unfold BoxPred
  refine hc_and (hc_le (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_pow (hpos_p j) 2) (isPolyFun_const _)) ?_
  refine hc_and (hc_le (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_pow (hsl_p j) 2) (isPolyFun_const _)) ?_
  refine hc_and (hc_le (isPolyFun_const 0) (hp _)) ?_
  refine hc_and (hc_all fun α => hc_eq
    (isPolyFun_mulJet (isPolyFun_mulJet (fun _ => hp _) (fun _ => hp _)) (isPolyFun_quadSlopeJet hn hz) α)
    (isPolyFun_const _)) ?_
  refine hc_and (hc_all fun j => hc_all fun α => hc_eq (hp _)
    (isPolyFun_mulJet (fun _ => hp _) (isPolyFun_graphJet hn hz j) α)) ?_
  refine hc_and (hc_all fun i => ?_) ?_
  · refine hc_and (hc_all fun α => hc_and
      (hc_le (isPolyFun_const (-U)) (isPolyFun_mul (isPolyFun_const _) (hp _)))
      (hc_le (isPolyFun_mul (isPolyFun_const _) (hp _)) (isPolyFun_const U))) ?_
    refine hc_and (hc_eq (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_pow (hp _) 2) (isPolyFun_const 1)) ?_
    refine hc_and (hc_le (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_pow (hp _) 2) (isPolyFun_const _)) ?_
    refine hc_and (hc_and (hc_le (isPolyFun_const 1) (isPolyFun_mul (isPolyFun_const U) (hp _)))
      (hc_le (hp _) (isPolyFun_const U))) ?_
    refine hc_and (hc_le (isPolyFun_const 1) (isPolyFun_mul (isPolyFun_const (U ^ 2))
      (isPolyFun_pow (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_mul (hp _) (hp _)) 2))) ?_
    refine hc_and (hc_all fun j => hc_all fun α => hc_eq (hp _)
      (isPolyFun_add (hprev_p i j α) (isPolyFun_mulJet (fun _ => hp _) (fun _ => hp _) α))) ?_
    refine hc_and (hc_all fun α => hc_eq
      (isPolyFun_compJet (fun _ => hp _) (isPolyFun_shiftP (fun _ _ => hp _)) α)
      (isPolyFun_const 0)) ?_
    refine hc_and (hc_all fun j => hc_all fun α => hc_eq (hp _)
      (isPolyFun_compJet (isPolyFun_derivJet j fun _ => hp _) (isPolyFun_shiftP (fun _ _ => hp _)) α)) ?_
    refine hc_and (hc_all fun α => hc_eq
      (isPolyFun_mulJet (fun _ => hp _)
        (fun β => isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_mulJet (fun _ => hp _) (fun _ => hp _) β) α)
      (isPolyFun_const _)) ?_
    exact hc_all fun j => hc_all fun α => hc_eq (hp _)
      (isPolyFun_sub (hp _) (isPolyFun_mul (isPolyFun_const 2)
        (isPolyFun_mulJet
          (isPolyFun_mulJet (fun _ => hp _)
            (fun β => isPolyFun_sum Finset.univ _ fun t _ => isPolyFun_mulJet (fun _ => hp _) (fun _ => hp _) β))
          (fun _ => hp _) α)))
  · refine hc_and (hc_all fun α => hc_eq (hp _)
      (isPolyFun_sum Finset.univ _ fun j _ =>
        isPolyFun_mulJet (isPolyFun_subJet (fun _ => hp _) (fun _ => hp _)) (fun _ => hp _) α)) ?_
    refine hc_and (hc_le (isPolyFun_const 1) (isPolyFun_mul (isPolyFun_const U) (hp _))) ?_
    refine hc_and (hc_all fun j => hc_all fun α => hc_eq (hp _) (isPolyFun_sub (hp _) (hp _))) ?_
    exact hc_all fun j => hc_all fun α => hc_eq (hp _)
      (isPolyFun_sub (isPolyFun_sub (hp _) (hp _)) (isPolyFun_mulJet (fun _ => hp _) (fun _ => hp _) α))

/-- The 2D set `{(U, y) | U₀ ≤ U ∧ ∃ v, BoxPred U v ∧ y = defectMax v}` is semialgebraic! -/
theorem boxPred_semialg (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n) (U₀ : ℝ) :
    IsSemialg {p : Fin 2 → ℝ | U₀ ≤ p 0 ∧ ∃ v : BoxIdx d q n → ℝ,
      BoxPred hq hn (p 0) v ∧ p 1 = defectMax hd hn v} := by
  let S : Set ((Fin 2 ⊕ BoxIdx d q n) → ℝ) :=
    {x | U₀ ≤ x (Sum.inl 0) ∧ BoxPred hq hn (x (Sum.inl 0)) (x ∘ Sum.inr) ∧
      x (Sum.inl 1) = defectMax hd hn (x ∘ Sum.inr)}
  have hS : IsSemialgOn S := by
    let pU : ((Fin 2 ⊕ BoxIdx d q n) → ℝ) → ℝ := fun x => x (Sum.inl 0)
    let py : ((Fin 2 ⊕ BoxIdx d q n) → ℝ) → ℝ := fun x => x (Sum.inl 1)
    have hU : IsPolyFun pU := isPolyFun_proj (Sum.inl 0)
    have hy : IsPolyFun py := isPolyFun_proj (Sum.inl 1)
    have hv : ∀ idx : BoxIdx d q n, IsPolyFun (fun x : (Fin 2 ⊕ BoxIdx d q n) → ℝ => (x ∘ Sum.inr) idx) :=
      fun idx => isPolyFun_proj (Sum.inr idx)
    have hz : ∀ t : Fin (dimIn d), IsPolyFun (fun x : (Fin 2 ⊕ BoxIdx d q n) → ℝ => vz (x ∘ Sum.inr) t) :=
      fun t => hv _
    have hs_and : ∀ {P Q : ((Fin 2 ⊕ BoxIdx d q n) → ℝ) → Prop},
        IsSemialgOn {x | P x} → IsSemialgOn {x | Q x} → IsSemialgOn {x | P x ∧ Q x} := fun h1 h2 => by
      rw [Set.ofPred_and]; exact isSemialgOn_inter h1 h2
    have hs_all : ∀ {α : Type} [Fintype α] {P : α → ((Fin 2 ⊕ BoxIdx d q n) → ℝ) → Prop},
        (∀ a, IsSemialgOn {x | P a x}) → IsSemialgOn {x | ∀ a, P a x} := fun h => by
      rw [Set.ofPred_forall]; exact isSemialgOn_iInter_fin h
    have hpos_p : ∀ j : Fin d, IsPolyFun (fun x : (Fin 2 ⊕ BoxIdx d q n) → ℝ => position d (vz (x ∘ Sum.inr)) j) := fun j => by
      have heq : (fun x : (Fin 2 ⊕ BoxIdx d q n) → ℝ => position d (vz (x ∘ Sum.inr)) j) =
          fun x => vz (x ∘ Sum.inr) ⟨j.val,by omega⟩ := by
        funext x; simp [position,coord,show j.val < dimIn d by dsimp only [dimIn]; omega]
      rw [heq]; exact hz _
    have hsl_p : ∀ j : Fin (d - 1), IsPolyFun (fun x : (Fin 2 ⊕ BoxIdx d q n) → ℝ => slope d (vz (x ∘ Sum.inr)) j) := fun j => by
      have heq : (fun x : (Fin 2 ⊕ BoxIdx d q n) → ℝ => slope d (vz (x ∘ Sum.inr)) j) =
          fun x => vz (x ∘ Sum.inr) ⟨d + j.val,by omega⟩ := by
        funext x; simp [slope,coord]
      rw [heq]; exact hz _
    have hprev_p : ∀ i j α, IsPolyFun (fun x : (Fin 2 ⊕ BoxIdx d q n) → ℝ => prevP hn (x ∘ Sum.inr) i j α) := fun i j α => by
      unfold prevP; split_ifs
      · exact isPolyFun_posJet hn hz j α
      · exact hv _
    have hbox : IsSemialgOn {x : (Fin 2 ⊕ BoxIdx d q n) → ℝ | BoxPred hq hn (pU x) (x ∘ Sum.inr)} := by
      unfold BoxPred
      refine hs_and
        (isSemialgOn_le (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_pow (hpos_p j) 2) (isPolyFun_pow hU 2)) ?_
      refine hs_and
        (isSemialgOn_le (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_pow (hsl_p j) 2) (isPolyFun_const _)) ?_
      refine hs_and (isSemialgOn_le (isPolyFun_const 0) (hv _)) ?_
      refine hs_and (hs_all fun α => isSemialgOn_eq
        (isPolyFun_mulJet (isPolyFun_mulJet (fun _ => hv _) (fun _ => hv _)) (isPolyFun_quadSlopeJet hn hz) α)
        (isPolyFun_const _)) ?_
      refine hs_and (hs_all fun j => hs_all fun α => isSemialgOn_eq (hv _)
        (isPolyFun_mulJet (fun _ => hv _) (isPolyFun_graphJet hn hz j) α)) ?_
      refine hs_and (hs_all fun i => ?_) ?_
      · refine hs_and (hs_all fun α => hs_and
          (isSemialgOn_le (isPolyFun_neg hU) (isPolyFun_mul (isPolyFun_const _) (hv _)))
          (isSemialgOn_le (isPolyFun_mul (isPolyFun_const _) (hv _)) hU)) ?_
        refine hs_and
          (isSemialgOn_eq (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_pow (hv _) 2) (isPolyFun_const 1)) ?_
        refine hs_and
          (isSemialgOn_le (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_pow (hv _) 2) (isPolyFun_pow hU 2)) ?_
        refine hs_and (hs_and
          (isSemialgOn_le (isPolyFun_const 1) (isPolyFun_mul hU (hv _)))
          (isSemialgOn_le (hv _) hU)) ?_
        refine hs_and (isSemialgOn_le (isPolyFun_const 1) (isPolyFun_mul (isPolyFun_pow hU 2)
          (isPolyFun_pow (isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_mul (hv _) (hv _)) 2))) ?_
        refine hs_and (hs_all fun j => hs_all fun α => isSemialgOn_eq (hv _)
          (isPolyFun_add (hprev_p i j α) (isPolyFun_mulJet (fun _ => hv _) (fun _ => hv _) α))) ?_
        refine hs_and (hs_all fun α => isSemialgOn_eq
          (isPolyFun_compJet (fun _ => hv _) (isPolyFun_shiftP (fun _ _ => hv _)) α)
          (isPolyFun_const 0)) ?_
        refine hs_and (hs_all fun j => hs_all fun α => isSemialgOn_eq (hv _)
          (isPolyFun_compJet (isPolyFun_derivJet j fun _ => hv _) (isPolyFun_shiftP (fun _ _ => hv _)) α)) ?_
        refine hs_and (hs_all fun α => isSemialgOn_eq
          (isPolyFun_mulJet (fun _ => hv _)
            (fun β => isPolyFun_sum Finset.univ _ fun j _ => isPolyFun_mulJet (fun _ => hv _) (fun _ => hv _) β) α)
          (isPolyFun_const _)) ?_
        exact hs_all fun j => hs_all fun α => isSemialgOn_eq (hv _)
          (isPolyFun_sub (hv _) (isPolyFun_mul (isPolyFun_const 2)
            (isPolyFun_mulJet
              (isPolyFun_mulJet (fun _ => hv _)
                (fun β => isPolyFun_sum Finset.univ _ fun t _ => isPolyFun_mulJet (fun _ => hv _) (fun _ => hv _) β))
              (fun _ => hv _) α)))
      · refine hs_and (hs_all fun α => isSemialgOn_eq (hv _)
          (isPolyFun_sum Finset.univ _ fun j _ =>
            isPolyFun_mulJet (isPolyFun_subJet (fun _ => hv _) (fun _ => hv _)) (fun _ => hv _) α)) ?_
        refine hs_and (isSemialgOn_le (isPolyFun_const 1) (isPolyFun_mul hU (hv _))) ?_
        refine hs_and (hs_all fun j => hs_all fun α =>
          isSemialgOn_eq (hv _) (isPolyFun_sub (hv _) (hv _))) ?_
        exact hs_all fun j => hs_all fun α => isSemialgOn_eq (hv _)
          (isPolyFun_sub (isPolyFun_sub (hv _) (hv _)) (isPolyFun_mulJet (fun _ => hv _) (fun _ => hv _) α))
    have hmax1 : IsSemialgOn {x : (Fin 2 ⊕ BoxIdx d q n) → ℝ |
        ∀ idx : GridIdx d n, -py x ≤ defectEntry (x ∘ Sum.inr) idx ∧ defectEntry (x ∘ Sum.inr) idx ≤ py x} :=
      isSemialgOn_congr (fun x => by simp)
        (isSemialgOn_iInter_fin fun idx =>
          isSemialgOn_inter
            (isSemialgOn_le (isPolyFun_neg hy) (isPolyFun_defectEntry hv idx))
            (isSemialgOn_le (isPolyFun_defectEntry hv idx) hy))
    have hmax2 : IsSemialgOn {x : (Fin 2 ⊕ BoxIdx d q n) → ℝ |
        ∃ idx : GridIdx d n, defectEntry (x ∘ Sum.inr) idx = py x ∨ -defectEntry (x ∘ Sum.inr) idx = py x} :=
      isSemialgOn_congr (fun x => by simp)
        (isSemialgOn_iUnion_fin fun idx =>
          isSemialgOn_union
            (isSemialgOn_eq (isPolyFun_defectEntry hv idx) hy)
            (isSemialgOn_eq (isPolyFun_neg (isPolyFun_defectEntry hv idx)) hy))
    have hmax : IsSemialgOn {x : (Fin 2 ⊕ BoxIdx d q n) → ℝ |
        py x = defectMax hd hn (x ∘ Sum.inr)} :=
      isSemialgOn_congr (fun x => (defectMax_eq_iff hd hn (x ∘ Sum.inr) (py x)).symm)
        (isSemialgOn_inter hmax1 hmax2)
    exact hs_and (isSemialgOn_le (isPolyFun_const U₀) hU) (hs_and hbox hmax)
  refine isSemialg_congr (fun p => ?_) (isSemialgOn_proj_fin2 hS)
  simp only [S,mem_ofPred_eq]
  constructor
  · rintro ⟨v,h1,h2,h3⟩
    have hc : Sum.elim p v ∘ Sum.inr = v := funext fun _ => rfl
    rw [hc] at h2 h3
    exact ⟨h1,v,h2,h3⟩
  · rintro ⟨h1,v,h2,h3⟩
    refine ⟨v,h1,?_⟩
    have hc : Sum.elim p v ∘ Sum.inr = v := funext fun _ => rfl
    rw [hc]
    exact ⟨h2,h3⟩

end

/-! ## Forward encoding: from a `Branch d` in `box T q n U` to `BoxPred U v` -/

theorem defect_iteratedFDeriv_coord {d q : ℕ} {T : Branch d}
    (hdef : ContDiffAt ℝ ∞ (T.defect q) T.z) (r : ℕ) (w : Input d) (i : Fin d) :
    (iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => w)).1 i =
      iteratedFDeriv ℝ r (fun h => (T.defect q (T.z + h)).1 i) 0 (fun _ => w) ∧
    (iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => w)).2 i =
      iteratedFDeriv ℝ r (fun h => (T.defect q (T.z + h)).2 i) 0 (fun _ => w) := by
  let L1 : Phase d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ (V d) (V d))
  let L2 : Phase d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ (V d) (V d))
  have h1 : iteratedFDeriv ℝ r (fun h => L1 (T.defect q (T.z + h))) 0 =
      iteratedFDeriv ℝ r (L1 ∘ T.defect q) T.z := by
    change iteratedFDeriv ℝ r (fun h => (L1 ∘ T.defect q) (T.z + h)) 0 = _
    rw [iteratedFDeriv_comp_add_left,add_zero]
  have h2 : iteratedFDeriv ℝ r (fun h => L2 (T.defect q (T.z + h))) 0 =
      iteratedFDeriv ℝ r (L2 ∘ T.defect q) T.z := by
    change iteratedFDeriv ℝ r (fun h => (L2 ∘ T.defect q) (T.z + h)) 0 = _
    rw [iteratedFDeriv_comp_add_left,add_zero]
  have hc1 := L1.iteratedFDeriv_comp_left (hdef.of_le (m := (r : ℕ)) (by simp)) le_rfl
  have hc2 := L2.iteratedFDeriv_comp_left (hdef.of_le (m := (r : ℕ)) (by simp)) le_rfl
  refine ⟨?_,?_⟩
  · change L1 (iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => w)) =
      iteratedFDeriv ℝ r (fun h => L1 (T.defect q (T.z + h))) 0 (fun _ => w)
    rw [h1,hc1]; rfl
  · change L2 (iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => w)) =
      iteratedFDeriv ℝ r (fun h => L2 (T.defect q (T.z + h))) 0 (fun _ => w)
    rw [h2,hc2]; rfl

private theorem shift_smooth {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Input d → F} {z : Input d} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun h => f (z + h)) 0 := by
  have h0 : ContDiffAt ℝ ∞ f (z + 0) := by simpa using hf
  exact h0.comp 0 (contDiffAt_const.add contDiffAt_id)

private theorem norm_sq_sum {k : ℕ} (x : V k) :
    ∑ j : Fin k, (x j) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs,sq_abs]

private theorem inner_eq_sum {k : ℕ} (x y : V k) :
    ⟪x, y⟫ = ∑ j : Fin k, x j * y j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem match_sum_jet {d n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → Mon (dimIn d) n → ℝ) (f : ι → Input d → ℝ)
    (hm : ∀ t ∈ s, Match n (evalJet (a t)) (f t)) :
    Match n (evalJet fun α => ∑ t ∈ s, a t α) (fun h => ∑ t ∈ s, f t h) := by
  have heval : evalJet (fun α => ∑ t ∈ s, a t α) = fun h => ∑ t ∈ s, evalJet (a t) h := by
    funext h; unfold evalJet; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [heval]
  have haux : ∀ u : Finset ι, (∀ t ∈ u, Match n (evalJet (a t)) (f t)) →
      Match n (fun h => ∑ t ∈ u, evalJet (a t) h) (fun h => ∑ t ∈ u, f t h) := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => intro _; simpa using Match.refl (j := n) (f := fun _ : Input d => (0 : ℝ)) contDiffAt_const
    | @insert x u hx ih =>
      intro hu
      have h1 := (hu x (Finset.mem_insert_self x u)).add (ih fun t ht => hu t (Finset.mem_insert_of_mem ht))
      have ha1 : (fun h => ∑ t ∈ insert x u, evalJet (a t) h) = fun h => evalJet (a x) h + ∑ t ∈ u, evalJet (a t) h :=
        funext fun h => Finset.sum_insert hx
      have ha2 : (fun h => ∑ t ∈ insert x u, f t h) = fun h => f x h + ∑ t ∈ u, f t h :=
        funext fun h => Finset.sum_insert hx
      rwa [ha1,ha2]
  exact haux s hm

private theorem match_mul_jet {d n : ℕ} {a b : Mon (dimIn d) n → ℝ} {f g : Input d → ℝ}
    (ha : Match n (evalJet a) f) (hb : Match n (evalJet b) g) :
    Match n (evalJet (mulJet a b)) (fun h => f h * g h) :=
  ⟨(evalJet_smooth _).contDiffAt,ha.right.mul hb.right,
    (evalJet_mul_same a b).trans (ha.smul hb).eqs⟩

private theorem match_vec_jet {d n : ℕ} {a : Fin d → Mon (dimIn d) n → ℝ} {f : Input d → V d}
    (hm : ∀ j : Fin d, Match n (evalJet (a j)) (fun h => f h j)) :
    Match n (fun h => WithLp.toLp 2 fun j => evalJet (a j) h) f := by
  have hL : ContDiff ℝ ∞ (fun g : Fin d → ℝ => (WithLp.toLp 2 g : V d)) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.contDiff
  have hmPi : Match n (fun h j => evalJet (a j) h) (fun h j => f h j) := by
    refine ⟨contDiffAt_pi.mpr fun j => (hm j).left,
      contDiffAt_pi.mpr fun j => (hm j).right,
      funext fun j => (hm j).eqs.1,fun r hr => ?_⟩
    ext v' j
    have hclm := (ContinuousLinearMap.proj (R := ℝ) j).iteratedFDeriv_comp_left
      ((contDiffAt_pi.mpr fun k => (hm k).left).of_le (m := (r : ℕ)) (by simp)) le_rfl
    have hclm' := (ContinuousLinearMap.proj (R := ℝ) j).iteratedFDeriv_comp_left
      ((contDiffAt_pi.mpr fun k => (hm k).right).of_le (m := (r : ℕ)) (by simp)) le_rfl
    have he1 := congrArg (fun D => D v') hclm
    have he2 := congrArg (fun D => D v') hclm'
    exact he1.symm.trans ((congrArg (fun D => D v') ((hm j).eqs.2 r hr)).trans he2)
  have heq : (fun h => WithLp.toLp 2 fun j => f h j) = f := funext fun h => by ext j; rfl
  simpa [heq] using hmPi.map hL.contDiffAt

private theorem taylorJet_zero_val {d n : ℕ} {f : Input d → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    taylorJet n f (zeroMon (dimIn d) n) = f 0 := by
  have h1 := (evalJet_taylorJet (k := n) hf).2.1
  rwa [evalJet_zero] at h1

private theorem boxPred_of_branch_step {d q n : ℕ} (hn : 1 ≤ n)
    {U : ℝ} (hU : 0 < U) {T : Branch d} (hB : box T q n U) (v : BoxIdx d q n → ℝ)
    (hvz : vz v = T.z)
    (i : Fin q)
    (hrc_eq : ∀ x : V d, T.r (i.val + 1) x = evalJet (vr v i) (x - T.P (i.val + 1) T.z))
    (hml : Match n (evalJet (vl v i)) (fun h => T.l i.val (T.z + h)))
    (hmP : ∀ k : Fin q, ∀ j : Fin d, Match n (evalJet (vP v k j)) (fun h => T.P (k.val + 1) (T.z + h) j))
    (hmu : ∀ k : Fin (q + 1), ∀ j : Fin d, Match n (evalJet (vu v k j)) (fun h => T.u k.val (T.z + h) j))
    (hmG : ∀ j : Fin d, Match n (evalJet (vG v i j)) (fun h => gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j))
    (hmW : Match n (evalJet (vW v i)) (fun h => (‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2)⁻¹)) :
    (∀ α : Mon d (n + 2),
      -U ≤ (∏ t : Fin d, ((α.1 t).val.factorial : ℝ)) * vr v i α ∧
      (∏ t : Fin d, ((α.1 t).val.factorial : ℝ)) * vr v i α ≤ U) ∧
    (∑ j : Fin d, (vG v i j (zeroMon (dimIn d) n)) ^ 2 = 1) ∧
    (∑ j : Fin d, (vP v i j (zeroMon (dimIn d) n)) ^ 2 ≤ U ^ 2) ∧
    (1 ≤ U * vl v i (zeroMon (dimIn d) n) ∧ vl v i (zeroMon (dimIn d) n) ≤ U) ∧
    (1 ≤ U ^ 2 * (∑ j : Fin d, vu v i.castSucc j (zeroMon (dimIn d) n) *
      vG v i j (zeroMon (dimIn d) n)) ^ 2) ∧
    (∀ j : Fin d, ∀ α, vP v i j α = prevP hn v i j α + mulJet (vl v i) (vu v i.castSucc j) α) ∧
    (∀ α, compJet (vr v i) (shiftP (vP v i)) α = 0) ∧
    (∀ j : Fin d, ∀ α, vG v i j α = compJet (derivJet j (vr v i)) (shiftP (vP v i)) α) ∧
    (∀ α, mulJet (vW v i) (fun β => ∑ j : Fin d, mulJet (vG v i j) (vG v i j) β) α = constJet 1 α) ∧
    (∀ j : Fin d, ∀ α, vu v i.succ j α = vu v i.castSucc j α -
      2 * mulJet (mulJet (vW v i)
        (fun β => ∑ t : Fin d, mulJet (vu v i.castSucc t) (vG v i t) β)) (vG v i j) α) := by
  have hst := hB.2.2.2 (i.val + 1) ⟨Nat.succ_pos _,i.isLt⟩
  have hri_eq : T.r (i.val + 1) = fun x => evalJet (vr v i) (x - T.P (i.val + 1) T.z) :=
    funext hrc_eq
  have hP0 : ∀ j : Fin d, vP v i j (zeroMon (dimIn d) n) = T.P (i.val + 1) T.z j := fun j => by
    simpa [evalJet_zero] using (hmP i j).eqs.1
  have hl0 : vl v i (zeroMon (dimIn d) n) = T.l i.val T.z := by
    simpa [evalJet_zero] using hml.eqs.1
  have hu0' : ∀ j : Fin d, vu v i.castSucc j (zeroMon (dimIn d) n) = T.u i.val T.z j := fun j => by
    simpa [evalJet_zero] using (hmu i.castSucc j).eqs.1
  have hG0 : ∀ j : Fin d, vG v i j (zeroMon (dimIn d) n) = gradient (T.r (i.val + 1)) (T.P (i.val + 1) T.z) j := fun j => by
    simpa [evalJet_zero] using (hmG j).eqs.1
  have hloc_0 : ∀ᶠ h in 𝓝 (0 : Input d),
      T.r (i.val + 1) (T.P (i.val + 1) (T.z + h)) = 0 ∧
      T.P (i.val + 1) (T.z + h) =
        (if i.val + 1 = 1 then position d (T.z + h) else T.P i.val (T.z + h)) +
          T.l i.val (T.z + h) • T.u i.val (T.z + h) ∧
      T.u (i.val + 1) (T.z + h) =
        T.u i.val (T.z + h) -
          (2 * ⟪T.u i.val (T.z + h), gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))⟫ /
            ‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2) •
          gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) := by
    have hc : ContinuousAt (fun h : Input d => T.z + h) 0 := continuousAt_const.add continuousAt_id
    have hnh := hst.2.2.2.2.2.2.2.2.2.2
    rw [← add_zero T.z] at hnh
    simpa [Nat.add_sub_cancel] using hc.eventually hnh
  have hmShift : ∀ j : Fin d, Match n (evalJet (shiftP (vP v i) j))
      (fun h => T.P (i.val + 1) (T.z + h) j - T.P (i.val + 1) T.z j) := fun j => by
    have heq : evalJet (shiftP (vP v i) j) = fun h => evalJet (vP v i j) h - T.P (i.val + 1) T.z j := by
      funext h; rw [shiftP,evalJet_sub,evalJet_const,hP0 j]
    rw [heq]
    exact (hmP i j).sub (Match.refl contDiffAt_const)
  have hmVec : Match n (fun h => WithLp.toLp 2 fun j => evalJet (shiftP (vP v i) j) h)
      (fun h => T.P (i.val + 1) (T.z + h) - T.P (i.val + 1) T.z) :=
    match_vec_jet hmShift
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro α
    have hb := hst.2.1
    rw [hri_eq,bounded_evalJet_centered_iff] at hb
    exact abs_le.mp (hb α)
  · simp_rw [hG0,norm_sq_sum,hst.2.2.1,one_pow]
  · simp_rw [hP0,norm_sq_sum]
    exact pow_le_pow_left₀ (norm_nonneg _) hst.2.2.2.1 2
  · rw [hl0]
    refine ⟨?_,hst.2.2.2.2.2.1⟩
    have h1 : U⁻¹ ≤ T.l i.val T.z := by simpa [Nat.add_sub_cancel] using hst.2.2.2.2.1
    have h2 := mul_le_mul_of_nonneg_left h1 hU.le
    rwa [mul_inv_cancel₀ hU.ne'] at h2
  · simp_rw [hu0',hG0,← inner_eq_sum]
    have htr : U⁻¹ ≤ |⟪T.u i.val T.z, gradient (T.r (i.val + 1)) (T.P (i.val + 1) T.z)⟫| := by
      simpa [Nat.add_sub_cancel] using hst.2.2.2.2.2.2.1
    have h1 : 1 ≤ U * |⟪T.u i.val T.z, gradient (T.r (i.val + 1)) (T.P (i.val + 1) T.z)⟫| := by
      have := mul_le_mul_of_nonneg_left htr hU.le
      rwa [mul_inv_cancel₀ hU.ne'] at this
    have h2 : (1 : ℝ) ^ 2 ≤ (U * |⟪T.u i.val T.z, gradient (T.r (i.val + 1)) (T.P (i.val + 1) T.z)⟫|) ^ 2 :=
      pow_le_pow_left₀ zero_le_one h1 2
    simpa [mul_pow,sq_abs] using h2
  · intro j α
    refine congrFun (evalJet_inj (b := fun β => prevP hn v i j β + mulJet (vl v i) (vu v i.castSucc j) β) ?_) α
    have heq_add : evalJet (fun β => prevP hn v i j β + mulJet (vl v i) (vu v i.castSucc j) β) =
        fun h => evalJet (prevP hn v i j) h + evalJet (mulJet (vl v i) (vu v i.castSucc j)) h :=
      funext fun h => evalJet_add _ _ h
    rw [heq_add]
    have hmPrev : Match n (evalJet (prevP hn v i j))
        (fun h => (if i.val + 1 = 1 then position d (T.z + h) else T.P i.val (T.z + h)) j) := by
      unfold prevP
      by_cases hi0 : i.val = 0
      · simp only [hi0,↓reduceDIte,zero_add,↓reduceIte]
        have heq : evalJet (posJet hn (vz v) j) = fun h => position d (T.z + h) j := by
          funext h; rw [hvz,evalJet_posJet]
        rw [← heq]; exact Match.refl (evalJet_smooth _).contDiffAt
      · have hne : i.val + 1 ≠ 1 := by omega
        simp only [hi0,↓reduceDIte,hne,↓reduceIte]
        have hm := hmP ⟨i.val - 1,by omega⟩ j
        have hsub : i.val - 1 + 1 = i.val := by omega
        simpa [hsub] using hm
    have hmRHS := hmPrev.add (match_mul_jet hml (hmu i.castSucc j))
    have hev : (fun h => T.P (i.val + 1) (T.z + h) j) =ᶠ[𝓝 0]
        fun h => (if i.val + 1 = 1 then position d (T.z + h) else T.P i.val (T.z + h)) j +
          T.l i.val (T.z + h) * T.u i.val (T.z + h) j :=
      hloc_0.mono fun h hh => by simpa using congrArg (fun x : V d => x j) hh.2.1
    exact ((hmP i j).trans (Match.germ (hmP i j).right hev)).trans hmRHS.symm |>.eqs
  · intro α
    refine congrFun (evalJet_inj (b := 0) ?_) α
    have hz0 : evalJet (0 : Mon (dimIn d) n → ℝ) = fun _ => (0 : ℝ) := funext fun h => by simp [evalJet]
    rw [hz0]
    have hcomp := hmVec.map (evalJet_smooth (vr v i)).contDiffAt
    have hev : (fun h => evalJet (vr v i) (T.P (i.val + 1) (T.z + h) - T.P (i.val + 1) T.z)) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := hloc_0.mono fun h hh => by dsimp only; rw [← hrc_eq]; exact hh.1
    have h0m := Match.germ (j := n) hcomp.right hev
    exact (evalJet_compJet_same (vr v i) (shiftP (vP v i))).trans (hcomp.trans h0m).eqs
  · intro j α
    refine congrFun (evalJet_inj ?_) α
    have hcomp := hmVec.map (evalJet_smooth (derivJet j (vr v i))).contDiffAt
    have hgrad : ∀ h : Input d, evalJet (derivJet j (vr v i)) (T.P (i.val + 1) (T.z + h) - T.P (i.val + 1) T.z) =
        gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j := by
      intro h
      rw [evalJet_derivJet,gradient_coord_eq,gradient_coord_eq,hri_eq]
      have hsh : fderiv ℝ (fun x => evalJet (vr v i) (x + (-T.P (i.val + 1) T.z))) (T.P (i.val + 1) (T.z + h)) =
          fderiv ℝ (evalJet (vr v i)) (T.P (i.val + 1) (T.z + h) + (-T.P (i.val + 1) T.z)) :=
        fderiv_comp_add_right _
      have hfun : (fun x => evalJet (vr v i) (x - T.P (i.val + 1) T.z)) =
          fun x => evalJet (vr v i) (x + (-T.P (i.val + 1) T.z)) :=
        funext fun x => by rw [sub_eq_add_neg]
      rw [hfun,hsh,← sub_eq_add_neg]
    simp_rw [hgrad] at hcomp
    have hRHS : Match n (evalJet (compJet (derivJet j (vr v i)) (shiftP (vP v i))))
        (fun h => gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j) :=
      ⟨(evalJet_smooth _).contDiffAt,hcomp.right,
        (evalJet_compJet_same _ _).trans hcomp.eqs⟩
    exact ((hmG j).trans hRHS.symm).eqs
  · intro α
    refine congrFun (evalJet_inj ?_) α
    have hgn_m := match_sum_jet Finset.univ (fun j => mulJet (vG v i j) (vG v i j))
      (fun j h => gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j *
        gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j)
      (fun j _ => match_mul_jet (hmG j) (hmG j))
    have hm := match_mul_jet hmW hgn_m
    have hev : (fun h => (‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2)⁻¹ *
        ∑ j : Fin d, gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j *
          gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      have hgc : ContinuousAt (fun h => ‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2) 0 := by
        have hns : ContinuousAt (fun h => ∑ j : Fin d,
            (gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j) ^ 2) 0 :=
          (ContDiffAt.sum fun j _ => (hmG j).right.pow 2).continuousAt
        simpa [norm_sq_sum] using hns
      have hne0 : ‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + 0))‖ ^ 2 ≠ 0 := by
        rw [add_zero,hst.2.2.1]; norm_num
      filter_upwards [hgc.eventually_ne hne0] with h hne
      have hsq : ∑ j : Fin d, gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j *
          gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j =
          ‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2 := by
        rw [← norm_sq_sum]; refine Finset.sum_congr rfl fun j _ => (sq _).symm
      rw [hsq,inv_mul_cancel₀ hne]
    have hc1 : evalJet (constJet (m := dimIn d) (k := n) 1) = fun _ => (1 : ℝ) :=
      funext (evalJet_const 1)
    rw [hc1]
    exact (hm.trans (Match.germ hm.right hev)).eqs
  · intro j α
    refine congrFun (evalJet_inj (b := fun β => vu v i.castSucc j β -
      2 * mulJet (mulJet (vW v i)
        (fun γ => ∑ t : Fin d, mulJet (vu v i.castSucc t) (vG v i t) γ)) (vG v i j) β) ?_) α
    have hdot_m := match_sum_jet Finset.univ (fun t => mulJet (vu v i.castSucc t) (vG v i t))
      (fun t h => T.u i.val (T.z + h) t * gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) t)
      (fun t _ => match_mul_jet (hmu i.castSucc t) (hmG t))
    have hterm := match_mul_jet (match_mul_jet hmW hdot_m) (hmG j)
    have h2term := (Match.refl (f := fun _ : Input d => (2 : ℝ)) contDiffAt_const).smul hterm
    have hsub_m := (hmu i.castSucc j).sub h2term
    have heq_rhs : evalJet (fun β => vu v i.castSucc j β -
        2 * mulJet (mulJet (vW v i) (fun γ => ∑ t : Fin d, mulJet (vu v i.castSucc t) (vG v i t) γ)) (vG v i j) β) =
        fun h => evalJet (vu v i.castSucc j) h -
          2 * evalJet (mulJet (mulJet (vW v i) (fun γ => ∑ t : Fin d, mulJet (vu v i.castSucc t) (vG v i t) γ)) (vG v i j)) h := by
      funext h; rw [← evalJet_smul,← evalJet_sub]; rfl
    rw [heq_rhs]
    have hev : (fun h => T.u (i.val + 1) (T.z + h) j) =ᶠ[𝓝 0]
        fun h => T.u i.val (T.z + h) j -
          2 * ((‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2)⁻¹ *
            (∑ t : Fin d, T.u i.val (T.z + h) t * gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) t) *
            gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j) :=
      hloc_0.mono fun h hh => by
        dsimp only
        have hc := congrArg (fun x : V d => x j) hh.2.2
        simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,inner_eq_sum] at hc
        rw [hc]; ring
    exact ((hmu i.succ j).trans (Match.germ (hmu i.succ j).right hev)).trans hsub_m.symm |>.eqs

theorem boxPred_of_branch {d q n : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n)
    {U : ℝ} (hU : 0 < U) {T : Branch d} (hB : box T q n U) (hclose : U⁻¹ ≤ T.closing q T.z) :
    ∃ v : BoxIdx d q n → ℝ, BoxPred hq hn U v ∧
      ∀ idx : GridIdx d n,
        let r := idx.1.val
        let w : Input d := ‖gridToInput idx.2.1‖⁻¹ • gridToInput idx.2.1
        let D := iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => w)
        defectEntry v idx = if idx.2.2.2 then D.2 idx.2.2.1 else D.1 idx.2.2.1 := by
  have hrc : ∀ i : Fin q, ∃ c : Mon d (n + 2) → ℝ,
      ∀ x : V d, T.r (i.val + 1) x = evalJet c (x - T.P (i.val + 1) T.z) := fun i =>
    poly_centered_eq_evalJet (hB.2.2.2 (i.val + 1) ⟨Nat.succ_pos _,i.isLt⟩).1 (T.P (i.val + 1) T.z)
  choose rc hrc_eq using hrc
  let s0f : Input d → ℝ := fun h => (Real.sqrt (1 + ‖slope d (T.z + h)‖ ^ 2))⁻¹
  have hs0_s : ContDiffAt ℝ ∞ s0f 0 := by
    have hsl : ContDiff ℝ ∞ (fun h : Input d => slope d (T.z + h)) := by
      have : (fun h : Input d => slope d (T.z + h)) = fun h => slopeMap d (T.z + h) :=
        funext fun h => by rw [slope_eq]
      rw [this]
      exact (slopeMap d).contDiff.comp (contDiff_const.add contDiff_id)
    have hq_s : ContDiff ℝ ∞ (fun h : Input d => 1 + ‖slope d (T.z + h)‖ ^ 2) :=
      contDiff_const.add (hsl.norm_sq ℝ)
    exact ((hq_s.sqrt fun h => by positivity).inv fun h =>
      (Real.sqrt_pos.mpr (by positivity)).ne').contDiffAt
  have hP_s : ∀ i : Fin q, ContDiffAt ℝ ∞ (fun h => T.P (i.val + 1) (T.z + h)) 0 := fun i =>
    shift_smooth (hB.2.2.2 (i.val + 1) ⟨Nat.succ_pos _,i.isLt⟩).2.2.2.2.2.2.2.2.1
  have hl_s : ∀ i : Fin q, ContDiffAt ℝ ∞ (fun h => T.l i.val (T.z + h)) 0 := fun i =>
    shift_smooth (hB.2.2.2 (i.val + 1) ⟨Nat.succ_pos _,i.isLt⟩).2.2.2.2.2.2.2.1
  have hu_s : ∀ i : Fin (q + 1), ContDiffAt ℝ ∞ (fun h => T.u i.val (T.z + h)) 0 := fun i =>
    shift_smooth (hB.u_smooth (by omega) i.val (Nat.lt_succ_iff.mp i.isLt))
  have hG_s : ∀ i : Fin q, ∀ j : Fin d,
      ContDiffAt ℝ ∞ (fun h => gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j) 0 := by
    intro i j
    have hr_s : ContDiff ℝ ∞ (T.r (i.val + 1)) :=
      (hB.2.2.2 (i.val + 1) ⟨Nat.succ_pos _,i.isLt⟩).1.smooth
    have hg_s : ContDiff ℝ ∞ (gradient (T.r (i.val + 1))) :=
      (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.comp (hr_s.fderiv_right (m := ∞) (by simp))
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hg_s).contDiffAt.comp 0 (hP_s i)
  have hW_s : ∀ i : Fin q,
      ContDiffAt ℝ ∞ (fun h => (‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2)⁻¹) 0 := by
    intro i
    have hns : ContDiffAt ℝ ∞ (fun h => ∑ j : Fin d,
        (gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j) ^ 2) 0 :=
      ContDiffAt.sum fun j _ => (hG_s i j).pow 2
    have hne : (∑ j : Fin d, (gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + 0)) j) ^ 2) ≠ 0 := by
      rw [add_zero,norm_sq_sum,(hB.2.2.2 (i.val + 1) ⟨Nat.succ_pos _,i.isLt⟩).2.2.1]
      norm_num
    have heq : (fun h => (‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2)⁻¹) =
        fun h => (∑ j : Fin d, (gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j) ^ 2)⁻¹ :=
      funext fun h => by rw [norm_sq_sum]
    rw [heq]
    exact hns.inv hne
  have hcl_s : ContDiffAt ℝ ∞ (fun h => T.closing q (T.z + h)) 0 :=
    shift_smooth (hB.closing_smooth (by omega) hq)
  have hdef_s : ContDiffAt ℝ ∞ (T.defect q) T.z := hB.defect_smooth (by omega) hq
  have hd1_s : ∀ j : Fin d, ContDiffAt ℝ ∞ (fun h => (T.defect q (T.z + h)).1 j) 0 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp 0 (shift_smooth hdef_s).fst
  have hd2_s : ∀ j : Fin d, ContDiffAt ℝ ∞ (fun h => (T.defect q (T.z + h)).2 j) 0 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp 0 (shift_smooth hdef_s).snd
  let v : BoxIdx d q n → ℝ :=
    Sum.elim (fun t => T.z t) <|
    Sum.elim (fun p => rc p.1 p.2) <|
    Sum.elim (taylorJet n s0f) <|
    Sum.elim (fun p => taylorJet n (fun h => T.l p.1.val (T.z + h)) p.2) <|
    Sum.elim (fun p => taylorJet n (fun h => T.P (p.1.val + 1) (T.z + h) p.2.1) p.2.2) <|
    Sum.elim (fun p => taylorJet n (fun h => T.u p.1.val (T.z + h) p.2.1) p.2.2) <|
    Sum.elim (fun p => taylorJet n (fun h => gradient (T.r (p.1.val + 1)) (T.P (p.1.val + 1) (T.z + h)) p.2.1) p.2.2) <|
    Sum.elim (fun p => taylorJet n (fun h => (‖gradient (T.r (p.1.val + 1)) (T.P (p.1.val + 1) (T.z + h))‖ ^ 2)⁻¹) p.2) <|
    Sum.elim (taylorJet n (fun h => T.closing q (T.z + h))) <|
    Sum.elim (fun p => taylorJet n (fun h => (T.defect q (T.z + h)).1 p.1) p.2)
             (fun p => taylorJet n (fun h => (T.defect q (T.z + h)).2 p.1) p.2)
  have hvz : vz v = T.z := by ext t; rfl
  have hms0 : Match n (evalJet (vs0 v)) s0f :=
    ⟨(evalJet_smooth _).contDiffAt,hs0_s,(evalJet_taylorJet hs0_s).2⟩
  have hml : ∀ i : Fin q, Match n (evalJet (vl v i)) (fun h => T.l i.val (T.z + h)) := fun i =>
    ⟨(evalJet_smooth _).contDiffAt,hl_s i,(evalJet_taylorJet (hl_s i)).2⟩
  have hmP : ∀ i : Fin q, ∀ j : Fin d,
      Match n (evalJet (vP v i j)) (fun h => T.P (i.val + 1) (T.z + h) j) := fun i j =>
    ⟨(evalJet_smooth _).contDiffAt,(EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp 0 (hP_s i),
      (evalJet_taylorJet ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp 0 (hP_s i))).2⟩
  have hmu : ∀ i : Fin (q + 1), ∀ j : Fin d,
      Match n (evalJet (vu v i j)) (fun h => T.u i.val (T.z + h) j) := fun i j =>
    ⟨(evalJet_smooth _).contDiffAt,(EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp 0 (hu_s i),
      (evalJet_taylorJet ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp 0 (hu_s i))).2⟩
  have hmG : ∀ i : Fin q, ∀ j : Fin d,
      Match n (evalJet (vG v i j)) (fun h => gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j) := fun i j =>
    ⟨(evalJet_smooth _).contDiffAt,hG_s i j,(evalJet_taylorJet (hG_s i j)).2⟩
  have hmW : ∀ i : Fin q,
      Match n (evalJet (vW v i)) (fun h => (‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2)⁻¹) := fun i =>
    ⟨(evalJet_smooth _).contDiffAt,hW_s i,(evalJet_taylorJet (hW_s i)).2⟩
  have hmcl : Match n (evalJet (vcl v)) (fun h => T.closing q (T.z + h)) :=
    ⟨(evalJet_smooth _).contDiffAt,hcl_s,(evalJet_taylorJet hcl_s).2⟩
  refine ⟨v,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hvz,norm_sq_sum]; exact pow_le_pow_left₀ (norm_nonneg _) hB.1 2
    · rw [hvz,norm_sq_sum]
      have h1 : ‖slope d T.z‖ ^ 2 ≤ (2 * Real.sqrt d) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hB.2.1 2
      have h2 : (2 * Real.sqrt d) ^ 2 = 4 * (d : ℝ) := by
        rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]; ring
      linarith
    · change 0 ≤ taylorJet n s0f (zeroMon (dimIn d) n)
      rw [taylorJet_zero_val hs0_s]; dsimp only [s0f]; positivity
    · intro α
      refine congrFun (evalJet_inj ?_) α
      have hq_m : Match n (evalJet (quadSlopeJet hn (vz v))) (fun h => 1 + ‖slope d (T.z + h)‖ ^ 2) := by
        rw [hvz]
        have hsl : ContDiff ℝ ∞ (fun h : Input d => slope d (T.z + h)) := by
          have : (fun h : Input d => slope d (T.z + h)) = fun h => slopeMap d (T.z + h) :=
            funext fun h => by rw [slope_eq]
          rw [this]; exact (slopeMap d).contDiff.comp (contDiff_const.add contDiff_id)
        exact ⟨(evalJet_smooth _).contDiffAt,(contDiff_const.add (hsl.norm_sq ℝ)).contDiffAt,
          evalJet_quadSlopeJet_same hn T.z⟩
      have hm := match_mul_jet (match_mul_jet hms0 hms0) hq_m
      have h1 : (fun h => s0f h * s0f h * (1 + ‖slope d (T.z + h)‖ ^ 2)) = fun _ => (1 : ℝ) := by
        funext h
        dsimp only [s0f]
        have hpos : (0 : ℝ) < 1 + ‖slope d (T.z + h)‖ ^ 2 := by positivity
        rw [← mul_inv,← sq,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
      rw [h1] at hm
      have hc1 : evalJet (constJet (m := dimIn d) (k := n) 1) = fun _ => (1 : ℝ) :=
        funext (evalJet_const 1)
      rw [hc1]
      exact hm.eqs
    · intro j α
      refine congrFun (evalJet_inj ?_) α
      have hg_m : Match n (evalJet (graphJet hn (vz v) j)) (fun h => graph (d := d) (slope d (T.z + h)) j) := by
        rw [hvz]
        have heq : evalJet (graphJet hn T.z j) = fun h => graph (d := d) (slope d (T.z + h)) j :=
          funext fun h => evalJet_graphJet hd hn T.z h j
        rw [← heq]; exact Match.refl (evalJet_smooth _).contDiffAt
      have hm := match_mul_jet hms0 hg_m
      have hev : (fun h => T.u 0 (T.z + h) j) =ᶠ[𝓝 0] fun h => s0f h * graph (d := d) (slope d (T.z + h)) j := by
        have hc : ContinuousAt (fun h : Input d => T.z + h) 0 := continuousAt_const.add continuousAt_id
        have hnh : ∀ᶠ h in 𝓝 (0 : Input d), T.u 0 (T.z + h) = initial (d := d) (slope d (T.z + h)) := by
          have : T.z + (0 : Input d) = T.z := add_zero T.z
          exact hc.eventually (this.symm ▸ hB.2.2.1)
        exact hnh.mono fun h hh => by simp [hh,initial,s0f]
      exact ((hmu 0 j).trans (Match.germ (hmu 0 j).right hev)).trans hm.symm |>.eqs
    · intro i
      exact boxPred_of_branch_step hn hU hB v hvz i (hrc_eq i) (hml i) hmP hmu (hmG i) (hmW i)
    · intro α
      refine congrFun (evalJet_inj (b := fun β => ∑ j : Fin d,
        mulJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)) (vu v (Fin.last q) j) β) ?_) α
      have hsub_m : ∀ j : Fin d, Match n (evalJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)))
          (fun h => T.P 1 (T.z + h) j - T.P q (T.z + h) j) := fun j => by
        have h1 : evalJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)) =
            fun h => evalJet (vP v ⟨0,hq⟩ j) h - evalJet (vP v ⟨q - 1,by omega⟩ j) h :=
          funext fun h => evalJet_sub _ _ h
        rw [h1]
        have hm1 := hmP ⟨0,hq⟩ j
        have hmq := hmP ⟨q - 1,by omega⟩ j
        have hqeq : q - 1 + 1 = q := by omega
        simpa [hqeq] using hm1.sub hmq
      have hcl_rhs := match_sum_jet Finset.univ
        (fun j => mulJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)) (vu v (Fin.last q) j))
        (fun j h => (T.P 1 (T.z + h) j - T.P q (T.z + h) j) * T.u q (T.z + h) j)
        (fun j _ => match_mul_jet (hsub_m j) (hmu (Fin.last q) j))
      have heq_cl : (fun h => T.closing q (T.z + h)) =
          fun h => ∑ j : Fin d, (T.P 1 (T.z + h) j - T.P q (T.z + h) j) * T.u q (T.z + h) j := by
        funext h; unfold Branch.closing; rw [inner_eq_sum]; rfl
      rw [← heq_cl] at hcl_rhs
      exact (hmcl.trans hcl_rhs.symm).eqs
    · change 1 ≤ U * taylorJet n (fun h => T.closing q (T.z + h)) (zeroMon (dimIn d) n)
      rw [taylorJet_zero_val hcl_s,add_zero]
      have h1 := mul_le_mul_of_nonneg_left hclose hU.le
      rwa [mul_inv_cancel₀ hU.ne'] at h1
    · intro j α
      refine congrFun (evalJet_inj (b := fun β => vu v (Fin.last q) j β - vu v 0 j β) ?_) α
      have heq : evalJet (fun β => vu v (Fin.last q) j β - vu v 0 j β) =
          fun h => evalJet (vu v (Fin.last q) j) h - evalJet (vu v 0 j) h :=
        funext fun h => evalJet_sub _ _ h
      rw [heq]
      have hm1 : Match n (evalJet (vdef1 v j)) (fun h => (T.defect q (T.z + h)).1 j) :=
        ⟨(evalJet_smooth _).contDiffAt,hd1_s j,(evalJet_taylorJet (hd1_s j)).2⟩
      exact (hm1.trans ((hmu (Fin.last q) j).sub (hmu 0 j)).symm).eqs
    · intro j α
      refine congrFun (evalJet_inj (b := fun β => vP v ⟨0,hq⟩ j β - vP v ⟨q - 1,by omega⟩ j β -
        mulJet (vcl v) (vu v (Fin.last q) j) β) ?_) α
      have heq : evalJet (fun β => vP v ⟨0,hq⟩ j β - vP v ⟨q - 1,by omega⟩ j β -
            mulJet (vcl v) (vu v (Fin.last q) j) β) =
          fun h => evalJet (vP v ⟨0,hq⟩ j) h - evalJet (vP v ⟨q - 1,by omega⟩ j) h -
            evalJet (mulJet (vcl v) (vu v (Fin.last q) j)) h :=
        funext fun h => by rw [← evalJet_sub,← evalJet_sub]; rfl
      rw [heq]
      have hm2 : Match n (evalJet (vdef2 v j)) (fun h => (T.defect q (T.z + h)).2 j) :=
        ⟨(evalJet_smooth _).contDiffAt,hd2_s j,(evalJet_taylorJet (hd2_s j)).2⟩
      have hqeq : q - 1 + 1 = q := by omega
      have hP1 := hmP ⟨0,hq⟩ j
      have hPq : Match n (evalJet (vP v ⟨q - 1,by omega⟩ j)) (fun h => T.P q (T.z + h) j) := by
        simpa [hqeq] using hmP ⟨q - 1,by omega⟩ j
      have hrhs := (hP1.sub hPq).sub (match_mul_jet hmcl (hmu (Fin.last q) j))
      exact (hm2.trans hrhs.symm).eqs
  · intro idx
    rcases idx with ⟨⟨r,hr⟩,a,i,b⟩
    dsimp only [defectEntry]
    have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
    let w : Input d := ‖gridToInput a‖⁻¹ • gridToInput a
    obtain ⟨hc1,hc2⟩ := defect_iteratedFDeriv_coord hdef_s r w i
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [hc1,← iteratedFDeriv_evalJet_diag (vdef1 v i) hrn w]
      exact congrArg (fun D => D (fun _ => w)) ((evalJet_taylorJet (hd1_s i)).2.2 r hrn)
    · simp only [↓reduceIte]
      rw [hc2,← iteratedFDeriv_evalJet_diag (vdef2 v i) hrn w]
      exact congrArg (fun D => D (fun _ => w)) ((evalJet_taylorJet (hd2_s i)).2.2 r hrn)

end Jet
end Weyl
