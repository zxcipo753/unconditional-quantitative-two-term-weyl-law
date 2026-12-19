module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal BigOperators Pointwise

namespace Weyl.MeasureId

variable {n : ℕ}

/-- A nondegenerate closed axis-aligned box in `Fin n → ℝ`. -/
structure Box (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  lt : ∀ i, lo i < hi i

namespace Box

def toSet (B : Box n) : Set (Fin n → ℝ) :=
  Set.pi univ fun i => Icc (B.lo i) (B.hi i)

def openSet (B : Box n) : Set (Fin n → ℝ) :=
  Set.pi univ fun i => Ioo (B.lo i) (B.hi i)

def vol (B : Box n) : ℝ := ∏ i, (B.hi i - B.lo i)

theorem vol_pos (B : Box n) : 0 < B.vol :=
  Finset.prod_pos fun i _ => sub_pos.mpr (B.lt i)

theorem toSet_measurable (B : Box n) : MeasurableSet B.toSet :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem openSet_subset (B : Box n) : B.openSet ⊆ B.toSet :=
  Set.pi_mono fun _ _ => Ioo_subset_Icc_self

theorem volume_toSet (B : Box n) : volume B.toSet = ENNReal.ofReal B.vol := by
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) B.toSet = ENNReal.ofReal B.vol
  rw [toSet, Measure.pi_pi, vol, ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ => Real.volume_Icc
  · intro i _; exact sub_nonneg.mpr (B.lt i).le

theorem volume_openSet (B : Box n) : volume B.openSet = ENNReal.ofReal B.vol := by
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) B.openSet = ENNReal.ofReal B.vol
  rw [openSet, Measure.pi_pi, vol, ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ => Real.volume_Ioo
  · intro i _; exact sub_nonneg.mpr (B.lt i).le

theorem volume_boundary_zero (B : Box n) : volume (B.toSet \ B.openSet) = 0 := by
  have hsub := B.openSet_subset
  have hfin : volume B.openSet ≠ ⊤ := by rw [B.volume_openSet]; exact ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet hfin,
    B.volume_toSet, B.volume_openSet, tsub_self]

def neg (B : Box n) : Box n where
  lo i := -B.hi i
  hi i := -B.lo i
  lt i := neg_lt_neg (B.lt i)

theorem neg_toSet (B : Box n) : B.neg.toSet = -B.toSet := by
  ext x
  simp only [neg, toSet, Set.mem_neg, mem_univ_pi, mem_Icc, Pi.neg_apply]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

theorem neg_openSet (B : Box n) : B.neg.openSet = -B.openSet := by
  ext x
  simp only [neg, openSet, Set.mem_neg, mem_univ_pi, mem_Ioo, Pi.neg_apply]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

theorem neg_vol (B : Box n) : B.neg.vol = B.vol := by
  unfold neg vol
  exact Finset.prod_congr rfl fun i _ => by ring

def add (A B : Box n) : Box n where
  lo i := A.lo i + B.lo i
  hi i := A.hi i + B.hi i
  lt i := add_lt_add (A.lt i) (B.lt i)

theorem add_subset (A B : Box n) : (A.add B).toSet ⊆ A.toSet + B.toSet := by
  intro x hx
  have hcoord : ∀ i, ∃ u ∈ Icc (A.lo i) (A.hi i), ∃ v ∈ Icc (B.lo i) (B.hi i), u + v = x i := by
    intro i
    have hxi : A.lo i + B.lo i ≤ x i ∧ x i ≤ A.hi i + B.hi i := hx i (mem_univ i)
    have hden : 0 < (A.hi i - A.lo i) + (B.hi i - B.lo i) :=
      add_pos (sub_pos.mpr (A.lt i)) (sub_pos.mpr (B.lt i))
    let t := (x i - (A.lo i + B.lo i)) / ((A.hi i - A.lo i) + (B.hi i - B.lo i))
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxi.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hxi.2])
    refine ⟨A.lo i + t * (A.hi i - A.lo i), ⟨by nlinarith [A.lt i], by nlinarith [A.lt i]⟩,
      B.lo i + t * (B.hi i - B.lo i), ⟨by nlinarith [B.lt i], by nlinarith [B.lt i]⟩, ?_⟩
    have : t * ((A.hi i - A.lo i) + (B.hi i - B.lo i)) = x i - (A.lo i + B.lo i) :=
      div_mul_cancel₀ _ hden.ne'
    linarith
  choose u hu v hv huv using hcoord
  exact ⟨u, fun i _ => hu i, v, fun i _ => hv i, funext huv⟩

theorem bm_single (hn : 0 < n) (A B : Box n) :
    A.vol ^ ((n : ℝ)⁻¹) + B.vol ^ ((n : ℝ)⁻¹) ≤ (A.add B).vol ^ ((n : ℝ)⁻¹) := by
  have hA := A.vol_pos
  have hB := B.vol_pos
  have hAB := (A.add B).vol_pos
  have hpos : 0 < (A.add B).vol ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hAB _
  rw [← div_le_one hpos, add_div, ← Real.div_rpow hA.le hAB.le, ← Real.div_rpow hB.le hAB.le]
  have hstep : ∀ (x y : Fin n → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      (∏ i, x i / (x i + y i)) ^ ((n : ℝ)⁻¹) ≤ (∑ i, x i / (x i + y i)) / n := by
    intro x y hx hy
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
      fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg n)
    have hsum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
      simp [Nat.cast_ne_zero.mpr hn.ne']
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i / (x i + y i) :=
      fun i _ => div_nonneg (hx i).le (add_pos (hx i) (hy i)).le
    have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (n : ℝ)⁻¹)
      (fun i => x i / (x i + y i)) hw hsum hz
    have hprod_rpow : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ), (∀ i ∈ s, 0 ≤ f i) →
        (∏ i ∈ s, f i) ^ ((n : ℝ)⁻¹) = ∏ i ∈ s, (f i) ^ ((n : ℝ)⁻¹) := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons,
          Real.mul_rpow (hf a (Finset.mem_cons_self a s))
            (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)),
          ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]
    rw [← hprod_rpow Finset.univ (fun i => x i / (x i + y i)) hz] at ham
    simpa only [← Finset.mul_sum, div_eq_inv_mul] using ham
  have hx : ∀ i, 0 < A.hi i - A.lo i := fun i => sub_pos.mpr (A.lt i)
  have hy : ∀ i, 0 < B.hi i - B.lo i := fun i => sub_pos.mpr (B.lt i)
  have hdivA : A.vol / (A.add B).vol =
      ∏ i, (A.hi i - A.lo i) / ((A.hi i - A.lo i) + (B.hi i - B.lo i)) := by
    unfold vol add
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have hdivB : B.vol / (A.add B).vol =
      ∏ i, (B.hi i - B.lo i) / ((B.hi i - B.lo i) + (A.hi i - A.lo i)) := by
    unfold vol add
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [hdivA, hdivB]
  refine (add_le_add (hstep _ _ hx hy) (hstep _ _ hy hx)).trans_eq ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin n,
      (A.hi i - A.lo i) / ((A.hi i - A.lo i) + (B.hi i - B.lo i)) +
      (B.hi i - B.lo i) / ((B.hi i - B.lo i) + (A.hi i - A.lo i)) = 1 := by
    intro i
    have hden : (A.hi i - A.lo i) + (B.hi i - B.lo i) ≠ 0 := (add_pos (hx i) (hy i)).ne'
    rw [add_comm (B.hi i - B.lo i) (A.hi i - A.lo i), ← add_div, div_self hden]
  simp [h1, Nat.cast_ne_zero.mpr hn.ne']

def clipLo (B : Box n) (i : Fin n) (c : ℝ) (hc : B.lo i < c) : Box n where
  lo := B.lo
  hi j := if j = i then min (B.hi i) c else B.hi j
  lt j := by
    by_cases h : j = i
    · subst h; simp [lt_min (B.lt j) hc]
    · simp [h, B.lt j]

def clipHi (B : Box n) (i : Fin n) (c : ℝ) (hc : c < B.hi i) : Box n where
  lo j := if j = i then max (B.lo i) c else B.lo j
  hi := B.hi
  lt j := by
    by_cases h : j = i
    · subst h; simp [max_lt (B.lt j) hc]
    · simp [h, B.lt j]

theorem clipLo_subset (B : Box n) (i : Fin n) (c : ℝ) (hc : B.lo i < c) :
    (B.clipLo i c hc).toSet ⊆ B.toSet ∩ {x | x i ≤ c} := by
  intro x hx
  refine ⟨fun j _ => ?_, ?_⟩
  · have hxj := hx j (mem_univ j)
    by_cases h : j = i
    · subst h; simp only [clipLo, ↓reduceIte, mem_Icc, le_min_iff] at hxj; exact ⟨hxj.1, hxj.2.1⟩
    · simpa [clipLo, h] using hxj
  · have hxi := hx i (mem_univ i)
    simp only [clipLo, ↓reduceIte, mem_Icc, le_min_iff] at hxi
    exact hxi.2.2

theorem clipHi_subset (B : Box n) (i : Fin n) (c : ℝ) (hc : c < B.hi i) :
    (B.clipHi i c hc).toSet ⊆ B.toSet ∩ {x | c ≤ x i} := by
  intro x hx
  refine ⟨fun j _ => ?_, ?_⟩
  · have hxj := hx j (mem_univ j)
    by_cases h : j = i
    · subst h; simp only [clipHi, ↓reduceIte, mem_Icc, max_le_iff] at hxj; exact ⟨hxj.1.1, hxj.2⟩
    · simpa [clipHi, h] using hxj
  · have hxi := hx i (mem_univ i)
    simp only [clipHi, ↓reduceIte, mem_Icc, max_le_iff] at hxi
    exact hxi.1.2

theorem clipLo_open_subset (B : Box n) (i : Fin n) (c : ℝ) (hc : B.lo i < c) :
    (B.clipLo i c hc).openSet ⊆ B.openSet := by
  intro x hx j _
  have hxj := hx j (mem_univ j)
  by_cases h : j = i
  · subst h; simp only [clipLo, ↓reduceIte, mem_Ioo, lt_min_iff] at hxj; exact ⟨hxj.1, hxj.2.1⟩
  · simpa [clipLo, h] using hxj

theorem clipHi_open_subset (B : Box n) (i : Fin n) (c : ℝ) (hc : c < B.hi i) :
    (B.clipHi i c hc).openSet ⊆ B.openSet := by
  intro x hx j _
  have hxj := hx j (mem_univ j)
  by_cases h : j = i
  · subst h; simp only [clipHi, ↓reduceIte, mem_Ioo, max_lt_iff] at hxj; exact ⟨hxj.1.1, hxj.2⟩
  · simpa [clipHi, h] using hxj

def volLo (B : Box n) (i : Fin n) (c : ℝ) : ℝ :=
  if hc : B.lo i < c then (B.clipLo i c hc).vol else 0

def volHi (B : Box n) (i : Fin n) (c : ℝ) : ℝ :=
  if hc : c < B.hi i then (B.clipHi i c hc).vol else 0

theorem volLo_add_volHi (B : Box n) (i : Fin n) (c : ℝ) :
    B.volLo i c + B.volHi i c = B.vol := by
  have hprod : ∀ (a : ℝ), (∏ j : Fin n, if j = i then a else B.hi j - B.lo j) =
      a * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
    intro a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  have hB : B.vol = (B.hi i - B.lo i) * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
    unfold vol
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  by_cases h1 : B.lo i < c
  · by_cases h2 : c < B.hi i
    · rw [volLo, dite_eq_left h1, volHi, dite_eq_left h2, vol, vol]
      have hl : (∏ j : Fin n, ((B.clipLo i c h1).hi j - (B.clipLo i c h1).lo j)) =
          (c - B.lo i) * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
        convert hprod (c - B.lo i) using 2 with j
        by_cases hj : j = i
        · subst hj; simp [clipLo, min_eq_right h2.le]
        · simp [clipLo, hj]
      have hr : (∏ j : Fin n, ((B.clipHi i c h2).hi j - (B.clipHi i c h2).lo j)) =
          (B.hi i - c) * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
        convert hprod (B.hi i - c) using 2 with j
        by_cases hj : j = i
        · subst hj; simp [clipHi, max_eq_right h1.le]
        · simp [clipHi, hj]
      rw [hl, hr, hB]; ring
    · rw [volLo, dite_eq_left h1, volHi, dite_eq_right h2, add_zero, vol]
      unfold vol
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [clipLo, min_eq_left (not_lt.mp h2)]
      · simp [clipLo, hj]
  · have h2 : c < B.hi i := lt_of_le_of_lt (not_lt.mp h1) (B.lt i)
    rw [volLo, dite_eq_right h1, volHi, dite_eq_left h2, zero_add, vol]
    unfold vol
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [clipHi, max_eq_left (not_lt.mp h1)]
    · simp [clipHi, hj]

theorem continuous_volLo (B : Box n) (i : Fin n) : Continuous (B.volLo i) := by
  have heq : B.volLo i = fun c =>
      (max 0 (min (B.hi i) c - B.lo i)) * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
    ext c
    by_cases hc : B.lo i < c
    · rw [volLo, dite_eq_left hc, vol, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hm : 0 ≤ min (B.hi i) c - B.lo i := sub_nonneg.mpr (le_min (B.lt i).le hc.le)
      rw [max_eq_right hm]
      simp only [clipLo, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    · rw [volLo, dite_eq_right hc]
      have hm : min (B.hi i) c - B.lo i ≤ 0 :=
        sub_nonpos.mpr ((min_le_right _ _).trans (not_lt.mp hc))
      rw [max_eq_left hm, zero_mul]
  rw [heq]
  fun_prop

theorem disjoint_open_sep {A B : Box n} (h : Disjoint A.openSet B.openSet) :
    ∃ i : Fin n, A.hi i ≤ B.lo i ∨ B.hi i ≤ A.lo i := by
  by_contra! hall
  let x : Fin n → ℝ := fun i => (max (A.lo i) (B.lo i) + min (A.hi i) (B.hi i)) / 2
  have hxA : x ∈ A.openSet := fun i _ => by
    have hlt : max (A.lo i) (B.lo i) < min (A.hi i) (B.hi i) :=
      max_lt (lt_min (A.lt i) (hall i).2) (lt_min (hall i).1 (B.lt i))
    have h1 : A.lo i ≤ max (A.lo i) (B.lo i) := le_max_left _ _
    have h2 : min (A.hi i) (B.hi i) ≤ A.hi i := min_le_left _ _
    dsimp only [x]
    exact ⟨by linarith, by linarith⟩
  have hxB : x ∈ B.openSet := fun i _ => by
    have hlt : max (A.lo i) (B.lo i) < min (A.hi i) (B.hi i) :=
      max_lt (lt_min (A.lt i) (hall i).2) (lt_min (hall i).1 (B.lt i))
    have h1 : B.lo i ≤ max (A.lo i) (B.lo i) := le_max_right _ _
    have h2 : min (A.hi i) (B.hi i) ≤ B.hi i := min_le_right _ _
    dsimp only [x]
    exact ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp h hxA hxB

end Box

/-- A finite collection of boxes with pairwise disjoint open interiors. -/
structure BoxList (n : ℕ) where
  boxes : List (Box n)
  disj : boxes.Pairwise fun A B => Disjoint A.openSet B.openSet

namespace BoxList

def toSet (L : BoxList n) : Set (Fin n → ℝ) :=
  ⋃ B ∈ L.boxes, B.toSet

def vol (L : BoxList n) : ℝ :=
  (L.boxes.map Box.vol).sum

def neg (L : BoxList n) : BoxList n where
  boxes := L.boxes.map Box.neg
  disj := by
    rw [List.pairwise_map]
    refine L.disj.imp fun {A B} h => ?_
    rw [A.neg_openSet, B.neg_openSet]
    exact Set.disjoint_left.mpr fun x hxA hxB =>
      Set.disjoint_left.mp h (Set.mem_neg.mp hxA) (Set.mem_neg.mp hxB)

theorem neg_toSet (L : BoxList n) : L.neg.toSet = -L.toSet := by
  ext x
  simp only [neg, toSet, Set.mem_neg, mem_iUnion, List.mem_map]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, Set.mem_neg.mp (B.neg_toSet ▸ hx)⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.neg, ⟨B, hB, rfl⟩, B.neg_toSet ▸ Set.mem_neg.mpr hx⟩

theorem neg_vol (L : BoxList n) : L.neg.vol = L.vol := by
  unfold neg vol
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun B _ => B.neg_vol

theorem vol_nonneg (L : BoxList n) : 0 ≤ L.vol :=
  List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
    exact B.vol_pos.le

theorem vol_pos_of_nonempty (L : BoxList n) (h : L.boxes ≠ []) : 0 < L.vol := by
  cases hb : L.boxes with
  | nil => exact absurd hb h
  | cons B bs =>
    unfold vol
    rw [hb, List.map_cons, List.sum_cons]
    have hrest : 0 ≤ (bs.map Box.vol).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨C, _, rfl⟩
        exact C.vol_pos.le
    linarith [B.vol_pos]

theorem volume_toSet (L : BoxList n) : volume L.toSet = ENNReal.ofReal L.vol := by
  cases L with | mk boxes disj =>
  induction boxes with
  | nil => simp [toSet, vol]
  | cons B bs ih =>
    rw [List.pairwise_cons] at disj
    have hih := ih disj.2
    have hopen : Disjoint B.openSet (⋃ C ∈ bs, C.openSet) :=
      Set.disjoint_iUnion₂_right.mpr fun C hC => disj.1 C hC
    have hdiff : volume ((⋃ C ∈ bs, C.toSet) \ (⋃ C ∈ bs, C.openSet)) = 0 := by
      refine measure_mono_null (t := ⋃ C ∈ bs, (C.toSet \ C.openSet)) ?_ ?_
      · intro x ⟨hx1, hx2⟩
        simp only [mem_iUnion] at hx1 hx2 ⊢
        rcases hx1 with ⟨C, hC, hxC⟩
        exact ⟨C, hC, hxC, fun ho => hx2 ⟨C, hC, ho⟩⟩
      · have hnull_list : ∀ l : List (Box n), volume (⋃ C ∈ l, (C.toSet \ C.openSet)) = 0 := by
          intro l
          induction l with
          | nil => simp
          | cons C cs ihc =>
            have hstep : (⋃ D ∈ (C :: cs), (D.toSet \ D.openSet)) =
                (C.toSet \ C.openSet) ∪ (⋃ D ∈ cs, (D.toSet \ D.openSet)) := by
              ext y; simp
            rw [hstep]
            exact measure_union_null C.volume_boundary_zero ihc
        exact hnull_list bs
    have hinter : volume (B.toSet ∩ (⋃ C ∈ bs, C.toSet)) = 0 := by
      refine measure_mono_null
        (t := (B.toSet \ B.openSet) ∪ ((⋃ C ∈ bs, C.toSet) \ (⋃ C ∈ bs, C.openSet))) ?_ ?_
      · intro x ⟨hxB, hxU⟩
        by_cases hBo : x ∈ B.openSet
        · right; exact ⟨hxU, fun ho => Set.disjoint_left.mp hopen hBo ho⟩
        · left; exact ⟨hxB, hBo⟩
      · exact measure_union_null B.volume_boundary_zero hdiff
    have hmeasU : MeasurableSet (⋃ C ∈ bs, C.toSet) := by
      have hm : ∀ l : List (Box n), MeasurableSet (⋃ C ∈ l, C.toSet) := by
        intro l
        induction l with
        | nil => simp
        | cons C cs ihc =>
          have hstep : (⋃ D ∈ (C :: cs), D.toSet) = C.toSet ∪ (⋃ D ∈ cs, D.toSet) := by
            ext y; simp
          rw [hstep]
          exact C.toSet_measurable.union ihc
      exact hm bs
    have hset : toSet ⟨B :: bs, List.pairwise_cons.mpr disj⟩ =
        B.toSet ∪ (⋃ C ∈ bs, C.toSet) := by
      simp [toSet]
    have hunion : volume (B.toSet ∪ (⋃ C ∈ bs, C.toSet)) =
        volume B.toSet + volume (⋃ C ∈ bs, C.toSet) := by
      have h := measure_union_add_inter (μ := (volume : Measure (Fin n → ℝ))) B.toSet hmeasU
      rwa [hinter, add_zero] at h
    change volume (⋃ C ∈ bs, C.toSet) = ENNReal.ofReal (bs.map Box.vol).sum at hih
    rw [hset, hunion, B.volume_toSet, hih]
    have h1 : 0 ≤ B.vol := B.vol_pos.le
    have h2 : 0 ≤ (bs.map Box.vol).sum := vol_nonneg ⟨bs, disj.2⟩
    rw [← ENNReal.ofReal_add h1 h2]
    simp [vol]

def clipLoList (i : Fin n) (c : ℝ) : List (Box n) → List (Box n)
  | [] => []
  | B :: bs =>
    if hc : B.lo i < c then B.clipLo i c hc :: clipLoList i c bs
    else clipLoList i c bs

def clipHiList (i : Fin n) (c : ℝ) : List (Box n) → List (Box n)
  | [] => []
  | B :: bs =>
    if hc : c < B.hi i then B.clipHi i c hc :: clipHiList i c bs
    else clipHiList i c bs

theorem clipLoList_length_le (i : Fin n) (c : ℝ) (bs : List (Box n)) :
    (clipLoList i c bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [clipLoList]
  | cons B bs ih => simp only [clipLoList]; split_ifs <;> simp <;> omega

theorem clipHiList_length_le (i : Fin n) (c : ℝ) (bs : List (Box n)) :
    (clipHiList i c bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [clipHiList]
  | cons B bs ih => simp only [clipHiList]; split_ifs <;> simp <;> omega

theorem clipLoList_length_lt (i : Fin n) (c : ℝ) {bs : List (Box n)} {Q : Box n}
    (hQ : Q ∈ bs) (hle : c ≤ Q.lo i) : (clipLoList i c bs).length < bs.length := by
  induction bs with
  | nil => cases hQ
  | cons B bs ih =>
    simp only [clipLoList]
    rcases List.mem_cons.mp hQ with rfl | hmem
    · rw [dite_eq_right (not_lt.mpr hle)]
      exact Nat.lt_succ_of_le (clipLoList_length_le i c bs)
    · split_ifs
      · simp [Nat.succ_lt_succ (ih hmem)]
      · exact Nat.lt_succ_of_le (clipLoList_length_le i c bs)

theorem clipHiList_length_lt (i : Fin n) (c : ℝ) {bs : List (Box n)} {P : Box n}
    (hP : P ∈ bs) (hle : P.hi i ≤ c) : (clipHiList i c bs).length < bs.length := by
  induction bs with
  | nil => cases hP
  | cons B bs ih =>
    simp only [clipHiList]
    rcases List.mem_cons.mp hP with rfl | hmem
    · rw [dite_eq_right (not_lt.mpr hle)]
      exact Nat.lt_succ_of_le (clipHiList_length_le i c bs)
    · split_ifs
      · simp [Nat.succ_lt_succ (ih hmem)]
      · exact Nat.lt_succ_of_le (clipHiList_length_le i c bs)

theorem clipLoList_pairwise (i : Fin n) (c : ℝ) {bs : List (Box n)}
    (hd : bs.Pairwise fun A B => Disjoint A.openSet B.openSet) :
    (clipLoList i c bs).Pairwise fun A B => Disjoint A.openSet B.openSet := by
  induction bs with
  | nil => simp [clipLoList]
  | cons B bs ih =>
    rw [List.pairwise_cons] at hd
    simp only [clipLoList]
    split_ifs with hc
    · rw [List.pairwise_cons]
      refine ⟨fun C hC => ?_, ih hd.2⟩
      have hex : ∃ D ∈ bs, C.openSet ⊆ D.openSet := by
        clear hd ih hc B
        induction bs with
        | nil => simp [clipLoList] at hC
        | cons D ds ihd =>
          simp only [clipLoList] at hC
          split_ifs at hC with hD
          · rcases List.mem_cons.mp hC with rfl | hC'
            · exact ⟨D, List.mem_cons_self .., D.clipLo_open_subset i c hD⟩
            · rcases ihd hC' with ⟨E, hE, hsub⟩
              exact ⟨E, List.mem_cons_of_mem _ hE, hsub⟩
          · rcases ihd hC with ⟨E, hE, hsub⟩
            exact ⟨E, List.mem_cons_of_mem _ hE, hsub⟩
      rcases hex with ⟨D, hD, hsub⟩
      exact (hd.1 D hD).mono (B.clipLo_open_subset i c hc) hsub
    · exact ih hd.2

theorem clipHiList_pairwise (i : Fin n) (c : ℝ) {bs : List (Box n)}
    (hd : bs.Pairwise fun A B => Disjoint A.openSet B.openSet) :
    (clipHiList i c bs).Pairwise fun A B => Disjoint A.openSet B.openSet := by
  induction bs with
  | nil => simp [clipHiList]
  | cons B bs ih =>
    rw [List.pairwise_cons] at hd
    simp only [clipHiList]
    split_ifs with hc
    · rw [List.pairwise_cons]
      refine ⟨fun C hC => ?_, ih hd.2⟩
      have hex : ∃ D ∈ bs, C.openSet ⊆ D.openSet := by
        clear hd ih hc B
        induction bs with
        | nil => simp [clipHiList] at hC
        | cons D ds ihd =>
          simp only [clipHiList] at hC
          split_ifs at hC with hD
          · rcases List.mem_cons.mp hC with rfl | hC'
            · exact ⟨D, List.mem_cons_self .., D.clipHi_open_subset i c hD⟩
            · rcases ihd hC' with ⟨E, hE, hsub⟩
              exact ⟨E, List.mem_cons_of_mem _ hE, hsub⟩
          · rcases ihd hC with ⟨E, hE, hsub⟩
            exact ⟨E, List.mem_cons_of_mem _ hE, hsub⟩
      rcases hex with ⟨D, hD, hsub⟩
      exact (hd.1 D hD).mono (B.clipHi_open_subset i c hc) hsub
    · exact ih hd.2

def clipLo (L : BoxList n) (i : Fin n) (c : ℝ) : BoxList n :=
  ⟨clipLoList i c L.boxes, clipLoList_pairwise i c L.disj⟩

def clipHi (L : BoxList n) (i : Fin n) (c : ℝ) : BoxList n :=
  ⟨clipHiList i c L.boxes, clipHiList_pairwise i c L.disj⟩

theorem clipLo_vol (L : BoxList n) (i : Fin n) (c : ℝ) :
    (L.clipLo i c).vol = (L.boxes.map fun B => B.volLo i c).sum := by
  cases L with | mk bs hd =>
  induction bs with
  | nil => simp [clipLo, clipLoList, vol]
  | cons B bs ih =>
    rw [List.pairwise_cons] at hd
    simp only [clipLo, clipLoList, vol, List.map_cons, List.sum_cons, Box.volLo]
    split_ifs with hc
    · simp only [List.map_cons, List.sum_cons]; exact congrArg _ (ih hd.2)
    · rw [zero_add]; exact ih hd.2

theorem clipHi_vol (L : BoxList n) (i : Fin n) (c : ℝ) :
    (L.clipHi i c).vol = (L.boxes.map fun B => B.volHi i c).sum := by
  cases L with | mk bs hd =>
  induction bs with
  | nil => simp [clipHi, clipHiList, vol]
  | cons B bs ih =>
    rw [List.pairwise_cons] at hd
    simp only [clipHi, clipHiList, vol, List.map_cons, List.sum_cons, Box.volHi]
    split_ifs with hc
    · simp only [List.map_cons, List.sum_cons]; exact congrArg _ (ih hd.2)
    · rw [zero_add]; exact ih hd.2

theorem clipLo_add_clipHi_vol (L : BoxList n) (i : Fin n) (c : ℝ) :
    (L.clipLo i c).vol + (L.clipHi i c).vol = L.vol := by
  rw [L.clipLo_vol, L.clipHi_vol]
  cases L with | mk bs hd =>
  induction bs with
  | nil => simp [vol]
  | cons B bs ih =>
    have hih := ih (List.pairwise_cons.mp hd).2
    simp only [List.map_cons, List.sum_cons, vol] at hih ⊢
    linarith [B.volLo_add_volHi i c, hih]

theorem clipLo_subset (L : BoxList n) (i : Fin n) (c : ℝ) :
    (L.clipLo i c).toSet ⊆ L.toSet ∩ {x | x i ≤ c} := by
  cases L with | mk bs hd =>
  induction bs with
  | nil => simp [clipLo, clipLoList, toSet]
  | cons B bs ih =>
    have hih := ih (List.pairwise_cons.mp hd).2
    intro x hx
    simp only [clipLo, clipLoList, toSet, mem_iUnion] at hx
    split_ifs at hx with hc
    · rcases hx with ⟨C, hC, hxC⟩
      rcases List.mem_cons.mp hC with rfl | hC'
      · have h := B.clipLo_subset i c hc hxC
        exact ⟨mem_iUnion₂.mpr ⟨B, List.mem_cons_self .., h.1⟩, h.2⟩
      · have h := hih (mem_iUnion₂.mpr ⟨C, hC', hxC⟩)
        rcases mem_iUnion₂.mp h.1 with ⟨D, hD, hxD⟩
        exact ⟨mem_iUnion₂.mpr ⟨D, List.mem_cons_of_mem _ hD, hxD⟩, h.2⟩
    · rcases hx with ⟨C, hC, hxC⟩
      have h := hih (mem_iUnion₂.mpr ⟨C, hC, hxC⟩)
      rcases mem_iUnion₂.mp h.1 with ⟨D, hD, hxD⟩
      exact ⟨mem_iUnion₂.mpr ⟨D, List.mem_cons_of_mem _ hD, hxD⟩, h.2⟩

theorem clipHi_subset (L : BoxList n) (i : Fin n) (c : ℝ) :
    (L.clipHi i c).toSet ⊆ L.toSet ∩ {x | c ≤ x i} := by
  cases L with | mk bs hd =>
  induction bs with
  | nil => simp [clipHi, clipHiList, toSet]
  | cons B bs ih =>
    have hih := ih (List.pairwise_cons.mp hd).2
    intro x hx
    simp only [clipHi, clipHiList, toSet, mem_iUnion] at hx
    split_ifs at hx with hc
    · rcases hx with ⟨C, hC, hxC⟩
      rcases List.mem_cons.mp hC with rfl | hC'
      · have h := B.clipHi_subset i c hc hxC
        exact ⟨mem_iUnion₂.mpr ⟨B, List.mem_cons_self .., h.1⟩, h.2⟩
      · have h := hih (mem_iUnion₂.mpr ⟨C, hC', hxC⟩)
        rcases mem_iUnion₂.mp h.1 with ⟨D, hD, hxD⟩
        exact ⟨mem_iUnion₂.mpr ⟨D, List.mem_cons_of_mem _ hD, hxD⟩, h.2⟩
    · rcases hx with ⟨C, hC, hxC⟩
      have h := hih (mem_iUnion₂.mpr ⟨C, hC, hxC⟩)
      rcases mem_iUnion₂.mp h.1 with ⟨D, hD, hxD⟩
      exact ⟨mem_iUnion₂.mpr ⟨D, List.mem_cons_of_mem _ hD, hxD⟩, h.2⟩

theorem continuous_clipLo_vol (L : BoxList n) (i : Fin n) :
    Continuous (fun c => (L.clipLo i c).vol) := by
  have heq : (fun c => (L.clipLo i c).vol) = fun c => (L.boxes.map fun B => B.volLo i c).sum :=
    funext fun c => L.clipLo_vol i c
  rw [heq]
  induction L.boxes with
  | nil => simpa using continuous_const
  | cons B bs ih =>
    have hstep : (fun c => ((B :: bs).map fun C => C.volLo i c).sum) =
        fun c => B.volLo i c + (bs.map fun C => C.volLo i c).sum := by
      ext c; simp
    rw [hstep]
    exact (B.continuous_volLo i).add ih

theorem exists_split_vol (L : BoxList n) (hL : L.boxes ≠ []) (i : Fin n)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ t : ℝ, (L.clipLo i t).vol = θ * L.vol ∧ (L.clipHi i t).vol = (1 - θ) * L.vol := by
  let a := (L.boxes.map fun B => B.lo i).foldr min ((L.boxes.head hL).lo i)
  let b := (L.boxes.map fun B => B.hi i).foldr max ((L.boxes.head hL).hi i)
  have ha : ∀ B ∈ L.boxes, a ≤ B.lo i := by
    intro B hB
    have : ∀ (l : List (Box n)) (m : ℝ), B ∈ l → (l.map fun C => C.lo i).foldr min m ≤ B.lo i := by
      intro l m hl
      induction l with
      | nil => cases hl
      | cons C cs ih =>
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hl')
    exact this L.boxes _ hB
  have hb : ∀ B ∈ L.boxes, B.hi i ≤ b := by
    intro B hB
    have : ∀ (l : List (Box n)) (m : ℝ), B ∈ l → B.hi i ≤ (l.map fun C => C.hi i).foldr max m := by
      intro l m hl
      induction l with
      | nil => cases hl
      | cons C cs ih =>
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact le_max_left _ _
        · exact (ih hl').trans (le_max_right _ _)
    exact this L.boxes _ hB
  have hab : a ≤ b :=
    (ha _ (List.head_mem hL)).trans ((L.boxes.head hL).lt i).le |>.trans (hb _ (List.head_mem hL))
  have hfa : (L.clipLo i a).vol = 0 := by
    rw [L.clipLo_vol]
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
    rw [Box.volLo, dite_eq_right (not_lt.mpr (ha B hB))]
  have hfb : (L.clipLo i b).vol = L.vol := by
    have hhi : (L.clipHi i b).vol = 0 := by
      rw [L.clipHi_vol]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
      rw [Box.volHi, dite_eq_right (not_lt.mpr (hb B hB))]
    linarith [L.clipLo_add_clipHi_vol i b]
  have hvp := L.vol_pos_of_nonempty hL
  have hmem : θ * L.vol ∈ Icc ((L.clipLo i a).vol) ((L.clipLo i b).vol) := by
    rw [hfa, hfb]
    exact ⟨by positivity, by nlinarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab (L.continuous_clipLo_vol i).continuousOn hmem
  exact ⟨t, ht, by linarith [L.clipLo_add_clipHi_vol i t]⟩

theorem volume_hyperplane_zero (i : Fin n) (c : ℝ) :
    volume {x : Fin n → ℝ | x i = c} = 0 := by
  have heq : {x : Fin n → ℝ | x i = c} = Set.pi univ (fun j => if j = i then {c} else univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro h j; split_ifs with hj
      · subst hj; exact h
      · trivial
    · intro h; simpa using h i
  rw [heq]
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem exists_cut_of_ge_two (L : BoxList n) (h2 : 2 ≤ L.boxes.length) :
    ∃ (i : Fin n) (c : ℝ),
      (L.clipLo i c).boxes.length < L.boxes.length ∧
      (L.clipHi i c).boxes.length < L.boxes.length ∧
      (L.clipLo i c).boxes ≠ [] ∧ (L.clipHi i c).boxes ≠ [] := by
  have hne : L.boxes ≠ [] := by intro h; simp [h] at h2
  rcases List.exists_cons_of_ne_nil hne with ⟨P, bs, hcons⟩
  have hbs : bs ≠ [] := by intro h; subst h; simp [hcons] at h2
  rcases List.exists_cons_of_ne_nil hbs with ⟨Q, cs, hcs⟩
  have hdisj : Disjoint P.openSet Q.openSet := by
    have hd := L.disj
    rw [hcons, hcs, List.pairwise_cons] at hd
    exact hd.1 Q (List.mem_cons_self ..)
  obtain ⟨i, hsep⟩ := Box.disjoint_open_sep hdisj
  have hPmem : P ∈ L.boxes := by simp [hcons]
  have hQmem : Q ∈ L.boxes := by simp [hcons, hcs]
  have hcheck : ∀ {X Y : Box n}, X ∈ L.boxes → Y ∈ L.boxes → X.hi i ≤ Y.lo i →
      (L.clipLo i (X.hi i)).boxes.length < L.boxes.length ∧
      (L.clipHi i (X.hi i)).boxes.length < L.boxes.length ∧
      (L.clipLo i (X.hi i)).boxes ≠ [] ∧ (L.clipHi i (X.hi i)).boxes ≠ [] := by
    intro X Y hX hY hXY
    refine ⟨clipLoList_length_lt i (X.hi i) hY hXY,
      clipHiList_length_lt i (X.hi i) hX le_rfl, ?_, ?_⟩
    · intro hempty
      have hv : (L.clipLo i (X.hi i)).vol = 0 := by simp [vol, hempty]
      have hXv : 0 < X.volLo i (X.hi i) := by rw [Box.volLo, dite_eq_left (X.lt i)]; exact Box.vol_pos _
      have hle : X.volLo i (X.hi i) ≤ (L.clipLo i (X.hi i)).vol := by
        rw [L.clipLo_vol]
        exact List.single_le_sum (fun x hx => by
          rcases List.mem_map.mp hx with ⟨C, _, rfl⟩
          by_cases hc : C.lo i < X.hi i
          · rw [Box.volLo, dite_eq_left hc]; exact (Box.vol_pos _).le
          · rw [Box.volLo, dite_eq_right hc]) _ (List.mem_map_of_mem hX)
      linarith
    · intro hempty
      have hv : (L.clipHi i (X.hi i)).vol = 0 := by simp [vol, hempty]
      have hYv : 0 < Y.volHi i (X.hi i) := by
        rw [Box.volHi, dite_eq_left (lt_of_le_of_lt hXY (Y.lt i))]; exact Box.vol_pos _
      have hle : Y.volHi i (X.hi i) ≤ (L.clipHi i (X.hi i)).vol := by
        rw [L.clipHi_vol]
        exact List.single_le_sum (fun x hx => by
          rcases List.mem_map.mp hx with ⟨C, _, rfl⟩
          by_cases hc : X.hi i < C.hi i
          · rw [Box.volHi, dite_eq_left hc]; exact (Box.vol_pos _).le
          · rw [Box.volHi, dite_eq_right hc]) _ (List.mem_map_of_mem hY)
      linarith
  rcases hsep with hPQ | hQP
  · exact ⟨i, P.hi i, hcheck hPmem hQmem hPQ⟩
  · exact ⟨i, Q.hi i, hcheck hQmem hPmem hQP⟩

theorem halfspace_split (S : Set (Fin n → ℝ)) (i : Fin n) (s : ℝ) :
    volume (S ∩ {x | x i ≤ s}) + volume (S ∩ {x | s ≤ x i}) ≤ volume S := by
  have hm : MeasurableSet {x : Fin n → ℝ | x i ≤ s} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  have h1 : volume (S ∩ {x | x i ≤ s}) + volume (S \ {x | x i ≤ s}) = volume S :=
    measure_inter_add_sdiff S hm
  have h2 : volume (S ∩ {x | s ≤ x i}) ≤ volume (S \ {x | x i ≤ s}) := by
    have hsub : S ∩ {x | s ≤ x i} ⊆ (S \ {x | x i ≤ s}) ∪ {x | x i = s} := by
      intro x ⟨hxS, hxs⟩
      rcases (show s ≤ x i from hxs).eq_or_lt with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl ⟨hxS, not_le.mpr hlt⟩
    calc
      volume (S ∩ {x | s ≤ x i})
          ≤ volume ((S \ {x | x i ≤ s}) ∪ {x : Fin n → ℝ | x i = s}) := measure_mono hsub
      _ ≤ volume (S \ {x | x i ≤ s}) + volume {x : Fin n → ℝ | x i = s} := measure_union_le _ _
      _ = volume (S \ {x | x i ≤ s}) := by rw [volume_hyperplane_zero, add_zero]
  calc
    volume (S ∩ {x | x i ≤ s}) + volume (S ∩ {x | s ≤ x i})
        ≤ volume (S ∩ {x | x i ≤ s}) + volume (S \ {x | x i ≤ s}) := add_le_add le_rfl h2
    _ = volume S := h1

/-- Hadwiger–Ohmann Brunn–Minkowski inequality for finite collections of boxes. -/
theorem brunn_minkowski_aux (hn : 0 < n) :
    ∀ k : ℕ, ∀ A B : BoxList n, A.boxes.length + B.boxes.length ≤ k →
      A.boxes ≠ [] → B.boxes ≠ [] →
      ENNReal.ofReal ((A.vol ^ ((n : ℝ)⁻¹) + B.vol ^ ((n : ℝ)⁻¹)) ^ n) ≤
        volume (A.toSet + B.toSet) := by
  intro k
  induction k with
  | zero =>
    intro A B hk hA _
    have := List.length_pos_iff.mpr hA
    omega
  | succ k ih =>
    intro A B hk hA hB
    have hstep : ∀ (X Y : BoxList n), X.boxes.length + Y.boxes.length ≤ k + 1 →
        X.boxes ≠ [] → 2 ≤ Y.boxes.length →
        ENNReal.ofReal ((X.vol ^ ((n : ℝ)⁻¹) + Y.vol ^ ((n : ℝ)⁻¹)) ^ n) ≤
          volume (X.toSet + Y.toSet) := by
      intro X Y hXY hX hY2
      have hY : Y.boxes ≠ [] := by intro h; simp [h] at hY2
      obtain ⟨i, c, hLo_lt, hHi_lt, hLo_ne, hHi_ne⟩ := Y.exists_cut_of_ge_two hY2
      let Y1 := Y.clipLo i c
      let Y2 := Y.clipHi i c
      have hYpos := Y.vol_pos_of_nonempty hY
      have hY1pos := Y1.vol_pos_of_nonempty hLo_ne
      have hY2pos := Y2.vol_pos_of_nonempty hHi_ne
      have hsumY : Y1.vol + Y2.vol = Y.vol := Y.clipLo_add_clipHi_vol i c
      let θ := Y1.vol / Y.vol
      have hθ0 : 0 < θ := div_pos hY1pos hYpos
      have hθ1 : θ < 1 := (div_lt_one hYpos).mpr (by linarith)
      obtain ⟨t, ht1, ht2⟩ := X.exists_split_vol hX i hθ0 hθ1
      let X1 := X.clipLo i t
      let X2 := X.clipHi i t
      have hXpos := X.vol_pos_of_nonempty hX
      have hX1ne : X1.boxes ≠ [] := by
        intro h; have h0 : X1.vol = 0 := by simp [vol, h]
        have : 0 < θ * X.vol := mul_pos hθ0 hXpos
        linarith
      have hX2ne : X2.boxes ≠ [] := by
        intro h; have h0 : X2.vol = 0 := by simp [vol, h]
        have : 0 < (1 - θ) * X.vol := mul_pos (sub_pos.mpr hθ1) hXpos
        linarith
      have hIH1 := ih X1 Y1 (by
        have h1 := clipLoList_length_le i t X.boxes
        change (clipLoList i t X.boxes).length + (Y.clipLo i c).boxes.length ≤ k
        omega) hX1ne hLo_ne
      have hIH2 := ih X2 Y2 (by
        have h1 := clipHiList_length_le i t X.boxes
        change (clipHiList i t X.boxes).length + (Y.clipHi i c).boxes.length ≤ k
        omega) hX2ne hHi_ne
      have hsub1 : X1.toSet + Y1.toSet ⊆ (X.toSet + Y.toSet) ∩ {x | x i ≤ t + c} := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        have hx' := X.clipLo_subset i t hx
        have hy' := Y.clipLo_subset i c hy
        exact ⟨⟨x, hx'.1, y, hy'.1, rfl⟩, show (x + y) i ≤ t + c from add_le_add hx'.2 hy'.2⟩
      have hsub2 : X2.toSet + Y2.toSet ⊆ (X.toSet + Y.toSet) ∩ {x | t + c ≤ x i} := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        have hx' := X.clipHi_subset i t hx
        have hy' := Y.clipHi_subset i c hy
        exact ⟨⟨x, hx'.1, y, hy'.1, rfl⟩, show t + c ≤ (x + y) i from add_le_add hx'.2 hy'.2⟩
      have hY1eq : Y1.vol = θ * Y.vol := (div_mul_cancel₀ Y1.vol hYpos.ne').symm
      have hY2eq : Y2.vol = (1 - θ) * Y.vol := by linarith
      have hscale : ∀ {α : ℝ}, 0 < α →
          ((α * X.vol) ^ ((n : ℝ)⁻¹) + (α * Y.vol) ^ ((n : ℝ)⁻¹)) ^ n =
            α * (X.vol ^ ((n : ℝ)⁻¹) + Y.vol ^ ((n : ℝ)⁻¹)) ^ n := by
        intro α hα
        rw [Real.mul_rpow hα.le hXpos.le, Real.mul_rpow hα.le hYpos.le, ← mul_add, mul_pow,
          ← Real.rpow_natCast (α ^ ((n : ℝ)⁻¹)), ← Real.rpow_mul hα.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
      have heq1 : (X1.vol ^ ((n : ℝ)⁻¹) + Y1.vol ^ ((n : ℝ)⁻¹)) ^ n =
          θ * (X.vol ^ ((n : ℝ)⁻¹) + Y.vol ^ ((n : ℝ)⁻¹)) ^ n := by
        rw [ht1, hY1eq, hscale hθ0]
      have heq2 : (X2.vol ^ ((n : ℝ)⁻¹) + Y2.vol ^ ((n : ℝ)⁻¹)) ^ n =
          (1 - θ) * (X.vol ^ ((n : ℝ)⁻¹) + Y.vol ^ ((n : ℝ)⁻¹)) ^ n := by
        rw [ht2, hY2eq, hscale (sub_pos.mpr hθ1)]
      calc
        ENNReal.ofReal ((X.vol ^ ((n : ℝ)⁻¹) + Y.vol ^ ((n : ℝ)⁻¹)) ^ n)
            = ENNReal.ofReal ((X1.vol ^ ((n : ℝ)⁻¹) + Y1.vol ^ ((n : ℝ)⁻¹)) ^ n +
                (X2.vol ^ ((n : ℝ)⁻¹) + Y2.vol ^ ((n : ℝ)⁻¹)) ^ n) := by
              rw [heq1, heq2]; congr 1; ring
        _ = ENNReal.ofReal ((X1.vol ^ ((n : ℝ)⁻¹) + Y1.vol ^ ((n : ℝ)⁻¹)) ^ n) +
              ENNReal.ofReal ((X2.vol ^ ((n : ℝ)⁻¹) + Y2.vol ^ ((n : ℝ)⁻¹)) ^ n) :=
              ENNReal.ofReal_add
                (pow_nonneg (add_nonneg (Real.rpow_nonneg X1.vol_nonneg _) (Real.rpow_nonneg Y1.vol_nonneg _)) n)
                (pow_nonneg (add_nonneg (Real.rpow_nonneg X2.vol_nonneg _) (Real.rpow_nonneg Y2.vol_nonneg _)) n)
        _ ≤ volume (X1.toSet + Y1.toSet) + volume (X2.toSet + Y2.toSet) := add_le_add hIH1 hIH2
        _ ≤ volume ((X.toSet + Y.toSet) ∩ {x | x i ≤ t + c}) +
              volume ((X.toSet + Y.toSet) ∩ {x | t + c ≤ x i}) :=
              add_le_add (measure_mono hsub1) (measure_mono hsub2)
        _ ≤ volume (X.toSet + Y.toSet) := halfspace_split _ i (t + c)
    by_cases hB2 : 2 ≤ B.boxes.length
    · exact hstep A B hk hA hB2
    · by_cases hA2 : 2 ≤ A.boxes.length
      · have h := hstep B A (by omega) hB hA2
        rwa [add_comm B.toSet A.toSet, add_comm (B.vol ^ _)] at h
      · have hA1 : A.boxes.length = 1 := by have := List.length_pos_iff.mpr hA; omega
        have hB1 : B.boxes.length = 1 := by have := List.length_pos_iff.mpr hB; omega
        rcases List.length_eq_one_iff.mp hA1 with ⟨P, hP⟩
        rcases List.length_eq_one_iff.mp hB1 with ⟨Q, hQ⟩
        have hvolA : A.vol = P.vol := by simp [vol, hP]
        have hvolB : B.vol = Q.vol := by simp [vol, hQ]
        have hsetA : A.toSet = P.toSet := by simp [toSet, hP]
        have hsetB : B.toSet = Q.toSet := by simp [toSet, hQ]
        rw [hvolA, hvolB, hsetA, hsetB]
        have hpow : (P.vol ^ ((n : ℝ)⁻¹) + Q.vol ^ ((n : ℝ)⁻¹)) ^ n ≤ (P.add Q).vol := by
          have h1 := Box.bm_single hn P Q
          have h2 := pow_le_pow_left₀
            (add_nonneg (Real.rpow_nonneg P.vol_pos.le _) (Real.rpow_nonneg Q.vol_pos.le _)) h1 n
          conv_rhs at h2 =>
            rw [← Real.rpow_natCast, ← Real.rpow_mul (P.add Q).vol_pos.le,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
          exact h2
        calc
          ENNReal.ofReal ((P.vol ^ ((n : ℝ)⁻¹) + Q.vol ^ ((n : ℝ)⁻¹)) ^ n)
              ≤ ENNReal.ofReal (P.add Q).vol := ENNReal.ofReal_le_ofReal hpow
          _ = volume (P.add Q).toSet := (P.add Q).volume_toSet.symm
          _ ≤ volume (P.toSet + Q.toSet) := measure_mono (P.add_subset Q)

theorem brunn_minkowski_self (hn : 0 < n) (A : BoxList n) (hA : A.boxes ≠ []) :
    (2 : ℝ≥0∞) ^ n * volume A.toSet ≤ volume (A.toSet + (-A.toSet)) := by
  have h := brunn_minkowski_aux hn (A.boxes.length + A.neg.boxes.length) A A.neg le_rfl hA
    (by simp [neg, hA])
  rw [A.neg_vol, A.neg_toSet, ← two_mul, mul_pow, ← Real.rpow_natCast (A.vol ^ _),
    ← Real.rpow_mul A.vol_nonneg, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ← A.volume_toSet] at h
  exact h

end BoxList

/-- Dyadic cube of side length `ε > 0` indexed by `z : Fin n → ℤ`. -/
def gridBox (ε : ℝ) (hε : 0 < ε) (z : Fin n → ℤ) : Box n where
  lo i := (z i : ℝ) * ε
  hi i := ((z i : ℝ) + 1) * ε
  lt i := by nlinarith

theorem gridBox_disjoint {ε : ℝ} (hε : 0 < ε) {z w : Fin n → ℤ} (hne : z ≠ w) :
    Disjoint (gridBox ε hε z).openSet (gridBox ε hε w).openSet := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ w i := Function.ne_iff.mp hne
  refine Set.disjoint_left.mpr fun x hxz hxw => ?_
  have hz := hxz i (mem_univ i)
  have hw := hxw i (mem_univ i)
  simp only [gridBox, mem_Ioo] at hz hw
  have h1 : (z i : ℝ) < (w i : ℝ) + 1 := by nlinarith
  have h2 : (w i : ℝ) < (z i : ℝ) + 1 := by nlinarith
  have hz1 : z i < w i + 1 := by exact_mod_cast h1
  have hw1 : w i < z i + 1 := by exact_mod_cast h2
  omega

/-- Every bounded nonempty set in `V n` satisfies the Euclidean isodiametric inequality. -/
theorem volume_le_isodiametric (n : ℕ) (S : Set (V n)) :
    volume S ≤ ENNReal.ofReal (omega n / 2 ^ n) * (Metric.ediam S) ^ (n : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  rcases eq_or_ne (Metric.ediam S) ⊤ with htop | hfin
  · by_cases hn0 : n = 0
    · subst hn0
      have hdiam : Metric.ediam S = 0 := by
        rw [Metric.ediam_eq_zero_iff]
        intro x _ y _
        exact Subsingleton.elim x y
      exact absurd (htop.symm.trans hdiam) ENNReal.top_ne_zero
    · have hpos : 0 < ENNReal.ofReal (omega n / 2 ^ n) := by
        apply ENNReal.ofReal_pos.mpr
        unfold omega
        have : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
        positivity
      rw [htop, ENNReal.top_rpow_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)),
        ENNReal.mul_top hpos.ne']
      exact le_top
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : omega 0 / 2 ^ 0 = 1 := by unfold omega; simp
    rw [h1, Nat.cast_zero, ENNReal.rpow_zero, mul_one, ENNReal.ofReal_one]
    calc
      volume S ≤ volume (univ : Set (V 0)) := measure_mono (subset_univ _)
      _ = 1 := by
        let me0 : MeasurableEquiv (V 0) (Fin 0 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm
        have hmp0 : MeasurePreserving me0 volume volume := PiLp.volume_preserving_ofLp (Fin 0)
        have hpre := hmp0.measure_preimage_equiv (univ : Set (Fin 0 → ℝ))
        rw [Set.preimage_univ] at hpre
        rw [hpre]
        change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
        rw [← Set.pi_univ, Measure.pi_pi]
        simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  -- Let D = diam S; transfer to Fin n → ℝ via the measure-preserving equiv
  set D : ℝ := (Metric.ediam S).toReal
  have hD_nonneg : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_eq : ENNReal.ofReal D = Metric.ediam S := ENNReal.ofReal_toReal hfin
  have hbound : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact (ENNReal.ofReal_le_ofReal_iff hD_nonneg).mp
      (by rw [hD_eq, ← edist_dist]; exact Metric.edist_le_ediam_of_mem hx hy)
  -- For any ε > 0, cover S by finitely many ε-grid boxes in Fin n → ℝ
  classical
  let e : MeasurableEquiv (V n) (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have hstep : ∀ ε : ℝ, 0 < ε →
      (2 : ℝ≥0∞) ^ n * volume S ≤ volume (closedBall (0 : V n) (D + 2 * Real.sqrt n * ε)) := by
    intro ε hε
    obtain ⟨x₀, hx₀⟩ := hne
    have hR : ∀ x ∈ S, ∀ i : Fin n, |x i - x₀ i| ≤ D := fun x hx i =>
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - x₀) i).trans (hbound x hx x₀ hx₀)
    let M : ℤ := ⌈(‖x₀‖ + D) / ε⌉ + 2
    let I : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M
    let J : Finset (Fin n → ℤ) := I.filter fun z => (e '' S ∩ (gridBox ε hε z).toSet).Nonempty
    have hcover : e '' S ⊆ ⋃ z ∈ J, (gridBox ε hε z).toSet := by
      rintro _ ⟨x, hx, rfl⟩
      let z : Fin n → ℤ := fun i => ⌊x i / ε⌋
      have hzI : z ∈ I := by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hx0 : |x₀ i| ≤ ‖x₀‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x₀ i
        have hxi : |x i| ≤ ‖x₀‖ + D := by
          have := hR x hx i
          have htri : |x i| ≤ |x i - x₀ i| + |x₀ i| := by
            simpa only [sub_add_cancel] using abs_add_le (x i - x₀ i) (x₀ i)
          linarith
        have hdiv : |x i / ε| ≤ (‖x₀‖ + D) / ε := by
          rw [abs_div, abs_of_pos hε]; exact div_le_div_of_nonneg_right hxi hε.le
        have hceil : (‖x₀‖ + D) / ε ≤ (⌈(‖x₀‖ + D) / ε⌉ : ℝ) := Int.le_ceil _
        have hfl1 : (z i : ℝ) ≤ x i / ε := Int.floor_le _
        have hfl2 : x i / ε - 1 < (z i : ℝ) := Int.sub_one_lt_floor _
        have hlo : (-M : ℝ) ≤ (z i : ℝ) := by
          have h1 : -((‖x₀‖ + D) / ε) ≤ x i / ε := (abs_le.mp hdiv).1
          have h2 : (-M : ℝ) = -(⌈(‖x₀‖ + D) / ε⌉ : ℝ) - 2 := by simp [M]; ring
          linarith
        have hhi : (z i : ℝ) ≤ (M : ℝ) := by
          have h1 : x i / ε ≤ (‖x₀‖ + D) / ε := (abs_le.mp hdiv).2
          have h2 : (M : ℝ) = (⌈(‖x₀‖ + D) / ε⌉ : ℝ) + 2 := by simp [M]
          linarith
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      have hxin : e x ∈ (gridBox ε hε z).toSet := fun i _ => by
        simp only [gridBox, mem_Icc, e, MeasurableEquiv.coe_toLp_symm]
        have h1 : (z i : ℝ) ≤ x i / ε := Int.floor_le _
        have h2 : x i / ε ≤ (z i : ℝ) + 1 := (Int.lt_floor_add_one _).le
        exact ⟨(le_div_iff₀ hε).mp h1, (div_le_iff₀ hε).mp h2⟩
      have hzJ : z ∈ J := Finset.mem_filter.mpr ⟨hzI, ⟨e x, ⟨⟨x, hx, rfl⟩, hxin⟩⟩⟩
      exact mem_iUnion₂.mpr ⟨z, hzJ, hxin⟩
    let L : BoxList n :=
      { boxes := J.toList.map (gridBox ε hε)
        disj := by
          rw [List.pairwise_map]
          exact J.nodup_toList.imp fun hne => gridBox_disjoint hε hne }
    have hLne : L.boxes ≠ [] := by
      intro hempty
      have hJ : J = ∅ := by
        have := List.map_eq_nil_iff.mp hempty
        exact Finset.toList_eq_nil.mp this
      have hcov := hcover ⟨x₀, hx₀, rfl⟩
      simp [hJ] at hcov
    have hLset : L.toSet = ⋃ z ∈ J, (gridBox ε hε z).toSet := by
      ext y
      simp only [BoxList.toSet, L, mem_iUnion, List.mem_map, Finset.mem_toList]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ => ⟨z, hz, hy⟩, fun ⟨z, hz, hy⟩ => ⟨_, ⟨z, hz, rfl⟩, hy⟩⟩
    have hvolS : volume S ≤ volume L.toSet := by
      calc
        volume S = volume (e ⁻¹' (e '' S)) := by rw [e.preimage_image]
        _ = volume (e '' S) := hmp.measure_preimage_equiv (e '' S)
        _ ≤ volume L.toSet := measure_mono (hLset ▸ hcover)
    have hsum_sub : L.toSet + (-L.toSet) ⊆ e '' closedBall (0 : V n) (D + 2 * Real.sqrt n * ε) := by
      rintro w ⟨u, hu, v, hv, rfl⟩
      rw [hLset, mem_iUnion₂] at hu
      rcases hu with ⟨z1, hz1, huz1⟩
      rw [Set.mem_neg, hLset, mem_iUnion₂] at hv
      rcases hv with ⟨z2, hz2, hvz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨_, ⟨x1, hx1, rfl⟩, hx1z1⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨_, ⟨x2, hx2, rfl⟩, hx2z2⟩
      refine ⟨e.symm (u + v), ?_, by simp⟩
      rw [mem_closedBall_zero_iff]
      have hdiff1 : ‖e.symm u - x1‖ ≤ Real.sqrt n * ε := by
        rw [EuclideanSpace.norm_eq]
        have hsq : ∑ i : Fin n, ‖(e.symm u - x1) i‖ ^ 2 ≤ n * ε ^ 2 := by
          calc
            ∑ i : Fin n, ‖(e.symm u - x1) i‖ ^ 2
                ≤ ∑ _i : Fin n, ε ^ 2 := Finset.sum_le_sum fun i _ => by
                  have h1 := huz1 i (mem_univ i)
                  have h2 := hx1z1 i (mem_univ i)
                  simp only [gridBox, mem_Icc, e, MeasurableEquiv.coe_toLp_symm] at h1 h2
                  have hsub_i : (e.symm u - x1) i = u i - x1 i := rfl
                  rw [hsub_i, Real.norm_eq_abs, sq_abs]
                  have hab : |u i - x1 i| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
                  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
            _ = n * ε ^ 2 := by simp
        calc
          Real.sqrt (∑ i : Fin n, ‖(e.symm u - x1) i‖ ^ 2)
              ≤ Real.sqrt (n * ε ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt n * ε := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hε.le]
      have hdiff2 : ‖e.symm (-v) - x2‖ ≤ Real.sqrt n * ε := by
        rw [EuclideanSpace.norm_eq]
        have hsq : ∑ i : Fin n, ‖(e.symm (-v) - x2) i‖ ^ 2 ≤ n * ε ^ 2 := by
          calc
            ∑ i : Fin n, ‖(e.symm (-v) - x2) i‖ ^ 2
                ≤ ∑ _i : Fin n, ε ^ 2 := Finset.sum_le_sum fun i _ => by
                  have h1 := hvz2 i (mem_univ i)
                  have h2 := hx2z2 i (mem_univ i)
                  simp only [gridBox, mem_Icc, e, MeasurableEquiv.coe_toLp_symm] at h1 h2
                  have hsub_i : (e.symm (-v) - x2) i = (-v) i - x2 i := rfl
                  rw [hsub_i, Real.norm_eq_abs, sq_abs]
                  have hab : |(-v) i - x2 i| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
                  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
            _ = n * ε ^ 2 := by simp
        calc
          Real.sqrt (∑ i : Fin n, ‖(e.symm (-v) - x2) i‖ ^ 2)
              ≤ Real.sqrt (n * ε ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt n * ε := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hε.le]
      have hdecomp : e.symm (u + v) = (e.symm u - x1) + (x1 - x2) - (e.symm (-v) - x2) := by
        ext i
        change u i + v i = (u i - x1 i) + (x1 i - x2 i) - (-v i - x2 i)
        ring
      rw [hdecomp]
      have htri1 := norm_sub_le ((e.symm u - x1) + (x1 - x2)) (e.symm (-v) - x2)
      have htri2 := norm_add_le (e.symm u - x1) (x1 - x2)
      linarith [hbound x1 hx1 x2 hx2]
    calc
      (2 : ℝ≥0∞) ^ n * volume S ≤ (2 : ℝ≥0∞) ^ n * volume L.toSet := by gcongr
      _ ≤ volume (L.toSet + (-L.toSet)) := L.brunn_minkowski_self hn hLne
      _ ≤ volume (e '' closedBall (0 : V n) (D + 2 * Real.sqrt n * ε)) := measure_mono hsum_sub
      _ = volume (closedBall (0 : V n) (D + 2 * Real.sqrt n * ε)) := by
        rw [← hmp.measure_preimage_equiv, e.preimage_image]
  -- Let ε → 0+ in the closedBall volume formula
  have homega_eq : √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) = omega n := by
    unfold omega
    rw [add_comm (1 : ℝ) ((n : ℝ) / 2), Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ _),
      ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hball_vol : ∀ r : ℝ, 0 ≤ r →
      volume (closedBall (0 : V n) r) = ENNReal.ofReal (omega n * r ^ n) := by
    intro r hr
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, homega_eq,
      ENNReal.ofReal_mul (by unfold omega; have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (n : ℝ) / 2); positivity),
      ENNReal.ofReal_pow hr, mul_comm]
  have hle_all : ∀ ε : ℝ, 0 < ε →
      (2 : ℝ≥0∞) ^ n * volume S ≤ ENNReal.ofReal (omega n * (D + 2 * Real.sqrt n * ε) ^ n) := by
    intro ε hε
    rw [← hball_vol (D + 2 * Real.sqrt n * ε) (by positivity)]
    exact hstep ε hε
  have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal (omega n * (D + 2 * Real.sqrt n * ε) ^ n))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (omega n * D ^ n))) := by
    have hc : Continuous (fun ε : ℝ => ENNReal.ofReal (omega n * (D + 2 * Real.sqrt n * ε) ^ n)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : (2 : ℝ≥0∞) ^ n * volume S ≤ ENNReal.ofReal (omega n * D ^ n) :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => hle_all ε hε)
  have h2pos : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have h2top : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hmul_le : (2 : ℝ≥0∞) ^ n * volume S ≤
      (2 : ℝ≥0∞) ^ n * (ENNReal.ofReal (omega n / 2 ^ n) * (Metric.ediam S) ^ (n : ℝ)) := by
    calc
      (2 : ℝ≥0∞) ^ n * volume S ≤ ENNReal.ofReal (omega n * D ^ n) := hlim
      _ = (2 : ℝ≥0∞) ^ n * (ENNReal.ofReal (omega n / 2 ^ n) * (Metric.ediam S) ^ (n : ℝ)) := by
        have hω_nn : 0 ≤ omega n := by
          unfold omega
          have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (n : ℝ) / 2)
          positivity
        have h2pow : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        rw [← hD_eq, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hD_nonneg, h2pow,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h2r : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
        field_simp
  exact (ENNReal.mul_le_mul_iff_right h2pos h2top).mp hmul_le

/-- Lower bound: `volume ≤ (omega n / 2^n) • μH[n]` on `V n`. -/
theorem volume_le_scaled_hausdorff (n : ℕ) :
    (volume : Measure (V n)) ≤
      ENNReal.ofReal (omega n / 2 ^ n) • (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) := by
  intro S
  rw [smul_apply, smul_eq_mul]
  have hle : volume ≤ (ENNReal.ofReal (omega n / 2 ^ n) •
      (Measure.hausdorffMeasure (n : ℝ) : Measure (V n))) := by
    have hpos : 0 < ENNReal.ofReal (omega n / 2 ^ n) := by
      apply ENNReal.ofReal_pos.mpr
      unfold omega
      have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (n : ℝ) / 2)
      positivity
    have hfin : ENNReal.ofReal (omega n / 2 ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmu : (ENNReal.ofReal (omega n / 2 ^ n))⁻¹ • (volume : Measure (V n)) ≤
        Measure.hausdorffMeasure (n : ℝ) := by
      refine Measure.le_hausdorffMeasure _ _ ⊤ ENNReal.coe_lt_top fun t _ => ?_
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hpos.ne' hfin]
      exact volume_le_isodiametric n t
    intro A
    have := hmu A
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hpos.ne' hfin] at this
    simpa [smul_apply] using this
  exact hle S

/-- Besicovitch upper bound: `μH[n] (ball 0 1) ≤ (2^n / omega n) * volume (ball 0 1)` for `n > 0`. -/
private theorem hausdorff_ball_le {n : ℕ} (hn : 0 < n) :
    (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) (ball (0 : V n) 1) ≤
      ENNReal.ofReal (2 ^ n / omega n) * volume (ball (0 : V n) 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hω_pos : 0 < omega n := by
    unfold omega
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (n : ℝ) / 2)
    positivity
  have hhaar : Measure.IsAddHaarMeasure (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) := by
    have hf : Module.finrank ℝ (V n) = n := finrank_euclideanSpace_fin
    rw [← hf]
    infer_instance
  have hiSup_eq : ∀ s : Set (V n), (⨆ (_ : s.Nonempty), ediam s ^ (n : ℝ)) = ediam s ^ (n : ℝ) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr hn)]
    · simp [hne]
  have hediam_ball : ∀ (x : V n) {rad : ℝ}, 0 ≤ rad →
      ediam (closedBall x rad) ≤ ENNReal.ofReal (2 * rad) := by
    intro x rad hrad
    refine Metric.ediam_le_iff.mpr fun a ha b hb => ?_
    calc
      edist a b ≤ edist a x + edist x b := edist_triangle a x b
      _ = edist a x + edist b x := by rw [edist_comm x b]
      _ ≤ ENNReal.ofReal rad + ENNReal.ofReal rad :=
            add_le_add
              (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp ha))
              (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hb))
      _ = ENNReal.ofReal (2 * rad) := by rw [← ENNReal.ofReal_add hrad hrad, two_mul]
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ => ?_
  simp_rw [hiSup_eq]
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal (2 * ρ) ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | hδtop
    · exact ⟨1, one_pos, le_top⟩
    · have hdt : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
      refine ⟨δ.toReal / 4, by positivity, ?_⟩
      rw [show 2 * (δ.toReal / 4) = δ.toReal / 2 by ring]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ENNReal.ofReal_toReal hδtop).le
  let U : Set (V n) := ball (0 : V n) 1
  let R : V n → ℝ := fun x => min ρ ((1 - ‖x‖) / 2)
  have hR : ∀ x ∈ U, 0 < R x := fun x hx =>
    lt_min hρ_pos (by rw [mem_ball_zero_iff] at hx; linarith)
  obtain ⟨t, r, ht_count, ht_sub, hr_mem, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure (V n))
      (fun _ => univ) U (fun x _ d hd => ⟨d / 2, trivial, by positivity, by linarith⟩) R hR
  let N : Set (V n) := U \ ⋃ x ∈ t, closedBall x (r x)
  have hN_haus : (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) N = 0 := by
    have hrel := Measure.isAddLeftInvariant_eq_smul
      (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) (volume : Measure (V n))
    rw [hrel, smul_apply, hnull, smul_zero]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hN_iInf : (⨅ (c : ℕ → Set (V n)) (_ : N ⊆ ⋃ i, c i) (_ : ∀ i, ediam (c i) ≤ δ),
      ∑' i, ediam (c i) ^ (n : ℝ)) < ε := by
    have hle_N : (⨅ (c : ℕ → Set (V n)) (_ : N ⊆ ⋃ i, c i) (_ : ∀ i, ediam (c i) ≤ δ),
        ∑' i, ediam (c i) ^ (n : ℝ)) ≤ (Measure.hausdorffMeasure (n : ℝ)) N := by
      rw [Measure.hausdorffMeasure_apply]
      simp_rw [hiSup_eq]
      exact le_iSup₂_of_le δ hδ le_rfl
    exact hle_N.trans_lt (hN_haus.symm ▸ hε)
  simp only [iInf_lt_iff] at hN_iInf
  obtain ⟨c, hc_cov, hc_diam, hc_sum⟩ := hN_iInf
  have hball_sub : ∀ x ∈ t, closedBall x (r x) ⊆ U := by
    intro x hx y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have hxU := mem_ball_zero_iff.mp (ht_sub hx)
    have hr_lt : r x < (1 - ‖x‖) / 2 := (hr_mem x hx).2.2.trans_le (min_le_right _ _)
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
    linarith
  have hball_diam : ∀ x ∈ t, ediam (closedBall x (r x)) ≤ δ := by
    intro x hx
    have hr_le : r x ≤ ρ := (hr_mem x hx).2.2.le.trans (min_le_left _ _)
    calc
      ediam (closedBall x (r x)) ≤ ENNReal.ofReal (2 * r x) := hediam_ball x (hr_mem x hx).2.1.le
      _ ≤ ENNReal.ofReal (2 * ρ) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ δ := hρ_lt
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Set (V n),
      (∀ i, g i = ∅ ∨ ∃ x ∈ t, g i = closedBall x (r x)) ∧
      (⋃ x ∈ t, closedBall x (r x)) = ⋃ i, g i ∧
      (∑' i, ediam (g i) ^ (n : ℝ)) ≤ ∑' x : t, ediam (closedBall x.1 (r x.1)) ^ (n : ℝ) := by
    rcases t.eq_empty_or_nonempty with rfl | htne
    · refine ⟨fun _ => ∅, fun _ => Or.inl rfl, by simp, ?_⟩
      simp [ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr hn)]
    · have _ : Countable t := ht_count.to_subtype
      obtain ⟨e, he⟩ := exists_injective_nat t
      let g : ℕ → Set (V n) := fun i =>
        if h : ∃ x : t, e x = i then closedBall h.choose.1 (r h.choose.1) else ∅
      refine ⟨g, fun i => ?_, ?_, ?_⟩
      · dsimp only [g]; split_ifs with h
        · exact Or.inr ⟨h.choose.1, h.choose.2, rfl⟩
        · exact Or.inl rfl
      · ext y
        simp only [mem_iUnion, g]
        constructor
        · rintro ⟨x, hx, hy⟩
          refine ⟨e ⟨x, hx⟩, ?_⟩
          have hex : ∃ z : t, e z = e ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
          rw [dite_eq_left hex]
          have hch : hex.choose = ⟨x, hx⟩ := he hex.choose_spec
          rwa [hch]
        · rintro ⟨i, hi⟩
          split_ifs at hi with h
          · exact ⟨h.choose.1, h.choose.2, hi⟩
          · cases hi
      · have hle_sum : (∑' i : ℕ, ediam (g i) ^ (n : ℝ)) =
            ∑' x : t, ediam (g (e x)) ^ (n : ℝ) := by
          refine tsum_eq_tsum_of_ne_zero_bij (fun x => e x.1)
            (fun x y h => Subtype.ext (he h)) ?_ ?_
          · intro i hi
            simp only [Function.mem_support, ne_eq] at hi
            have hex : ∃ x : t, e x = i := by
              by_contra hno
              apply hi
              change ediam (g i) ^ (n : ℝ) = 0
              dsimp only [g]
              rw [dite_eq_right hno, ediam_empty, ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr hn)]
            obtain ⟨x, rfl⟩ := hex
            exact ⟨⟨x, hi⟩, rfl⟩
          · intro x; rfl
        rw [hle_sum]
        refine le_of_eq (tsum_congr fun x => ?_)
        dsimp only [g]
        have hex : ∃ z : t, e z = e x := ⟨x, rfl⟩
        rw [dite_eq_left hex, he hex.choose_spec]
  let f : ℕ → Set (V n) := fun k => if k % 2 = 0 then g (k / 2) else c (k / 2)
  have hf_cov : U ⊆ ⋃ k, f k := by
    intro y hy
    by_cases hmem : y ∈ ⋃ x ∈ t, closedBall x (r x)
    · rw [hg.2.1, mem_iUnion] at hmem
      rcases hmem with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨2 * i, by simp [f, hi]⟩
    · have hyN : y ∈ N := ⟨hy, hmem⟩
      rcases mem_iUnion.mp (hc_cov hyN) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨2 * i + 1, by
        have hmod : (2 * i + 1) % 2 = 1 := by omega
        have hdiv : (2 * i + 1) / 2 = i := by omega
        simp [f, hmod, hdiv, hi]⟩
  have hf_diam : ∀ k, ediam (f k) ≤ δ := by
    intro k
    dsimp only [f]
    split_ifs
    · rcases hg.1 (k / 2) with heq | ⟨x, hx, heq⟩
      · rw [heq, ediam_empty]; exact zero_le
      · rw [heq]; exact hball_diam x hx
    · exact hc_diam (k / 2)
  have hsplit_sum : (∑' k, ediam (f k) ^ (n : ℝ)) =
      (∑' i, ediam (g i) ^ (n : ℝ)) + (∑' i, ediam (c i) ^ (n : ℝ)) := by
    let a : ℕ → ℝ≥0∞ := fun k => if k % 2 = 0 then ediam (f k) ^ (n : ℝ) else 0
    let b : ℕ → ℝ≥0∞ := fun k => if k % 2 = 0 then 0 else ediam (f k) ^ (n : ℝ)
    have hadd : (fun k => ediam (f k) ^ (n : ℝ)) = fun k => a k + b k := by
      ext k; dsimp only [a, b]; split_ifs <;> simp
    have ha_eq : (∑' k, a k) = ∑' i, ediam (g i) ^ (n : ℝ) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun i => 2 * i.1)
        (fun x y h => Subtype.ext (by dsimp only at h; omega)) ?_ ?_
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        have hmod : k % 2 = 0 := by
          by_contra hne
          exact hk (by dsimp only [a]; rw [ite_eq_right hne])
        refine ⟨⟨k / 2, ?_⟩, by dsimp only; omega⟩
        simp only [Function.mem_support, ne_eq]
        simpa only [a, f, hmod, ↓reduceIte] using hk
      · intro i
        dsimp only [a, f]
        have h1 : (2 * i.1) % 2 = 0 := by omega
        have h2 : (2 * i.1) / 2 = i.1 := by omega
        rw [ite_eq_left h1, ite_eq_left h1, h2]
    have hb_eq : (∑' k, b k) = ∑' i, ediam (c i) ^ (n : ℝ) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun i => 2 * i.1 + 1)
        (fun x y h => Subtype.ext (by dsimp only at h; omega)) ?_ ?_
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        have hmod : k % 2 ≠ 0 := by
          intro heq
          exact hk (by dsimp only [b]; rw [ite_eq_left heq])
        refine ⟨⟨k / 2, ?_⟩, by dsimp only; omega⟩
        simp only [Function.mem_support, ne_eq]
        simpa only [b, f, hmod, ↓reduceIte] using hk
      · intro i
        dsimp only [b, f]
        have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * i.1 + 1) / 2 = i.1 := by omega
        rw [ite_eq_right h1, ite_eq_right h1, h2]
    rw [hadd, tsum_add, ha_eq, hb_eq]
  have homega_eq : √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) = omega n := by
    unfold omega
    rw [add_comm (1 : ℝ) ((n : ℝ) / 2), Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ _),
      ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hball_ediam_vol : ∀ x : t,
      ediam (closedBall x.1 (r x.1)) ^ (n : ℝ) ≤
        ENNReal.ofReal (2 ^ n / omega n) * volume (closedBall x.1 (r x.1)) := by
    intro x
    have hrpos : 0 < r x.1 := (hr_mem x.1 x.2).2.1
    have h1 : ediam (closedBall x.1 (r x.1)) ≤ ENNReal.ofReal (2 * r x.1) := hediam_ball x.1 hrpos.le
    calc
      ediam (closedBall x.1 (r x.1)) ^ (n : ℝ)
          ≤ (ENNReal.ofReal (2 * r x.1)) ^ (n : ℝ) := ENNReal.rpow_le_rpow h1 (Nat.cast_nonneg n)
      _ = ENNReal.ofReal ((2 * r x.1) ^ n) := by rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal (2 ^ n / omega n) * volume (closedBall x.1 (r x.1)) := by
        rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, homega_eq,
          ← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow]
        field_simp [hω_pos.ne']
  have htsum_balls : (∑' x : t, ediam (closedBall x.1 (r x.1)) ^ (n : ℝ)) ≤
      ENNReal.ofReal (2 ^ n / omega n) * volume U := by
    calc
      (∑' x : t, ediam (closedBall x.1 (r x.1)) ^ (n : ℝ))
          ≤ ∑' x : t, ENNReal.ofReal (2 ^ n / omega n) * volume (closedBall x.1 (r x.1)) :=
            tsum_le_tsum hball_ediam_vol
      _ = ENNReal.ofReal (2 ^ n / omega n) * ∑' x : t, volume (closedBall x.1 (r x.1)) :=
            ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (2 ^ n / omega n) * volume (⋃ x : t, closedBall x.1 (r x.1)) := by
            congr 1
            have _ : Countable t := ht_count.to_subtype
            rw [measure_iUnion]
            · intro x y hxy
              exact hdisj x.2 y.2 (fun h => hxy (Subtype.ext h))
            · intro x; exact measurableSet_closedBall
      _ ≤ ENNReal.ofReal (2 ^ n / omega n) * volume U := by
            gcongr
            exact iUnion_subset fun x => hball_sub x.1 x.2
  calc
    (⨅ (s : ℕ → Set (V n)) (_ : U ⊆ ⋃ i, s i) (_ : ∀ i, ediam (s i) ≤ δ),
        ∑' i, ediam (s i) ^ (n : ℝ))
        ≤ ∑' k, ediam (f k) ^ (n : ℝ) := iInf₂_le_of_le f hf_cov (iInf_le_of_le hf_diam le_rfl)
    _ = (∑' i, ediam (g i) ^ (n : ℝ)) + (∑' i, ediam (c i) ^ (n : ℝ)) := hsplit_sum
    _ ≤ (∑' x : t, ediam (closedBall x.1 (r x.1)) ^ (n : ℝ)) + ε :=
          add_le_add hg.2.2 hc_sum.le
    _ ≤ ENNReal.ofReal (2 ^ n / omega n) * volume U + ε := add_le_add htsum_balls le_rfl

/-- Exact Euclidean Hausdorff–Lebesgue normalization on `V n = EuclideanSpace ℝ (Fin n)`. -/
theorem scaled_hausdorff_eq_volume (n : ℕ) :
    ENNReal.ofReal (omega n / 2 ^ n) • (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) =
      volume := by
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : omega 0 / 2 ^ 0 = 1 := by unfold omega; simp
    rw [h1, ENNReal.ofReal_one, one_smul, Nat.cast_zero]
    ext s _
    by_cases hs : s.Nonempty
    · have hsu : s = {0} := by
        ext x
        constructor
        · intro _; exact Subsingleton.elim x 0
        · rintro rfl; rcases hs with ⟨y, hy⟩; rwa [Subsingleton.elim 0 y]
      subst hsu
      have hvol : (volume : Measure (V 0)) ({0} : Set (V 0)) = 1 := by
        have huniv : ({0} : Set (V 0)) = univ := by ext x; simp [Subsingleton.elim x 0]
        rw [huniv]
        let me0 : MeasurableEquiv (V 0) (Fin 0 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm
        have hmp0 : MeasurePreserving me0 volume volume := PiLp.volume_preserving_ofLp (Fin 0)
        have hpre := hmp0.measure_preimage_equiv (univ : Set (Fin 0 → ℝ))
        rw [Set.preimage_univ] at hpre
        rw [hpre]
        change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
        rw [← Set.pi_univ, Measure.pi_pi]
        simp
      rw [Measure.hausdorffMeasure_zero_singleton, hvol]
    · rw [Set.not_nonempty_iff_eq_empty.mp hs]; simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hω_pos : 0 < omega n := by
    unfold omega
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (n : ℝ) / 2)
    positivity
  have hhaar : Measure.IsAddHaarMeasure (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) := by
    have hf : Module.finrank ℝ (V n) = n := finrank_euclideanSpace_fin
    rw [← hf]
    infer_instance
  let μ : Measure (V n) := ENNReal.ofReal (omega n / 2 ^ n) • Measure.hausdorffMeasure (n : ℝ)
  have hlow : (volume : Measure (V n)) ≤ μ := volume_le_scaled_hausdorff n
  have hball_le : μ (ball (0 : V n) 1) ≤ volume (ball (0 : V n) 1) := by
    calc
      μ (ball (0 : V n) 1)
          = ENNReal.ofReal (omega n / 2 ^ n) * (Measure.hausdorffMeasure (n : ℝ)) (ball (0 : V n) 1) := rfl
      _ ≤ ENNReal.ofReal (omega n / 2 ^ n) *
            (ENNReal.ofReal (2 ^ n / omega n) * volume (ball (0 : V n) 1)) := by
            have := hausdorff_ball_le hn
            gcongr
      _ = volume (ball (0 : V n) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have h1 : (omega n / 2 ^ n) * (2 ^ n / omega n) = 1 := by
              have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
              field_simp [hω_pos.ne', h2]
            rw [h1, ENNReal.ofReal_one, one_mul]
  have hrel := Measure.isAddLeftInvariant_eq_smul
    (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) (volume : Measure (V n))
  let c : ℝ≥0∞ := (Measure.addHaarScalarFactor
    (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) (volume : Measure (V n)) : ℝ≥0∞)
  have hμ_eq : μ = (ENNReal.ofReal (omega n / 2 ^ n) * c) • (volume : Measure (V n)) := by
    refine Measure.ext fun s _ => ?_
    have h1 : μ s = ENNReal.ofReal (omega n / 2 ^ n) * (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) s := rfl
    have h2 : ((ENNReal.ofReal (omega n / 2 ^ n) * c) • (volume : Measure (V n))) s =
        (ENNReal.ofReal (omega n / 2 ^ n) * c) * volume s := rfl
    rw [h1, h2, hrel, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc]
  have hball_eq : μ (ball (0 : V n) 1) = volume (ball (0 : V n) 1) :=
    le_antisymm hball_le (hlow _)
  have hvol_pos : volume (ball (0 : V n) 1) ≠ 0 :=
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)).ne'
  have hvol_top : volume (ball (0 : V n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hfac : ENNReal.ofReal (omega n / 2 ^ n) * c = 1 := by
    have h := hball_eq
    rw [hμ_eq] at h
    have h' : volume (ball (0 : V n) 1) * (ENNReal.ofReal (omega n / 2 ^ n) * c) =
        volume (ball (0 : V n) 1) * 1 := by
      rw [mul_one, mul_comm]; exact h
    exact (ENNReal.mul_right_inj hvol_pos hvol_top).mp h'
  rw [show ENNReal.ofReal (omega n / 2 ^ n) • (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) = μ from rfl,
    hμ_eq, hfac, one_smul]

end Weyl.MeasureId
