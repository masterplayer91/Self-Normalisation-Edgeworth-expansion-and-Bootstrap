import SelfNormalized.Section817CalPIT

open Real MeasureTheory Set Filter
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
set_option maxHeartbeats 1800000

variable {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {a b t η : ℝ}

/-- The calibrated level is precisely an inverse of the distribution of
the refitted rank, with the directional inequalities surviving clipping.
This step does not assume that the fitted rank has a density. -/
theorem calibrated_rank_inverse (ep : 0 < η) (eu : η < 1) (a : ℝ) :
    let b := calibLevel ν η x a
    (η/2 < b → (sample ν n).real {w | refittedRank ν x w < b} ≤ a) ∧
    (b < 1-η/2 → a ≤ (sample ν n).real {w | refittedRank ν x w ≤ b}) := by
  intro b
  obtain ⟨lo,hi⟩ := cal_range ν x a eu
  have bl : η/2 ≤ b := lo
  have bu : b ≤ 1-η/2 := hi
  constructor
  · intro low
    by_contra! gt
    obtain ⟨s,sl,sh⟩ := rank_left (sample ν n) (refittedRank ν x) gt
    obtain ⟨c,hc,ch⟩ := exists_between (max_lt low sl)
    have lc := (le_max_left _ _).trans hc.le
    have sc := (le_max_right _ _).trans_lt hc
    have cu := ch.le.trans bu
    have ok : a ≤ calib ν x c :=
      sh.le.trans ((measureReal_mono (fun w hw => lt_of_le_of_lt hw sc)).trans
        (calib_rank_sandwich ν x ((half_pos ep).trans_le lc)
          (cu.trans (sub_le_self _ (half_pos ep).le))).1)
    have mem : c ∈ {t ∈ Icc (η/2) (1-η/2) | a ≤ calib ν x t} := ⟨⟨lc,cu⟩,ok⟩
    apply (not_le_of_gt ch)
    unfold b calibLevel levelInv
    rw [if_pos (Set.nonempty_of_mem mem)]
    exact csInf_le ⟨η/2,fun _ h => h.1.1⟩ mem
  · intro high
    by_contra! lt
    obtain ⟨s,hs,sl⟩ := rank_right (sample ν n) (refittedRank ν x) (refittedRank_meas ν x) lt
    apply (not_le_of_gt (lt_min hs high))
    change min s (1-η/2) ≤ calibLevel ν η x a
    unfold calibLevel levelInv
    split_ifs with ne
    · refine le_csInf ne (fun c hc => ?_)
      by_contra! less
      have cp := (half_pos ep).trans_le hc.1.1
      have cu : c ≤ 1 := hc.1.2.trans (sub_le_self _ (half_pos ep).le)
      have cs := less.trans_le (min_le_left _ _)
      exact (not_le_of_gt sl) (hc.2.trans ((calib_rank_sandwich ν x cp cu).2.trans
        (measureReal_mono (fun w hw => le_trans hw cs.le))))
    · exact min_le_right _ _

def signedCross {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Set Ω) :=
  μ.real (A \ B) - μ.real (B \ A)

theorem signedCross_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (ma : MeasurableSet A) (mb : MeasurableSet B) :
    signedCross μ A B = μ.real A - μ.real B := by
  have h := measureReal_diff_add_inter (μ:=μ) (s:=A) mb
  have k := measureReal_diff_add_inter (μ:=μ) (s:=B) ma
  rw [Set.inter_comm] at k
  unfold signedCross
  linarith

/-- Both bounds use the actual random level. They apply even at a jump of
the law of the refitted rank. There is no price for the size of the jump,
nor an assumption concerning differentiability of a fitted CDF. -/
theorem calibrated_signed_shift (ep : 0 < η) (eu : η < 1) (ac : (ν : Measure ℝ) ≪ volume)
    (ok : nonflat x) (ha : a ∈ Icc η (1-η)) :
    let b := calibLevel ν η x a
    (if b < 1-η/2 then signedCross (sample ν n) {w | frozenRank ν x w ≤ b}
      {w | refittedRank ν x w ≤ b} else 0) ≤ b - a ∧
    b - a ≤ (if η/2 < b then signedCross (sample ν n) {w | frozenRank ν x w < b}
      {w | refittedRank ν x w < b} else 0) := by
  intro b
  obtain ⟨lo,hi⟩ := cal_range ν x a eu
  have bp : 0 < b := (half_pos ep).trans_le lo
  have bu : b ≤ 1 := hi.trans (sub_le_self _ (half_pos ep).le)
  obtain ⟨left,right⟩ := calibrated_rank_inverse ν x ep eu a
  constructor
  · split_ifs with h
    · rw [signedCross_eq _
        (measurableSet_le (frozenRank_meas ν x) measurable_const)
        (measurableSet_le (refittedRank_meas ν x) measurable_const),
        frozen_uniform_le ν x ac ok bp.le bu]
      exact sub_le_sub_left (right h) _
    · linarith only [ha.2,h,ep]
  · split_ifs with h
    · rw [signedCross_eq _
        (measurableSet_lt (frozenRank_meas ν x) measurable_const)
        (measurableSet_lt (refittedRank_meas ν x) measurable_const),
        frozen_uniform ν x ac ok bp bu]
      exact sub_le_sub_left (left h) _
    · linarith only [ha.1,h,ep]


/-- These two events concern only the refitted rank of the first resample.
They use the original algorithm's level, including its prescribed boundaries. -/
def thinRefit (η a : ℝ) : Set (Rows n p × Vec n) :=
  {z | η/2 < calibLevel ν η z.1 a ∧
    refittedRank ν z.1 z.2 < calibLevel ν η z.1 a}

def thickRefit (η a : ℝ) : Set (Rows n p × Vec n) :=
  {z | 1-η/2 ≤ calibLevel ν η z.1 a ∨
    refittedRank ν z.1 z.2 ≤ calibLevel ν η z.1 a}

theorem refit_bracket_product (ep : 0 < η) (eu : η < 1) (ha : a ∈ Icc η (1-η))
    (P : ProbabilityMeasure (Vec p)) :
    let μ := (sample P n).prod (sample ν n)
    MeasurableSet (thinRefit (n:=n) (p:=p) ν η a) ∧
    MeasurableSet (thickRefit (n:=n) (p:=p) ν η a) ∧
    μ.real (thinRefit ν η a) ≤ a ∧ a ≤ μ.real (thickRefit ν η a) := by
  intro μ
  have m : Measurable (fun z : Rows n p × Vec n => resample z.1 z.2) := by
    unfold resample; fun_prop
  have b : Measurable (fun z : Rows n p × Vec n => calibLevel ν η z.1 a) :=
    (level_meas ν a ep eu).comp measurable_fst
  have thin : MeasurableSet (thinRefit (n:=n) (p:=p) ν η a) :=
    (measurableSet_lt measurable_const b).inter
      (measurableSet_lt ((outerRank_meas ν).comp m) b)
  have thick : MeasurableSet (thickRefit (n:=n) (p:=p) ν η a) :=
    (measurableSet_le measurable_const b).union
      (measurableSet_le ((outerRank_meas ν).comp m) b)
  refine ⟨thin,thick,?_⟩
  have section_eq (H : Set (Rows n p × Vec n)) (h : MeasurableSet H) :
      Integrable (fun y => (sample ν n).real (Prod.mk y ⁻¹' H)) (sample P n) ∧
      (∫ y, (sample ν n).real (Prod.mk y ⁻¹' H) ∂sample P n) = μ.real H := by
    constructor
    · refine (integrable_const (μ:=sample P n) (1:ℝ)).mono'
        (measurable_measure_prodMk_left (ν:=sample ν n) h).ennreal_toReal.aestronglyMeasurable ?_
      exact Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
    · unfold μ Measure.real
      rw [Measure.prod_apply h,integral_toReal
        (measurable_measure_prodMk_left (ν:=sample ν n) h).aemeasurable
        (Eventually.of_forall fun _=>measure_lt_top _ _)]
  obtain ⟨si,se⟩ := section_eq _ thin
  obtain ⟨ti,te⟩ := section_eq _ thick
  have ae : (∫ _ : Rows n p, a ∂sample P n) = a := by simp
  rw [← se, ← te]
  constructor
  · refine le_trans (integral_mono si (integrable_const a) ?_) ae.le
    intro y
    by_cases h : η/2 < calibLevel ν η y a
    · exact (measureReal_mono (fun w hw => hw.2)).trans
        ((calibrated_rank_inverse ν y ep eu a).1 h)
    · have z : Prod.mk y ⁻¹' thinRefit ν η a = (∅ : Set (Vec n)) :=
        Set.eq_empty_iff_forall_not_mem.mpr fun w hw => h hw.1
      simp only [z,measureReal_empty]
      exact ep.le.trans ha.1
  · refine le_trans ae.symm.le (integral_mono (integrable_const a) ti ?_)
    intro y
    by_cases h : calibLevel ν η y a < 1-η/2
    · exact ((calibrated_rank_inverse ν y ep eu a).2 h).trans
        (measureReal_mono (fun w hw => Or.inr hw))
    · have z : Prod.mk y ⁻¹' thickRefit ν η a = (Set.univ : Set (Vec n)) :=
        Set.eq_univ_of_forall fun w => Or.inl (le_of_not_gt h)
      simp only [z,measureReal_univ_eq_one]
      exact ha.2.trans (sub_le_self _ ep.le)

/-- A signed two-experiment comparison for the *actual* double coverage.
All probabilities use the original unmodified multiplier distribution.
The statement is independent of continuity or moments. -/
theorem paired_double_crossing (ep : 0 < η) (eu : η < 1) (ha : a ∈ Icc η (1-η))
    (P : ProbabilityMeasure (Vec p)) :
    let μ := (sample P n).prod (sample ν n)
    let D := doubleTest ν η a ×ˢ (Set.univ : Set (Vec n))
    signedCross μ D (thickRefit ν η a) ≤ doubleCoverage (n:=n) P ν η a - a ∧
    doubleCoverage (n:=n) P ν η a - a ≤ signedCross μ D (thinRefit ν η a) := by
  intro μ D
  obtain ⟨thin,thick,lo,hi⟩ := refit_bracket_product (n:=n) ν ep eu ha P
  have dm : MeasurableSet D := (double_test_meas ν a ep eu).prod MeasurableSet.univ
  have mass : μ.real D = doubleCoverage (n:=n) P ν η a := by
    unfold μ D
    rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    rfl
  rw [signedCross_eq μ dm thick,signedCross_eq μ dm thin,mass]
  exact ⟨sub_le_sub_left hi _,sub_le_sub_left lo _⟩

end OrdinaryWildThreeHalves.Section811.Bridge
