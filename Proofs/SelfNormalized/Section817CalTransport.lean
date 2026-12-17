import SelfNormalized.Section817CalSigned

open Real MeasureTheory Set Filter
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
set_option maxHeartbeats 1800000

variable {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {a b t η r : ℝ}

def rankDisplacement (r : ℝ) : Set (Rows n p × Vec n) :=
  {z | r < |refittedRank ν z.1 z.2 - frozenRank ν z.1 z.2|}

theorem rankDisplacement_meas (r : ℝ) :
    MeasurableSet (rankDisplacement (n:=n) (p:=p) ν r) := by
  have m : Measurable (fun z : Rows n p × Vec n => resample z.1 z.2) := by
    unfold resample; fun_prop
  have refit : Measurable (fun z : Rows n p × Vec n => refittedRank ν z.1 z.2) :=
    (outerRank_meas ν).comp m
  have both : Measurable (fun z : (Rows n p × Vec n) × Vec n => resample z.1.1 z.2) := by
    unfold resample; fun_prop
  have frozen : Measurable (fun z : Rows n p × Vec n => frozenRank ν z.1 z.2) :=
    (measurable_measure_prodMk_left (ν:=sample ν n)
      (measurableSet_le (score_measurable.comp both)
        ((score_measurable.comp m).comp measurable_fst))).ennreal_toReal
  exact measurableSet_lt measurable_const (refit.sub frozen).abs

/-- Conditional comparison simultaneously for all calibration levels. Only
the change in the *rank* of a single ordinary multiplier resample is used. -/
theorem calib_transport (ac : (ν : Measure ℝ) ≪ volume) (ok : nonflat x)
    (bp : 0 < b) (bu : b ≤ 1) (rn : 0 ≤ r) :
    |calib ν x b - b| ≤ r + (sample ν n).real (Prod.mk x ⁻¹' rankDisplacement ν r) := by
  let E : Set (Vec n) := Prod.mk x ⁻¹' rankDisplacement ν r
  have ne (w : Vec n) (hw : w ∉ E) :
      |refittedRank ν x w - frozenRank ν x w| ≤ r := le_of_not_gt hw
  obtain ⟨lo,hi⟩ := calib_rank_sandwich ν x bp bu
  apply abs_le.mpr
  constructor
  · by_cases h : 0 < b-r
    · have subset : {w | frozenRank ν x w < b-r} ⊆
          {w | refittedRank ν x w < b} ∪ E := by
        intro w hw
        by_cases hE : w ∈ E
        · exact Or.inr hE
        · exact Or.inl (show refittedRank ν x w < b by
            linarith only [(abs_le.mp (ne w hE)).2, show frozenRank ν x w < b-r from hw])
      have q := (measureReal_mono (μ:=sample ν n) subset).trans (measureReal_union_le ..)
      rw [frozen_uniform ν x ac ok h (by linarith)] at q
      change -(r+(sample ν n).real E) ≤ _
      linarith only [q,lo]
    · have h0 : 0 ≤ calib ν x b := measureReal_nonneg
      linarith [show 0 ≤ (sample ν n).real (Prod.mk x ⁻¹' rankDisplacement ν r)
        from measureReal_nonneg]
  · by_cases h : b+r ≤ 1
    · have subset : {w | refittedRank ν x w ≤ b} ⊆
          {w | frozenRank ν x w ≤ b+r} ∪ E := by
        intro w hw
        by_cases hE : w ∈ E
        · exact Or.inr hE
        · exact Or.inl (show frozenRank ν x w ≤ b+r by
            linarith only [(abs_le.mp (ne w hE)).1, show refittedRank ν x w ≤ b from hw])
      have q := (measureReal_mono (μ:=sample ν n) subset).trans (measureReal_union_le ..)
      rw [frozen_uniform_le ν x ac ok (by linarith) h] at q
      change _ ≤ r+(sample ν n).real E
      linarith only [q,hi]
    · have h1 : calib ν x b ≤ 1 := measureReal_le_one
      linarith [show 0 ≤ (sample ν n).real (Prod.mk x ⁻¹' rankDisplacement ν r)
        from measureReal_nonneg]

theorem displacement_tail (P : ProbabilityMeasure (Vec p)) {s : ℝ} (sp : 0 < s) (r : ℝ) :
    (sample P n).real {x | s ≤ (sample ν n).real (Prod.mk x ⁻¹' rankDisplacement ν r)}
    ≤ ((sample P n).prod (sample ν n)).real (rankDisplacement ν r) / s := by
  let H := rankDisplacement (n:=n) (p:=p) ν r
  have hm := rankDisplacement_meas (n:=n) (p:=p) ν r
  let g := fun y => (sample ν n).real (Prod.mk y ⁻¹' H)
  have gm : Measurable g := (measurable_measure_prodMk_left (ν:=sample ν n) hm).ennreal_toReal
  have gi : Integrable g (sample P n) := (integrable_const (μ:=sample P n) (1:ℝ)).mono'
    gm.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g y from measureReal_nonneg)]
      exact measureReal_le_one)
  have eq : (∫ y, g y ∂sample P n) = ((sample P n).prod (sample ν n)).real H := by
    unfold g Measure.real
    rw [Measure.prod_apply hm,integral_toReal
      (measurable_measure_prodMk_left (ν:=sample ν n) hm).aemeasurable
      (Eventually.of_forall fun _=>measure_lt_top _ _)]
  let E := {x | s ≤ g x}
  have em : MeasurableSet E := measurableSet_le measurable_const gm
  have est : (∫ y, E.indicator (fun _ => s) y ∂sample P n) ≤ ∫ y, g y ∂sample P n := by
    refine integral_mono ((integrable_const _).indicator em) gi fun y => ?_
    by_cases h : y ∈ E
    · rw [indicator_of_mem h]; exact h
    · rw [indicator_of_not_mem h]; exact measureReal_nonneg
  rw [integral_indicator em,setIntegral_const,smul_eq_mul,eq] at est
  exact (le_div_iff₀ sp).mpr est


/-- Uniform bound obtained by comparing exactly one pair of ranks. The last
term can be estimated on the unconditioned product sample space. In
particular no simultaneous density estimate over confidence levels is needed. -/
theorem double_transport_bound {M κ K B H : ℝ} (kp : 0 < κ) (ord : κ ≤ K)
    (ep : 0 < η) (eu : η < 1/2) (ho : 1 ≤ H) (loss : M/H^2 ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p]
      (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ),
    dataClass P M κ K → skewWeightClass ν B → ∀ a ∈ Icc η (1-η),
    ∀ r s : ℝ, 0 ≤ r → 0 < s → r+s ≤ η/2 →
    |doubleCoverage (n:=n) P ν η a - a| ≤ C * min 1 (rate n p) + (r+s) +
      (8192 * (H^2)^2 + 6) * rateR n p +
      ((sample P n).prod (sample ν n)).real (rankDisplacement ν r) / s := by
  obtain ⟨C,cp,base⟩ := double_two_ranks (M:=M) (B:=B) kp ord ep eu
  refine ⟨C,cp,?_⟩
  intro n p _ _ P ν data wt a ha r s rn sp su
  have h := base n p P ν data wt.1 a ha (r+s) (by linarith) su
  let Δ := fun x : Rows n p => (sample ν n).real (Prod.mk x ⁻¹' rankDisplacement ν r)
  let E : Set (Rows n p) := {x | a ≤ calib ν x (a-(r+s)) ∨ calib ν x (a+(r+s)) < a}
  have sub : E ⊆ {x | ¬ nonflat x} ∪ {x | s ≤ Δ x} := by
    intro y hy
    by_cases ok : nonflat y
    · right
      change s ≤ Δ y
      rcases hy with left|right
      · have u := (abs_le.mp (calib_transport ν y (b:=a-(r+s)) wt.2.2 ok
          (by linarith [ha.1]) (by linarith [ha.2]) rn)).2
        change _ ≤ r + Δ y at u
        linarith only [u,left]
      · have l := (abs_le.mp (calib_transport ν y (b:=a+(r+s)) wt.2.2 ok
          (by linarith [ha.1]) (by linarith [ha.2]) rn)).1
        change -(r + Δ y) ≤ _ at l
        linarith only [l,right]
    · exact Or.inl ok
  have q := ((measureReal_mono (μ:=sample P n) sub).trans (measureReal_union_le ..)).trans
    (add_le_add (nonflat_price P ho loss data) (displacement_tail ν P sp r))
  rw [add_assoc (_ + (r+s))]
  exact h.trans (add_le_add le_rfl q)

end OrdinaryWildThreeHalves.Section811.Bridge
