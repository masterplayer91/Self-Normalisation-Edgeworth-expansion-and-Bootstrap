import SelfNormalized.Section816Bracket

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
set_option maxHeartbeats 1800000

/-! A quantile-free rank representation of the ordinary double wild rule, including
all boundary cases. The strict/weak choices matter when a column is constant
or when a multiplier distribution has gaps in its support. -/
section Laws
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) {a t : ℝ}

theorem rank_left (h : a < μ.real {x | f x < t}) :
    ∃ b < t, a < μ.real {x | f x ≤ b} := by
  obtain ⟨u, hu, hut, lim⟩ := exists_seq_strictMono_tendsto t
  have mono : Monotone (fun i => {x | f x ≤ u i}) :=
    fun _ _ ij _ hx => le_trans hx (hu.monotone ij)
  have eqn : (⋃ i, {x | f x ≤ u i}) = {x | f x < t} := by
    ext x; rw [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => lt_of_le_of_lt hi (hut i), fun hx => by
      obtain ⟨i, hi⟩ := (lim.eventually (lt_mem_nhds (show f x < t from hx))).exists
      exact ⟨i, hi.le⟩⟩
  have lim' := tendsto_measure_iUnion_atTop (μ := μ) mono
  simp only [eqn] at lim'
  have rl : Tendsto (fun i => μ.real {x | f x ≤ u i}) atTop
      (𝓝 (μ.real {x | f x < t})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim'
  obtain ⟨i, hi⟩ := (rl.eventually (lt_mem_nhds h)).exists
  exact ⟨u i, hut i, hi⟩

theorem rank_right (fm : Measurable f) (h : μ.real {x | f x ≤ t} < a) :
    ∃ b > t, μ.real {x | f x ≤ b} < a := by
  have gap : 1 - a < μ.real {x | -f x < -t} := by
    have eqn : {x | -f x < -t} = {x | f x ≤ t}ᶜ := by ext; simp
    rw [eqn, measureReal_compl (measurableSet_le fm measurable_const), measureReal_univ_eq_one]
    linarith
  obtain ⟨c,hc,ch⟩ := rank_left μ (fun x => -f x) gap
  obtain ⟨b,hb,bc⟩ := exists_between (show t < -c by linarith)
  have cut : μ.real {x | -f x ≤ c} ≤ μ.real ({x | f x ≤ b}ᶜ) :=
    measureReal_mono (fun x hx => by
      simp only [Set.mem_compl_iff, mem_setOf_eq] at *
      linarith)
  rw [measureReal_compl (measurableSet_le fm measurable_const), measureReal_univ_eq_one] at cut
  exact ⟨b,hb,by linarith⟩
end Laws


variable {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {a b t η : ℝ}

/-- The left limit of the actual fitted conditional CDF. -/
def leftFit (t : ℝ) := (sample ν n).real {w | score (resample x w) < t}

def outerRank := leftFit ν x (score x)
def refittedRank (w : Vec n) := outerRank ν (resample x w)

theorem outerRank_meas : Measurable (outerRank (n := n) (p := p) ν) := by
  have m : Measurable (fun z : Rows n p × Vec n => resample z.1 z.2) := by
    unfold resample; fun_prop
  exact (measurable_measure_prodMk_left (ν := sample ν n)
    (measurableSet_lt (score_measurable.comp m)
      (score_measurable.comp measurable_fst))).ennreal_toReal

theorem refittedRank_meas : Measurable (refittedRank ν x) := by
  have m : Measurable (fun w : Vec n => resample x w) := by unfold resample; fun_prop
  exact (outerRank_meas ν).comp m

theorem fitted_bddBelow (bp : 0 < b) : BddBelow {s | b ≤ fitCDF ν x s} := by
  refine ⟨-√(n:ℝ), fun t ht => ?_⟩
  by_contra! h
  have eqn : {w | score (resample x w) ≤ t} = ∅ :=
    Set.eq_empty_iff_forall_not_mem.mpr fun w hw =>
      (not_le_of_gt h) (le_trans (abs_le.mp (abs_score_le _)).1 hw)
  have H : b ≤ fitCDF ν x t := ht
  simp only [fitCDF, eqn, measureReal_empty] at H
  exact (not_le_of_gt bp) H

theorem fitted_nonempty (bu : b ≤ 1) : {s | b ≤ fitCDF ν x s}.Nonempty := by
  have eqn : {w | score (resample x w) ≤ √(n:ℝ)} = Set.univ :=
    Set.eq_univ_of_forall fun w => (abs_le.mp (abs_score_le _)).2
  exact ⟨√(n:ℝ), show b ≤ fitCDF ν x _ by simpa [fitCDF,eqn] using bu⟩

theorem rank_accept (bu : b ≤ 1) (h : leftFit ν x t < b) :
    t ≤ quantile (fitCDF ν x) b := by
  refine le_csInf (fitted_nonempty ν x bu) (fun s hs => ?_)
  exact le_of_not_gt fun st => (not_le_of_gt h)
    (le_trans hs (measureReal_mono (fun w hw => lt_of_le_of_lt hw st)))

theorem accept_rank (bp : 0 < b) (h : t ≤ quantile (fitCDF ν x) b) :
    leftFit ν x t ≤ b := by
  by_contra! gt
  obtain ⟨s, st, c⟩ := rank_left (sample ν n) (fun w => score (resample x w)) gt
  exact (not_le_of_gt st) (h.trans (csInf_le (fitted_bddBelow ν x bp) c.le))

theorem calib_rank_sandwich (bp : 0 < b) (bu : b ≤ 1) :
    (sample ν n).real {w | refittedRank ν x w < b} ≤ calib ν x b ∧
    calib ν x b ≤ (sample ν n).real {w | refittedRank ν x w ≤ b} :=
  ⟨measureReal_mono (fun w hw => rank_accept ν (resample x w) bu hw),
    measureReal_mono (fun w hw => accept_rank ν (resample x w) bp hw)⟩


def strictSecondRank :=
  (sample ν n).real {w | refittedRank ν x w < outerRank ν x}

def weakSecondRank :=
  (sample ν n).real {w | refittedRank ν x w ≤ outerRank ν x}

theorem strictSecondRank_meas : Measurable (strictSecondRank (n := n) (p := p) ν) := by
  have m : Measurable (fun z : Rows n p × Vec n => resample z.1 z.2) := by
    unfold resample; fun_prop
  exact (measurable_measure_prodMk_left (ν := sample ν n)
    (measurableSet_lt ((outerRank_meas ν).comp m)
      ((outerRank_meas ν).comp measurable_fst))).ennreal_toReal

theorem weakSecondRank_meas : Measurable (weakSecondRank (n := n) (p := p) ν) := by
  have m : Measurable (fun z : Rows n p × Vec n => resample z.1 z.2) := by
    unfold resample; fun_prop
  exact (measurable_measure_prodMk_left (ν := sample ν n)
    (measurableSet_le ((outerRank_meas ν).comp m)
      ((outerRank_meas ν).comp measurable_fst))).ennreal_toReal

theorem weak_second_accept (ep : 0 < η) (eu : η < 1)
    (good : outerRank ν x < η/2 ∨
      (outerRank ν x < 1-η/2 ∧ weakSecondRank ν x < a)) :
    x ∈ doubleTest ν η a := by
  obtain ⟨lo,up⟩ := cal_range ν x a eu
  apply rank_accept ν x (up.trans (sub_le_self _ (half_pos ep).le))
  change outerRank ν x < calibLevel ν η x a
  rcases good with low | ⟨high,ok⟩
  · exact low.trans_le lo
  obtain ⟨b,hb,bl⟩ := rank_right (sample ν n) (refittedRank ν x) (refittedRank_meas ν x) ok
  unfold calibLevel levelInv
  split_ifs with ne
  · apply lt_of_lt_of_le (lt_min hb high)
    refine le_csInf ne (fun c hc => ?_)
    by_contra! less
    have cp := (half_pos ep).trans_le hc.1.1
    have cu : c ≤ 1 := hc.1.2.trans (sub_le_self _ (half_pos ep).le)
    have cb := less.trans_le (min_le_left _ _)
    exact (not_le_of_gt bl) (hc.2.trans ((calib_rank_sandwich ν x cp cu).2.trans
      (measureReal_mono (fun w hw => le_trans hw cb.le))))
  · exact high

theorem accept_strict_second (ep : 0 < η) (eu : η < 1)
    (good : x ∈ doubleTest ν η a) :
    outerRank ν x ≤ η/2 ∨
      (outerRank ν x ≤ 1-η/2 ∧ strictSecondRank ν x ≤ a) := by
  obtain ⟨lo,up⟩ := cal_range ν x a eu
  have lev : outerRank ν x ≤ calibLevel ν η x a :=
    accept_rank ν x ((half_pos ep).trans_le lo) good
  rcases le_or_gt (outerRank ν x) (η/2) with low|low
  · exact Or.inl low
  refine Or.inr ⟨lev.trans up, ?_⟩
  by_contra! gt
  obtain ⟨b,bl,bh⟩ := rank_left (sample ν n) (refittedRank ν x) gt
  obtain ⟨c,hc,ch⟩ := exists_between (max_lt low bl)
  have lc := (le_max_left _ _).trans hc.le
  have bc := (le_max_right _ _).trans_lt hc
  have cu := ch.le.trans (lev.trans up)
  have ok : a ≤ calib ν x c :=
    bh.le.trans ((measureReal_mono (fun w hw => lt_of_le_of_lt hw bc)).trans
      (calib_rank_sandwich ν x ((half_pos ep).trans_le lc)
        (cu.trans (sub_le_self _ (half_pos ep).le))).1)
  have mem : c ∈ {t ∈ Icc (η/2) (1-η/2) | a ≤ calib ν x t} := ⟨⟨lc,cu⟩,ok⟩
  unfold calibLevel levelInv at lev
  rw [if_pos (Set.nonempty_of_mem mem)] at lev
  exact (not_le_of_gt ch) (lev.trans (csInf_le ⟨η/2,fun _ h => h.1.1⟩ mem))

/-- Two fixed statistics, independent of the requested confidence level.
For all observations, including constant columns, possible ties, and levels
at either calibration boundary, the actual nested decision is sandwiched. -/
def lowerPivot (η : ℝ) (x : Rows n p) :=
  if outerRank ν x ≤ η/2 then 0 else
  if 1-η/2 < outerRank ν x then 1 else strictSecondRank ν x

def upperPivot (η : ℝ) (x : Rows n p) :=
  if outerRank ν x < η/2 then 0 else
  if 1-η/2 ≤ outerRank ν x then 1 else weakSecondRank ν x

theorem double_rank_bound (P : ProbabilityMeasure (Vec p)) (ep : 0 < η) (eu : η < 1)
    (ap : 0 < a) (au : a < 1) :
    (sample P n).real {x | upperPivot ν η x < a} ≤ doubleCoverage (n:=n) P ν η a ∧
    doubleCoverage (n:=n) P ν η a ≤ (sample P n).real {x | lowerPivot ν η x ≤ a} := by
  constructor
  · refine measureReal_mono ?_
    intro y hy
    change upperPivot ν η y < a at hy
    apply weak_second_accept ν y ep eu
    unfold upperPivot at hy
    split_ifs at hy with low high
    · exact Or.inl low
    · exact False.elim (not_lt_of_ge au.le hy)
    · exact Or.inr ⟨lt_of_not_ge high,hy⟩
  · refine measureReal_mono ?_
    intro y hy
    change lowerPivot ν η y ≤ a
    unfold lowerPivot
    split_ifs with low high
    · exact ap.le
    · exact False.elim ((not_le_of_gt high)
        (((accept_strict_second ν y ep eu hy).resolve_left low).1))
    · exact ((accept_strict_second ν y ep eu hy).resolve_left low).2

end OrdinaryWildThreeHalves.Section811.Bridge
