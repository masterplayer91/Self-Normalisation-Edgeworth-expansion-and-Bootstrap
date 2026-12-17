import SelfNormalized.Section816Nonlinear
open Real MeasureTheory ProbabilityTheory Set Filter Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
set_option maxHeartbeats 1600000

/-- Measurability for the random level is essential for signed cancellation. -/
theorem variable_cutoff {n p} [NeZero p] (ν : ProbabilityMeasure ℝ)
    {a : Rows n p→ℝ} (am:Measurable a) (ap : ∀x,0<a x) (au : ∀x,a x≤1) :
    Measurable (fun x : Rows n p => quantile (fitCDF ν x) (a x)) := by
  have bracket (x : Rows n p) : BddBelow {t : ℝ | a x ≤ fitCDF ν x t} ∧
      ({t : ℝ | a x ≤ fitCDF ν x t}).Nonempty := by
    have above : {w | score (resample x w) ≤ √(n:ℝ)} = Set.univ := by
      apply Set.eq_univ_of_forall; intro w; exact (abs_le.mp (score_bound _)).2
    have below : {w | score (resample x w) ≤ -√(n:ℝ)-1} = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr; intro w hw
      change score (resample x w) ≤ _ at hw
      linarith [(abs_le.mp (score_bound (resample x w))).1]
    have top : a x ≤ fitCDF ν x √(n:ℝ) := by simpa [fitCDF,above] using au x
    have bot : fitCDF ν x (-√(n:ℝ)-1) < a x := by simpa [fitCDF,below] using ap x
    exact ⟨⟨-√(n:ℝ)-1, fun t ht => le_of_not_gt fun h =>
      (not_le_of_gt bot) (ht.trans (fitCDF_mono ν x h.le))⟩, ⟨_,top⟩⟩
  apply measurable_of_Iio; intro u
  have eqn : (fun x : Rows n p => quantile (fitCDF ν x) (a x)) ⁻¹' Iio u =
      ⋃ q : ℚ, if (q:ℝ)<u then {x | a x ≤ fitCDF ν x (q:ℝ)} else ∅ := by
    ext x; change sInf {t : ℝ | a x ≤ fitCDF ν x t} < u ↔ _
    rw [csInf_lt_iff (bracket x).1 (bracket x).2, mem_iUnion]
    constructor
    · rintro ⟨t,ht,htu⟩
      obtain ⟨q,hq,hqu⟩ := exists_rat_btwn htu
      exact ⟨q,by rw [if_pos hqu]; exact ht.trans (fitCDF_mono ν x hq.le)⟩
    · rintro ⟨q,hq⟩
      split_ifs at hq with h
      · exact ⟨q,hq,h⟩
      · exact False.elim hq
  rw [eqn]; apply MeasurableSet.iUnion
  intro q; split_ifs
  · exact measurableSet_le am (fitted_level_measurable ν _)
  · exact MeasurableSet.empty


variable {n p:ℕ} [NeZero p] {η a:ℝ}
theorem cal_mono (ν:ProbabilityMeasure ℝ) (x:Rows n p)
    {b b':ℝ} (bp:0<b) (le:b≤b') (bu:b'≤1):calib ν x b≤calib ν x b':=by
  exact measureReal_mono (fun w hw=>le_trans hw (quantile_fitCDF_mono ν (resample x w) bp le bu))

theorem cal_meas (ν:ProbabilityMeasure ℝ) {b:ℝ} (bp:0<b) (bu:b≤1):
    Measurable (fun x:Rows n p=>calib ν x b):=by
  have m:Measurable (fun z:Rows n p×Vec n=>resample z.1 z.2):=by unfold resample;fun_prop
  exact (measurable_measure_prodMk_left (ν:=sample ν n)
    (measurableSet_le (score_measurable.comp m) ((cutoff_measurable ν bp bu).comp m))).ennreal_toReal

theorem cal_range (ν:ProbabilityMeasure ℝ) (x:Rows n p) (a:ℝ) (eu:η<1):
    calibLevel ν η x a∈Icc (η/2) (1-η/2):=by
  unfold calibLevel levelInv
  split_ifs with h
  · obtain ⟨b,bm⟩:=h
    have low:∀c∈{c∈Icc (η/2) (1-η/2)|a≤calib ν x c},η/2≤c:=fun _ hc=>hc.1.1
    exact ⟨le_csInf ⟨b,bm⟩ low,(csInf_le ⟨η/2,low⟩ bm).trans bm.1.2⟩
  · exact ⟨by linarith,le_rfl⟩

theorem level_meas (ν:ProbabilityMeasure ℝ) (a:ℝ) (ep:0<η) (eu:η<1):
    Measurable (fun x:Rows n p=>calibLevel ν η x a):=by
  classical
  apply measurable_of_Iio
  intro t
  rcases lt_or_ge (1-η/2) t with all|cap
  · have h:(fun x:Rows n p=>calibLevel ν η x a) ⁻¹' Iio t=Set.univ:=
      Set.eq_univ_of_forall fun x=>lt_of_le_of_lt (cal_range ν x a eu).2 all
    rw [h];exact MeasurableSet.univ
  have eq:(fun x:Rows n p=>calibLevel ν η x a) ⁻¹' Iio t=
      ⋃ q:ℚ,if η/2≤(q:ℝ) ∧ (q:ℝ)<t then {x|a≤calib ν x q} else ∅:=by
    ext x
    rw [Set.mem_preimage,Set.mem_Iio,mem_iUnion]
    let U:={b∈Icc (η/2) (1-η/2)|a≤calib ν x b}
    have bd:BddBelow U:=⟨η/2,fun _ h=>h.1.1⟩
    constructor
    · intro h
      unfold calibLevel levelInv at h
      split_ifs at h with ne
      · obtain ⟨v,hv,vt⟩:=(csInf_lt_iff bd ne).mp h
        obtain ⟨q,vq,qt⟩:=exists_rat_btwn vt
        refine ⟨q,?_⟩
        rw [if_pos (And.intro (hv.1.1.trans vq.le) qt)]
        exact hv.2.trans (cal_mono ν x ((half_pos ep).trans_le hv.1.1) vq.le (by linarith))
      · exact False.elim (not_lt_of_ge cap h)
    · rintro ⟨q,hq⟩
      split_ifs at hq with h
      · have m:(q:ℝ)∈U:=⟨⟨h.1,h.2.le.trans cap⟩,hq⟩
        unfold calibLevel levelInv
        rw [if_pos (show U.Nonempty from ⟨q,m⟩)]
        exact (csInf_le bd m).trans_lt h.2
      · exact False.elim hq
  rw [eq]
  apply MeasurableSet.iUnion
  intro q
  split_ifs with h
  · exact measurableSet_le measurable_const (cal_meas ν ((half_pos ep).trans_le h.1) (by linarith [h.2]))
  · exact MeasurableSet.empty

def doubleTest (ν:ProbabilityMeasure ℝ) (η a:ℝ) : Set (Rows n p):=
  {x|score x≤quantile (fitCDF ν x) (calibLevel ν η x a)}

theorem double_test_meas (ν:ProbabilityMeasure ℝ) (a:ℝ) (ep:0<η) (eu:η<1):
    MeasurableSet (doubleTest (n:=n) (p:=p) ν η a):=by
  exact measurableSet_le score_measurable (variable_cutoff ν (level_meas ν a ep eu)
    (fun x=>(half_pos ep).trans_le (cal_range ν x a eu).1)
    (fun x=>(cal_range ν x a eu).2.trans (sub_le_self _ (half_pos ep).le)))
end OrdinaryWildThreeHalves.Section811.Bridge
