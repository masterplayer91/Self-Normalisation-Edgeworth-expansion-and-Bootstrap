import HD44.Inverse
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Winner
variable {Ω : Type*} [MeasurableSpace Ω]

theorem mcube {F : Ω → Rows n p} {t : Ω → ℝ}
    (mf : Measurable F) (mt : Measurable t) :
    Measurable (fun y => cubeRank (F y) (t y)) := by
  classical
  have a : MeasurableSet {y| ∃ j,columnNorm (F y) j=0} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_eq_fun
      (show Measurable (fun y => columnNorm (F y) j) by unfold columnNorm;fun_prop) measurable_const
  have b : MeasurableSet {z : Ω × (Fin p → ℝ) | ∀ j, |z.2 j| ≤ t z.1} := by
    rw [Set.setOf_forall];apply MeasurableSet.iInter
    intro j;exact measurableSet_le (by fun_prop) (mt.comp measurable_fst)
  have c : MeasurableSet {z : Ω × (Fin n → ℝ) | ∀ j,
      |(∑ i,z.2 i * F z.1 i j) / columnNorm (F z.1) j| ≤ t z.1} := by
    rw [Set.setOf_forall];apply MeasurableSet.iInter
    intro j;exact measurableSet_le (by unfold columnNorm;fun_prop) (mt.comp measurable_fst)
  exact Measurable.ite a (measurable_measure_prodMk_left (ν:=stdPi (Fin p)) b).ennreal_toReal
    (measurable_measure_prodMk_left (ν:=stdPi (Fin n)) c).ennreal_toReal

variable [NeZero p]

theorem maximum_meas : Measurable (fun x : Rows n p => maximum .absolute x) := by
  apply measurable_of_Iio
  intro u
  have m (j : Fin p) : Measurable (fun x : Rows n p => |component x j|) := by
    unfold component columnNorm;fun_prop
  have e : (fun x : Rows n p => maximum .absolute x) ⁻¹' Set.Iio u =
      ⋂ j : Fin p, {x : Rows n p | |component x j|<u} := by
    ext x
    simp [maximum,coordScore]
  rw [e];exact MeasurableSet.iInter fun j => measurableSet_lt (m j) measurable_const

theorem rank_meas : Measurable (rawRank (n:=n) (p:=p)) :=
  mcube measurable_id maximum_meas

theorem trim_meas : Measurable (trim (n:=n) (p:=p)) := by
  unfold trim
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (core_meas _).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))

theorem rank_unit (x : Rows n p) : rawRank x ∈ Set.Icc (0:ℝ) 1 := by
  unfold rawRank cubeRank
  split <;> exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem fit_meas (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    Measurable (fun x : Rows n p => fit ν x t) := by
  have e : Measurable (fun z : Rows n p × (Fin n → ℝ) => weighted z.1 z.2) := by
    unfold weighted;fun_prop
  exact (measurable_measure_prodMk_left (ν:=sample ν n)
    (measurableSet_le (rank_meas.comp e) (measurable_const (a:=t)))).ennreal_toReal

theorem inf_meas {K : Ω → ℝ → ℝ} (mono : ∀ x, Monotone (K x))
    (test : ∀ s,MeasurableSet {x|a ≤ K x s})
    (bounds : ∀ x, {s|a ≤ K x s}.Nonempty ∧ BddBelow {s|a ≤ K x s}) :
    Measurable (fun x => sInf {s | a ≤ K x s}) := by
  apply measurable_of_Iio
  intro t
  have z : (fun x => sInf {s|a≤K x s}) ⁻¹' Set.Iio t =
       ⋃ r : ℚ, {x | (r:ℝ) < t ∧ a ≤ K x r} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨s,u,v⟩ := exists_lt_of_csInf_lt (bounds x).1 h
      obtain ⟨r,sr,rt⟩ := exists_rat_btwn v
      exact ⟨r,rt,le_trans u (mono x sr.le)⟩
    rintro ⟨r,rt,u⟩
    exact (csInf_le (bounds x).2 (show (r:ℝ)∈{s|a≤K x s} from u)).trans_lt rt
  rw [z]
  apply MeasurableSet.iUnion
  intro r
  by_cases h : (r:ℝ)<t
  · simpa only [h,true_and] using test r
  simp [h]

theorem run_meas (ν : ProbabilityMeasure ℝ) (ap : 0 < a) (au : a ≤ 1) :
    Measurable (fun x : Rows n p => runQuantile ν x a) := by
  refine inf_meas (K:=fit ν) (monotone_fit ν)
    (fun s => measurableSet_le measurable_const (fit_meas ν s)) ?_
  intro x
  have u : fit ν x 1 = 1 := by
    have z : {w | rawRank (weighted x w) ≤ 1} = Set.univ :=
      Set.eq_univ_of_forall (fun w => (rank_unit _).2)
    rw [fit,z,measureReal_univ_eq_one]
  refine ⟨⟨1,au.trans u.ge⟩,0,?_⟩
  intro t ht
  by_contra! e
  have z : {w | rawRank (weighted x w) ≤ t} = ∅ :=
    Set.ext fun w => iff_of_false (fun h => (not_le.mpr e) ((rank_unit _).1.trans h)) (fun h => h)
  change a ≤ fit ν x t at ht
  rw [fit,z,measureReal_empty] at ht
  exact (not_le.mpr ap) ht

theorem acceptance_meas (ap : 0 < a) (au : a ≤ 1) :
    MeasurableSet {x : Rows n p | method x a} := by
  exact measurableSet_le rank_meas (((measurable_const.mul (run_meas Wild45.W₁ ap au)).sub
    (measurable_const.mul (run_meas Wild45.W₂ ap au))).div_const _)

end Winner
end HD44.Six
