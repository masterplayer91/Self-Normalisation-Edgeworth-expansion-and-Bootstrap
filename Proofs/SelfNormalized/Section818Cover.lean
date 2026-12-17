import SelfNormalized.Section818Projected
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
open SelfNormalized.WildCube (reference_level curve_mono wildCDF_mono fitted signedError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube.Observed.Calibration (Active calibration inactive_cdf)

/-- Projection to the probability interval cannot worsen the comparison. -/
def gramProbability (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (c:ℝ) (x:Rows n p) (t:ℝ):=max 0 (min 1 (gramRank P A c x t))

theorem clamp_distance {x y:ℝ} (h:x∈Icc (0:ℝ) 1):
    |x-max 0 (min 1 y)|≤min 1 |x-y|:=by
  have hx:=h.1
  have hy:=h.2
  refine le_min (abs_le.mpr ?_) ?_
  · have u:=le_max_left (0:ℝ) (min 1 y)
    have v:=max_le (zero_le_one: (0:ℝ)≤1) (min_le_left (1:ℝ) y)
    constructor <;> linarith
  · rcases le_total 1 y with a|a
    · rw [min_eq_left a,max_eq_right zero_le_one,abs_of_nonpos (sub_nonpos.mpr hy),
        abs_of_nonpos (sub_nonpos.mpr (hy.trans a))]
      linarith
    rw [min_eq_right a]
    rcases le_total 0 y with b|b
    · rw [max_eq_right b]
    rw [max_eq_left b,sub_zero,abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr (b.trans hx))]
    linarith

theorem finite_levels {d η:ℝ} (dp:0<d):
    ∃S:Finset (Icc η (1-η)),∀a∈Icc η (1-η),∃b∈S,|a-(b:ℝ)|≤d:=by
  let B:=fun b:Icc η (1-η)=>Metric.ball (b:ℝ) d
  have cover:Icc η (1-η) ⊆ ⋃b, B b:=by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self dp⟩
  obtain ⟨S,sub⟩:=isCompact_Icc.elim_finite_subcover B (fun _=>Metric.isOpen_ball) cover
  refine ⟨S,fun a ha=>?_⟩
  obtain ⟨b,hb⟩:=mem_iUnion.mp (sub ha)
  obtain ⟨h,u⟩:=mem_iUnion.mp hb
  exact ⟨b,h,by simpa only [Real.dist_eq] using (Metric.mem_ball.mp u).le⟩

theorem charge_bad {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {E:Set Ω} {f:Ω→ℝ} {r:ℝ} (e:μ.real E≤r) (c:Charge μ f r):
    ∃g:Ω→ℝ, Charge μ g (2*r) ∧ (∀x,f x≤g x) ∧ ∀x∈E,1≤g x:=by
  let F:=toMeasurable μ E
  have m:MeasurableSet F:=measurableSet_toMeasurable ..
  let h:=F.indicator (fun _=>(1:ℝ))
  have q:Charge μ h r:=by
    refine ⟨measurable_const.indicator m,fun x=>indicator_nonneg (fun _ _=>zero_le_one) _,
        (integrable_const _).indicator m,?_⟩
    unfold h
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one]
    simpa only [F,Measure.real,measure_toMeasurable] using e
  refine ⟨fun x=>f x+h x,by rw [two_mul];exact c.add q,
    fun x=>le_add_of_nonneg_right (q.nn x),?_⟩
  intro x hx
  have i:x∈F:=subset_toMeasurable μ E hx
  exact le_trans (le_of_eq (indicator_of_mem i (fun _=>(1:ℝ))).symm)
    (le_add_of_nonneg_left (c.nn _))

end OrdinaryWildThreeHalves.EvenFit
