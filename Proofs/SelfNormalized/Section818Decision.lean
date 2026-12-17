import SelfNormalized.Section818Gram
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
open SelfNormalized.WildCube (PointwiseMSE bracket_cost_mean bracketCost bracket_or_cost bracket_cost_pos)

theorem fitted_directions [NeZero n] [NeZero p] (ac:(ν:Measure ℝ) ≪ volume)
    {a:ℝ} (ap:0<a) (au:a<1) (x:Rows n p) {t:ℝ} (tp:0<t) :
    (t≤fitted ν a x → wildCDF ν t x≤a) ∧
    (fitted ν a x<t → a≤wildCDF ν t x) :=by
  classical
  have eq:=calibration ac x ap au
  constructor
  · intro ht
    by_cases act:Active x
    · rw [if_pos act] at eq
      exact (wildCDF_mono ν x ht).trans_eq eq
    · have ne:= (quantile_test ν x ap au t).mp ht 0 tp
      rw [inactive_cdf act ν _,if_pos le_rfl] at ne
      exact False.elim ((not_lt.mpr au.le) ne)
  · intro ht
    refine le_trans ?_ (wildCDF_mono ν x ht.le)
    change a≤wildCDF ν (fitted ν a x) x
    rw [eq];split <;> first | exact le_rfl | exact au.le

theorem cutoff_tail [NeZero n] [NeZero p] {η a d ε:ℝ}
    {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}
    (std:SelfNormalized.Specification.standardRows P)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (ha:a∈Icc η (1-η)) (dp:0<d) (du:d≤η/2)
    (mse:PointwiseMSE (sample P n) ν (curve A) η ε):
    (sample P n).real {x:Rows n p|d< |curve A (fitted ν a x)-a|} ≤ 2*ε^2/d^2:=by
  let l:=factorRadius A (a-d)
  let r:=factorRadius A (a+d)
  have lo:curve A l=a-d:=reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hi:curve A r=a+d:=reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨bi,bm⟩:=bracket_cost_mean mse ha dp du lo hi
  let b:Rows n p→ℝ:=bracketCost ν l r a d
  have inc:{x:Rows n p|d< |curve A (fitted ν a x)-a|}⊆{x|d^2≤b x}:=by
    intro x hx
    refine (bracket_or_cost ν x l r a dp).resolve_left ?_
    intro q
    change d < |curve A (fitted ν a x)-a| at hx
    exact (not_le.mpr hx) (abs_le.mpr ⟨by linarith only [curve_mono A q.1,lo],
      by linarith only [curve_mono A q.2,hi]⟩)
  refine (measureReal_mono inc).trans ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (μ:=sample P n) (f:=b)
      (ae_of_all _ (fun x=>bracket_cost_pos ..)) bi (d^2)).trans bm

end OrdinaryWildThreeHalves.EvenFit
