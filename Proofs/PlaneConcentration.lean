import JitterWindow
import Mathlib.Data.Complex.FiniteDimensional
open MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalTube
open EmpiricalDensity
abbrev Plane:=ℂ

/-- Mass of any ball, uniformly in its center, from the *finite* annulus
gap of the generating two-dimensional law. All frequencies above D are free. -/
theorem ball_bound (μ:Measure Plane)[IsProbabilityMeasure μ](n:ℕ)(hn:0<n)
    {b D ρ:ℝ}(bp:0<b)(Dlo:2*b≤D)(rlo:0≤ρ)(rhi:ρ<1)
    (gap:∀u:Plane,b≤‖u‖→‖u‖≤D→‖charFun μ u‖≤ρ)
    {h:ℝ}(hp:0<h)(x:Plane) :
    let c:=(1-ρ^2)/(8*b^2)
    (liftSumLaw μ n).real (Metric.closedBall x h) ≤
      exp 1*(h^2/c+exp (-c*(n*b^2))+2*exp (-(h^2/2)*(D*sqrt n)^2)):=by
  intro c
  let ν:=liftSumLaw μ n
  haveI:IsProbabilityMeasure ν:=by
    dsimp [ν,liftSumLaw]
    haveI : IsProbabilityMeasure (Measure.pi fun _:Fin n=>μ):=Measure.pi.instIsProbabilityMeasure _
    apply isProbabilityMeasure_map
    exact (show Measurable (fun y:Fin n→Plane=>(sqrt (n:ℝ))⁻¹ • ∑i,y i) by fun_prop).aemeasurable
  let kernel:=fun y:Plane=>exp (-‖y-x‖^2/(4*h^2))
  have kn(y:Plane):0≤kernel y:=(exp_pos _).le
  have ki:Integrable kernel ν:=by
    apply (integrable_const (μ:=ν) (1:ℝ)).mono' (show Continuous kernel by dsimp [kernel];fun_prop).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (kn y)];apply exp_le_one_iff.mpr;exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hmass:ν.real (Metric.closedBall x h)≤exp 1*(∫y,kernel y ∂ν):=by
    rw [←integral_indicator_one measurableSet_closedBall,←integral_const_mul]
    apply integral_mono ((integrable_const _).indicator measurableSet_closedBall) (ki.const_mul _)
    intro y
    by_cases q:y∈Metric.closedBall x h
    · rw [indicator_of_mem q]
      change 1≤exp 1*exp (-‖y-x‖^2/(4*h^2))
      rw [←Real.exp_add,one_le_exp_iff]
      have qm:‖y-x‖≤h:=by simpa [Metric.mem_closedBall,dist_eq_norm] using q
      have sq:=pow_le_pow_left₀ (norm_nonneg _) qm 2
      have hr:(-‖y-x‖^2)/(4*h^2)≥-1:=by apply (le_div_iff₀ (by positivity)).2;linarith [sq_nonneg h]
      linarith
    · rw [indicator_of_not_mem q];exact mul_nonneg (exp_pos _).le (kn y)
  have fb:=iid_lift_smoothed_density μ n hn b D ρ bp Dlo rlo rhi gap (h^2) (by positivity) x
  have dim:(Module.finrank ℝ Plane:ℝ)/2=1:=by norm_num [Plane,Complex.finrank_real_complex]
  simp only [dim,Real.rpow_one] at fb
  have cp:0<c:=by dsimp only [c];apply div_pos _ (by positivity);nlinarith [mul_pos (sub_pos.mpr rhi) (show 0<1+ρ by linarith)]
  have w:0<Real.pi/h^2:=div_pos pi_pos (by positivity)
  apply hmass.trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_of_mul_le_mul_left _ w
  apply fb.trans_eq
  change Real.pi/c+exp (-c*(n*b^2))*(Real.pi/h^2)+exp (-(h^2/2)*(D*sqrt n)^2)*(Real.pi/(h^2/2)) = _
  field_simp [ne_of_gt cp,ne_of_gt hp]
  <;> ring

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.ball_bound
