import SelfNormalized.Section821OneEnvelope
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge


/-- A one-sided exponential argument for bounded nonnegative rows. It uses
only the first two moments of the bounded variable. -/
theorem bounded_chernoff {α:Type} [MeasurableSpace α] [NeZero n]
    (P:ProbabilityMeasure α) (f:α→ℝ) (fm:Measurable f) {h a L H:ℝ}
    (fn:∀y,0≤f y) (fc:∀y,f y≤h/4) (hp:0<h) (lp:0≤L) (an:0≤a) (ah:a*h=2*L)
    (mean:(n:ℝ)*(∫y,f y ∂(P:Measure α))≤h/2)
    (var:(n:ℝ)*(a^2*exp (L/2))*(∫y,f y^2 ∂(P:Measure α))≤H):
    (sample P n).real {x | h ≤ ∑i,f (x i)}≤exp H/exp L:=by
  let μ:Measure α:=P
  let g:α→ℝ:=fun y=>a*f y
  have gm:Measurable g:=measurable_const.mul fm
  have gn(y):0≤g y:=mul_nonneg an (fn y)
  have cap(y):|g y|≤L/2:=by
    rw [abs_of_nonneg (gn y)]
    unfold g
    linarith only [mul_le_mul_of_nonneg_left (fc y) an,ah]
  let Q:=a^2*exp (L/2)
  have dom (y):exp (g y)≤(a*f y+Q*f y^2)+1:=by
    have q:=mul_le_mul_of_nonneg_right (add_one_le_exp (-g y)) (exp_nonneg (g y))
    rw [←exp_add,neg_add_cancel,exp_zero] at q
    have u:=mul_le_mul_of_nonneg_left q (gn y)
    have v:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_abs_self _).trans (cap y))) (sq_nonneg (g y))
    change _ ≤ (g y+Q*f y^2)+1
    rw [show Q*f y^2=g y^2*exp (L/2) by unfold Q g;ring]
    linarith only [q,u,v]
  have fi : Integrable f μ:=by
    apply (integrable_const (h/4)).mono' fm.aestronglyMeasurable
    filter_upwards with y; rw [Real.norm_eq_abs,abs_of_nonneg (fn y)];exact fc y
  have f2 : Integrable (fun y=>f y^2) μ:=by
    apply (integrable_const ((h/4)^2)).mono' (fm.pow_const 2).aestronglyMeasurable
    filter_upwards with y; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (fn y) (fc y) 2
  have gi : Integrable (fun y=>exp (g y)) μ:=by
    apply (integrable_const (exp (L/2))).mono' gm.exp.aestronglyMeasurable
    filter_upwards with y; rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (cap y))
  have m:=integral_mono gi (((fi.const_mul a).add (f2.const_mul Q)).add (integrable_const _)) dom
  simp only [Pi.add_apply] at m
  have i1:Integrable (fun x=>a*f x+Q*f x^2) μ:=(fi.const_mul a).add (f2.const_mul Q)
  rw [integral_add i1 (integrable_const _),
      integral_add (fi.const_mul a) (f2.const_mul Q),integral_const_mul,integral_const_mul] at m
  simp only [integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] at m
  have power:(∫y,exp (g y) ∂μ)^n≤exp (L+H):=by
    refine (pow_le_pow_left₀ (integral_nonneg fun _=>exp_nonneg _) (m.trans (add_one_le_exp _)) n).trans ?_
    rw [←exp_nat_mul,exp_le_exp]
    change (n:ℝ)*Q*(∫y,f y^2 ∂μ)≤H at var
    change (n:ℝ)*(∫y,f y ∂μ)≤h/2 at mean
    linarith only [var,ah,mul_le_mul_of_nonneg_left mean an]
  let E:Set (Fin n→α):={x | h ≤ ∑i,f (x i)}
  have em:MeasurableSet E:=measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _=>fm.comp (measurable_pi_apply i)))
  obtain ⟨ig,eq⟩:=spike_change P g gm cap n MeasurableSet.univ
  rw [setIntegral_univ,measureReal_univ_eq_one,mul_one] at eq
  have d: E.indicator (fun _=>exp (2*L)) ≤ (fun x=>exp (∑i,g (x i))):=by
    intro x;by_cases hx:x∈E
    · rw [indicator_of_mem hx,exp_le_exp,←ah]
      unfold g
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hx an
    · rw [indicator_of_not_mem hx];exact exp_nonneg _
  have bd:=(integral_mono ((integrable_const _).indicator em) ig d).trans (eq.le.trans power)
  rw [integral_indicator em,setIntegral_const,smul_eq_mul,show 2*L=L+L by ring,exp_add,exp_add] at bd
  rw [le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_iff_of_pos_right (exp_pos L)).mp (by linarith only [bd])

end OrdinaryWildThreeHalves.EvenFit.One
