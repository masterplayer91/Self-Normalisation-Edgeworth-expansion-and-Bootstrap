import FittedRankCancellation
import OrdinaryStandardFitted
import EmpiricalTruncation
open MeasureTheory Finset Set Real
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification GrowingGaussian EmpiricalGaussian OrdinaryCLT
def parentThird {p:ℕ}(P:RowLaw p):Tensor3 p:=fun i j k=>∫x,x i*x j*x k ∂(P:Measure (Vec p))
def rankDrift {p:ℕ}(P:RowLaw p)(a:ℝ):ℝ:=cumulantRank (correl P) a (parentThird P)+covarianceRank (P:Measure (Vec p)) id (correl P) a

theorem true_parent_rank {p:ℕ}(P:RowLaw (p+1)){κ K η a M:ℝ}
    (kp:0<κ)(Kp:0<K)(sp:spectralBounds P κ K)(std:standardRows P)(mo:momentBound P 3 M)
    (ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η)):
    let s:=((correl P,a),parentThird P)
    rankDrift P a=rawCubic s+biasCubic s ∧
    rankDrift P a+fittedDensity (correl P,a)*quantCubic s=biasCubic s ∧
    rankDrift P a+fittedDensity (correl P,a)*doubleCubic s=0:=by
  intro s
  let μ:Measure (Vec (p+1)):=P
  letI:IsProbabilityMeasure μ:=P.2
  have it:= (EmpiricalOrdinary.sup_third P mo).1
  have c(x:Vec (p+1))(i):|x i|≤‖x‖:=norm_le_pi_norm x i
  have xi(i):Integrable (fun x:Vec (p+1)=>x i) μ:=by
    apply ((integrable_const (μ:=μ) (1:ℝ)).add it).mono' (measurable_pi_apply i).aestronglyMeasurable
    filter_upwards with x
    rcases le_or_gt ‖x‖ 1 with sm|lg
    · change |x i|≤1+‖x‖^3;linarith only [c x i,sm,show 0≤‖x‖^3 by positivity]
    · change |x i|≤1+‖x‖^3
      have h:‖x‖≤‖x‖^3:=by simpa using (pow_le_pow_right₀ lg.le (show (1:ℕ)≤3 by decide))
      linarith only [c x i,h]
  have iii(i j k):Integrable (fun x:Vec (p+1)=>x i*x j*x k) μ:=by
    apply it.mono' (show Measurable (fun x:Vec (p+1)=>x i*x j*x k) from by fun_prop).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (c x i) (c x j) (abs_nonneg _) (norm_nonneg _)) (c x k) (abs_nonneg _) (by positivity)
  have sy(i j:Fin (p+1)):correl P i j=correl P j i:=by unfold correl;simp only [mul_comm]
  have rss:spectrum (Matrix.of (correl P)) κ K:=by intro x;simpa [GaussianOrthant.bil,mul_assoc] using sp x
  exact fitted_rank_cancellation μ id (correl P) sy (fun i=>(std i).2) kp Kp rss ep eu ha (parentThird P)
    (fun i=>(std i).1) xi iii (fun _ _ _=>rfl)

/-- The conditional version uses the empirical skewness of the actual
centered draws. Its identities are pointwise on every regular parent;
one may therefore use them again on an outer bootstrap draw. -/
theorem empirical_parent_rank {p n:ℕ}[NeZero n](x:Rows n (p+1)){κ K η a:ℝ}
    (vp:∀i,0 < inSample x i i)(kp:0<κ)(Kp:0<K)(sp:spectralBounds (standardizedFitted x (varianceScale x)) κ K)
    (ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η)):
    let P:=standardizedFitted x (varianceScale x)
    let s:=((correl P,a),parentThird P)
    rankDrift P a=rawCubic s+biasCubic s ∧ rankDrift P a+fittedDensity (correl P,a)*quantCubic s=biasCubic s ∧
    rankDrift P a+fittedDensity (correl P,a)*doubleCubic s=0 ∧
    ∀i j k,parentThird P i j k=(n:ℝ)⁻¹*∑t,((varianceScale x i*centered x t i)*(varianceScale x j*centered x t j)*(varianceScale x k*centered x t k)):=by
  intro P s
  have mo:=standardFitted_moment x (varianceScale x) (norm_nonneg (varianceScale x)) (fun i=>norm_le_pi_norm (varianceScale x) i)
  obtain ⟨D,A,B⟩:=true_parent_rank P kp Kp sp (standardizedFitted_std x vp) mo ep eu ha
  refine ⟨D,A,B,?_⟩
  intro i j k;unfold parentThird
  exact standardizedFitted_int x _ (fun y=>y i*y j*y k) (by fun_prop)

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.empirical_parent_rank
