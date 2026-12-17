import ScalarSignedTransform
import AdaptiveDamping
noncomputable section
open Complex MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators NNReal Topology
namespace SelfNormalized.ScalarTangent
open ScalarEdgeworth CriticalProducts GaussianSymbols
theorem poly_density_zero (k : ℕ) :
    Tendsto (fun x : ℝ => x^k*density x) atTop (𝓝 0) := by
  have hp := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0:ℝ)<1/2) (k:ℝ)).tendsto_zero_of_tendsto
      ((Real.tendsto_exp_atBot).comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -((1:ℝ)/2)<0)))
  have hh := hp.const_mul ((Real.sqrt (2*Real.pi))⁻¹)
  simp only [mul_zero, Real.rpow_natCast] at hh
  apply hh.congr
  intro x
  rw [density_closed]
  rw [show -(1/2:ℝ)*x^2 = -(x^2)/2 by ring]; ring

def tangentScore (b x y:ℝ):ℝ :=1+b*((y^3-3*y)/6-x*(y^2-1)/2)

theorem pow_density_integrable (k:ℕ):Integrable (fun y:ℝ=>y^k*density y) :=by
  have hh: (-1:ℝ)<(k:ℝ):=lt_of_lt_of_le (by norm_num :(-1:ℝ)<0) (Nat.cast_nonneg k)
  have h:=(integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=(k:ℝ)) (by norm_num) hh).const_mul ((sqrt (2*Real.pi))⁻¹)
  simp only [Real.rpow_natCast] at h
  apply h.congr;filter_upwards with y;rw [density_closed,show -(1/2:ℝ)*y^2= -y^2/2 by ring];ring

theorem score_tail (x b:ℝ) :
    (∫y in Ioi x,tangentScore b x y*density y) =
      survival (gaussianReal 0 1) x - b*(1+2*x^2)*density x/6 :=by
  let f:=fun y:ℝ=> -((y^2-1)/6-x*y/2)*density y
  let diff:=fun y:ℝ=>((y^3-3*y)/6-x*(y^2-1)/2)*density y
  have hd (y:ℝ): HasDerivAt f (diff y) y:=by
    have ii:=hasDerivAt_id y
    convert (((((ii.pow 2).sub_const 1).div_const 6).sub ((ii.const_mul x).div_const 2)).neg.mul (density_derivative y)) using 1
    dsimp [diff];ring
  have d0:=poly_density_zero 0
  have d1:=poly_density_zero 1
  have d2:=poly_density_zero 2
  simp only [pow_zero,one_mul] at d0
  simp only [pow_one] at d1
  have lim0:=(((d2.sub d0).div_const 6).sub ((d1.const_mul x).div_const 2)).neg
  have lim:Tendsto f atTop (𝓝 0):=by
    simp only [sub_zero,mul_zero,zero_div,neg_zero] at lim0
    apply lim0.congr;intro y;dsimp [f];ring
  have i0:Integrable density:=integrable_gaussianPDFReal 0 1
  have i1:=pow_density_integrable 1
  have i2:=pow_density_integrable 2
  have i3:=pow_density_integrable 3
  simp only [pow_one] at i1
  have id:Integrable diff:=by
    apply (((i3.sub (i1.const_mul 3)).div_const 6).sub (((i2.sub i0).const_mul x).div_const 2)).congr
    filter_upwards with y;dsimp [diff];ring
  have ic:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=x) (fun y _=>hd y) id.integrableOn lim
  have expa (y:ℝ):tangentScore b x y*density y=density y+b*diff y:=by dsimp [tangentScore,diff];ring
  simp_rw [expa];rw [integral_add i0.integrableOn (id.const_mul _).integrableOn,integral_const_mul,ic,
    GaussianTailMoment.integral_density_tail];unfold f;ring

theorem tilted_wick_integrable (m:ℕ) {z:ℂ} (nz:z≠0):
    Integrable (fun y:ℝ=>(wick m y:ℂ)*Complex.exp (z*y)) normal:=by
  by_contra neg
  have f:=wick_transform m z
  rw [integral_undef neg] at f
  exact (mul_ne_zero (pow_ne_zero _ nz) (Complex.exp_ne_zero _)) f.symm

theorem score_transform (b x:ℝ) (z:ℂ) (nz:z≠0):
    (∫y:ℝ,(tangentScore b x y:ℂ)*Complex.exp (z*y) ∂normal)=
      Complex.exp (z^2/2)*(1+(b:ℂ)*(z^3/6-(x:ℂ)*z^2/2)) :=by
  let f:=fun (j:ℕ) (y:ℝ)=>(wick j y:ℂ)*Complex.exp (z*y)
  have e (y:ℝ):(tangentScore b x y:ℂ)*Complex.exp (z*y)=
    f 0 y+(b:ℂ)*(f 3 y/6-(x:ℂ)*f 2 y/2):=by
      simp [tangentScore,f,wick];ring
  have ii (j:ℕ):Integrable (f j) normal:=tilted_wick_integrable _ nz
  have est j:(∫y,f j y ∂normal)=z^j*Complex.exp (z^2/2):=wick_transform _ _
  have ip:Integrable (fun y:ℝ=>f 3 y/6-(x:ℂ)*f 2 y/2) normal:=((ii 3).div_const 6).sub (((ii 2).const_mul (x:ℂ)).div_const 2)
  simp_rw [e];rw [integral_add (ii 0) (ip.const_mul (b:ℂ)),
    integral_const_mul,integral_sub ((ii 3).div_const 6) (((ii 2).const_mul (x:ℂ)).div_const 2),
    integral_div,integral_div,integral_const_mul,est,est,est];ring
end SelfNormalized.ScalarTangent
