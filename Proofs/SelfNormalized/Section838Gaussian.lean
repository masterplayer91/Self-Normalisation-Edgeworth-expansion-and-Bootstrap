import SelfNormalized.Section838Padding
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
theorem lin_int (v:Vec p) (E:Set (Vec p)): IntegrableOn (fitLinear v) E (fitStd p):=by
  have mv:MemLp (fitLinear v) 2 (fitStd p):=
    memLp_finset_sum _ (fun i _ => (fit_hermite_mem (fitIndex i)).const_mul (v i))
  exact (mv.integrable (by norm_num)).integrableOn

variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} (h:Window V E κ q s b μ)
include h

theorem Window.quad (i j:Fin k):
    |∫w in E,fitQuadratic (V i) (V j) w ∂fitStd p| ≤ 73*b^2*μ:=by
  obtain ⟨kp,hq,_,qb,ib,hp,hm,he,en⟩:=h
  have hb:0≤b:=by linarith
  let a:=V i
  let y:=V j
  have ea:OrdinaryWildThreeHalves.energy a≤1/κ:=en i
  have ey:OrdinaryWildThreeHalves.energy y≤1/κ:=en j
  have sq(v:Vec p)(h:OrdinaryWildThreeHalves.energy v≤1/κ):= mask_sq_mean v hq hb E hp hm
    (le_trans (by gcongr) he)
  have quad:|∫w in E,fitQuadratic a y w ∂fitStd p| ≤(2*(4*b^2+32)+1/κ)*μ:=by
    have i(v:Vec p):=(linear_sq v).integrableOn (s:=E)
    have c:IntegrableOn (fun _:Vec p=>1/κ) E (fitStd p):=integrable_const _
    have h:=integral_mono (μ:=(fitStd p).restrict E)
      (((fit_quadratic_mem a y).integrable (by norm_num)).abs.integrableOn)
      (((i a).add (i y)).add c) (fun w=>mask_quad_abs ea ey w)
    erw [integral_add ((i a).add (i y)) c,integral_add (i a) (i y),setIntegral_const,smul_eq_mul] at h
    refine abs_integral_le_integral_abs.trans ?_
    linarith only [h,sq a ea,sq y ey,mul_le_mul_of_nonneg_right hm (by positivity : 0≤1/κ)]

  exact quad.trans (mul_le_mul_of_nonneg_right (by nlinarith) hp.le)

theorem Window.lin (i:Fin k):
    |∫w in E,fitLinear (V i) w ∂fitStd p| ≤ 37*b*μ:=by
  obtain ⟨kp,hq,_,qb,ib,hp,hm,he,en⟩:=h
  have hb:0<b:=by linarith
  let v:=V i
  have sq:=mask_sq_mean v hq hb.le E hp hm
    (le_trans (by have := en i;unfold v;gcongr) he)
  have c:IntegrableOn (fun _:Vec p=>b^2) E (fitStd p):=integrable_const _
  have ii:=(linear_sq v).integrableOn (s:=E)
  have le (x:ℝ):b*|x|≤x^2+b^2:=by nlinarith [sq_nonneg (|x|-b),sq_abs x]
  have w:=integral_mono (μ:=(fitStd p).restrict E) (((lin_int v E).abs).const_mul b)
    (ii.add c) (fun z=>le (fitLinear v z))
  erw [integral_const_mul,integral_add ii c,setIntegral_const,smul_eq_mul] at w
  refine abs_integral_le_integral_abs.trans (le_of_mul_le_mul_left (w.trans ?_) hb)
  linarith only [sq,mul_le_mul_of_nonneg_right hm (sq_nonneg b),
    mul_le_mul_of_nonneg_right (show 1≤b^2 by nlinarith) hp.le]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
