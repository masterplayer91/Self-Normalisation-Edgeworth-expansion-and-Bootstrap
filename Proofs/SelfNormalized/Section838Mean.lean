import SelfNormalized.Section838Central
import SelfNormalized.Section838Pop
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
theorem mean_charge (law:dataClass P M κ U) (mn:0≤M) (n:ℕ)
    (F:Matrix (Fin p) (Fin p) ℝ) (s β l:ℝ) (hl:0<l):
    |∫ v,popShift n P F s β v ∂(P:Measure (Vec p))| ≤
      (mass (cArray n P F s l)*(l*√l) +
      mass (qArray n P F s l)*l*mass (linearArray n P F s β))*(1+2*M):=by
  have c : mass (cArray n P F s l)*(l*√l)=∑i,∑j,∑k,|rc n P F s i j k|:=by
    simp only [mass,Fintype.sum_prod_type,cArray,rc,abs_div,
      abs_of_pos (by positivity : 0<l*√l),sum_mul,div_mul_cancel₀ _ (by positivity : l*√l≠0)]
  have g : mass (qArray n P F s l)*l=∑i,∑j,|rg n P F s i j|:=by
    simp only [mass,Fintype.sum_prod_type,qArray,rg,apply_ite abs,abs_zero,Finset.sum_ite_eq',
      mem_univ,if_true,abs_div,abs_of_pos hl,sum_mul,div_mul_cancel₀ _ hl.ne']
  rw [pop_repr law,c,g]
  unfold mass
  simp only [sum_mul]
  simp only [mul_sum,sum_mul,←sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _=>?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _=>?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _=>?_)
  rw [abs_mul]
  refine mul_le_mul ((abs_add_le ..).trans ?_) (mom3_le law i j k) (abs_nonneg _) (by positivity)
  rw [abs_mul,mul_comm |linearArray n P F s β k|]

def movement (M κ U η A:ℝ):=
  (1+A) * normCost κ U η * (1+2*M)
theorem norm_positive (kp:0<κ) (U η:ℝ) : 0<normCost κ U η:=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (cost_nonneg kp U η 2))
    (cost_nonneg kp U η 3)
theorem charge_algebra {l x y e A S:ℝ} (lp:0<l) (mn:0≤M) (xn:0≤x) (yn:0≤y)
    (an:0≤A) (sc:1+x+y≤S) (el:e≤A*√l) :
    (y*(l*√l)+x*l*e)*(1+2*M)≤(1+A)*S*(1+2*M)*(√l)^3:=by
  have yl := mul_le_mul_of_nonneg_right (show y≤S by linarith) (show 0≤l*√l by positivity)
  have xl := mul_le_mul_of_nonneg_right (show x≤S by linarith) (show 0≤l*(A*√l) by positivity)
  have z:=add_le_add yl ((mul_le_mul_of_nonneg_left el (show 0≤x*l by positivity)).trans
    (show x*l*(A*√l)≤S*(l*(A*√l)) by rw [mul_assoc];exact xl))
  refine (mul_le_mul_of_nonneg_right z (by positivity : 0≤1+2*M)).trans_eq ?_
  rw [pow_succ,sq_sqrt lp.le]
  ring

theorem Central.level [NeZero p] (h:Central P F M κ U η (height η p) s)
    (mn:0≤M) (n:ℕ) {β A:ℝ} (an:0≤A) (el:mass (linearArray n P F s β)≤A*√(logSize 1 p)) :
    |calibrationLevel n P F s β-gaussianMaxCDF F s| ≤
      movement M κ U η A * ((√(logSize 1 p))^3/√(n:ℝ)):=by
  have lp:=zero_lt_one.trans_le (logSize_ge_one 1 p)
  rw [calibrationLevel,add_sub_cancel_left,abs_div,abs_of_nonneg (sqrt_nonneg _),←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact (mean_charge h.law mn n F s β _ lp).trans
    (charge_algebra lp mn (mass_nn _) (mass_nn _) an (h.scale n le_rfl) el)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
