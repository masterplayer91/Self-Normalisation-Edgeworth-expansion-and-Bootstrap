import SelfNormalized.Section838Exp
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
theorem lin_point (hq:1≤q) (bb:4≤b) (x:ℝ):
    |x|≤b*surcharge q b x:=by
  have bn:0≤b:=by linarith
  have g:=charge_pos q b x
  rcases le_total |x| b with lo|hi
  · exact lo.trans (le_mul_of_one_le_right bn g)
  have sq:=mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hi)
  have h:=Real.add_one_le_exp (q*|x|-q*b)
  have e:exp (q*|x|-q*b)≤exp (q*x-q*b)+exp (-q*x-q*b):=by
    rcases le_total 0 x with i|i
    · rw [abs_of_nonneg i];exact le_add_of_nonneg_right (exp_nonneg _)
    · rw [abs_of_nonpos i,mul_neg,←neg_mul];exact le_add_of_nonneg_left (exp_nonneg _)
  have a:=mul_le_mul_of_nonneg_right (show 1≤b by linarith)
    (add_nonneg (exp_nonneg (q*x-q*b)) (exp_nonneg (-q*x-q*b)))
  unfold surcharge
  linarith only [h,e,a,sq]

theorem point_error (hq:1≤q) (bb:4≤b) (x:ℝ) (en:0≤L) (eb:L≤b^2) (t:ℝ):
    let y:=exp (t*x-t^2*L/2)
    |y-(1+t*x)|≤100*(t*b)^2*(surcharge q b x+y):=by
  intro y
  have py:0≤y:=exp_nonneg _
  have g:=charge_pos q b x
  have h:0≤surcharge q b x:=zero_le_one.trans g
  have c:=mul_nonneg (sq_nonneg t) en
  have ee:=mul_le_mul_of_nonneg_left eb (sq_nonneg t)
  have d:=mul_le_mul_of_nonneg_left g (sq_nonneg (t*b))
  have j:=mul_nonneg (sq_nonneg (t*b)) py
  have w:=sq_nonneg (t*b)
  apply abs_le.mpr;constructor
  · have lower:t*x-t^2*L/2+1≤y:=add_one_le_exp _
    linarith only [ee,d,j,w,lower]
  · rcases le_total (|t| * b) 1 with lo|hi
    · have small:=point_exp bb hq lo x
      have f:y≤exp (t*x):=exp_le_exp.mpr (sub_le_self _ (by positivity))
      linarith only [small,f,j]
    · have dd:1≤(t*b)^2:=by
        rw [←sq_abs,abs_mul,abs_of_nonneg (show 0≤b by linarith)]
        nlinarith only [hi]
      have a:|t| * b≤(t*b)^2:=by
        rw [←sq_abs,abs_mul,abs_of_nonneg (show 0≤b by linarith)]
        nlinarith only [hi]
      have m:=mul_le_mul_of_nonneg_left (lin_point hq bb x) (abs_nonneg t)
      rw [← abs_mul,←mul_assoc] at m
      linarith only [neg_le_abs (t*x),m,mul_le_mul_of_nonneg_right a h,
        mul_le_mul_of_nonneg_right dd py,d,w,j]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
