import SelfNormalized.Section838Moments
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
theorem exp_error (x:ℝ) : exp x≤1+x+x^2*exp |x|:=by
  rcases le_total x 0 with h|h
  · have a:=Real.add_one_le_exp (-x)
    have e:=mul_le_mul_of_nonneg_right a (exp_nonneg x)
    rw [←exp_add,neg_add_cancel,exp_zero] at e
    have b:=mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) h
    have c:=mul_le_mul_of_nonneg_left (Real.one_le_exp (abs_nonneg x)) (sq_nonneg x)
    linarith only [e,b,c]
  · have a:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_nonneg x)
    rw [←exp_add,neg_add_cancel,exp_zero] at a
    have b:=mul_le_mul_of_nonneg_left a h
    rw [abs_of_nonneg h]
    linarith only [a,b]

def surcharge (q b x:ℝ) := 1+(exp (q*x-q*b)+exp (-q*x-q*b))
theorem charge_pos (q b x:ℝ):1≤surcharge q b x:=by
  unfold surcharge;exact le_add_of_nonneg_right (by positivity)
theorem point_exp (bb:4≤b) (hq:1≤q) (dd:|t| * b≤1) (x:ℝ) :
    exp (t*x) ≤ 1+t*x+100*(t*b)^2*surcharge q b x:=by
  have bn:0≤b:=by linarith
  have w:=charge_pos q b x
  have wn:=zero_le_one.trans w
  have bb':1≤b^2:=by nlinarith only [bb]
  have dt:|t|≤1/4:=by linarith only [dd,mul_le_mul_of_nonneg_left bb (abs_nonneg t)]
  have bound:x^2*exp |t*x| ≤100*b^2*surcharge q b x:=by
    rcases le_total |x| (2*b) with lo|hi
    · have v:=sq_le_sq.mpr (lo.trans (le_abs_self _))
      have hx:|t*x|≤2:=by rw [abs_mul];linarith only [dd,mul_le_mul_of_nonneg_left lo (abs_nonneg t)]
      have ex:exp 2≤16:=by
        have u:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1/2))) (exp_nonneg (1/2))
        rw [←exp_add,neg_add_cancel,exp_zero] at u
        have uu:exp (1/2)≤2:=by linarith only [u]
        have z:=pow_le_pow_left₀ (exp_nonneg _) uu 4
        rw [←Real.exp_nat_mul] at z
        norm_num at z
        exact z
      have m:=mul_le_mul v ((exp_le_exp.mpr hx).trans ex) (exp_nonneg _) (by positivity)
      linarith only [m,mul_le_mul_of_nonneg_left w (sq_nonneg b),sq_nonneg b]
    · have hx:|t*x|≤|x|/4:=by rw [abs_mul];linarith only [mul_le_mul_of_nonneg_right dt (abs_nonneg x)]
      have ax:|x|≤8*exp (|x|/8):=by linarith only [Real.add_one_le_exp (|x|/8)]
      have sq:=pow_le_pow_left₀ (abs_nonneg _) ax 2
      rw [sq_abs,mul_pow,←Real.exp_nat_mul] at sq
      have bd:=mul_le_mul sq (exp_le_exp.mpr hx) (exp_nonneg _) (by positivity)
      rw [mul_assoc,←exp_add] at bd
      norm_num at bd
      have h:exp (2*(|x|/8)+|x|/4) ≤ surcharge q b x:=by
        have a:=mul_le_mul_of_nonneg_right hq (by linarith : 0≤|x|-b)
        refine (exp_le_exp.mpr (show 2*(|x|/8)+|x|/4≤q*|x|-q*b by linarith only [a,hi])).trans ?_
        unfold surcharge
        rcases le_total 0 x with u|u
        · rw [abs_of_nonneg u];linarith only [exp_pos (-q*x-q*b)]
        · rw [abs_of_nonpos u,mul_neg,←neg_mul];linarith only [exp_pos (q*x-q*b)]
      linarith only [bd,h,mul_le_mul_of_nonneg_right bb' wn,wn]
  refine (exp_error _).trans (add_le_add le_rfl ?_)
  linarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg t)]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
