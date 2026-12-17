import SelfNormalized.Section817FitDirect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

def rowPrice (B:ℝ) := tangentTaylorConstant (B+B^2)*B^3 + B+B^2+1

theorem rowPrice_nonneg (bn:0≤B) : 0≤rowPrice B :=by
  unfold rowPrice tangentTaylorConstant;positivity

theorem tilt_bound {w:ℝ} (hw:|w|≤B) (z d:ℂ) :
    tilt z d w ≤ B*radius z d + B^2*radius z d^2:=by
  have bn:0≤B:=(abs_nonneg w).trans hw
  have zr:|z.re|≤radius z d:=(Complex.abs_re_le_norm _).trans
    (le_add_of_nonneg_right (sqrt_nonneg _))
  have dr:|d.re|≤radius z d^2:=(Complex.abs_re_le_norm _).trans
    ((le_add_of_nonneg_left (sq_nonneg ‖z‖)).trans (rsq z d))
  refine (le_abs_self _).trans ((abs_sub ..).trans ?_)
  rw [abs_mul,abs_mul,abs_pow,mul_comm B,mul_comm (B^2)]
  exact add_le_add (mul_le_mul zr hw (abs_nonneg _) (rnon ..))
    (mul_le_mul dr (pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity) (sq_nonneg _))

theorem row_real (wgt:weightClass ν B) (bn:0≤B) {z d:ℂ} (hz:z.im=0) (hd:d.im=0):
    mg ν z d ≤ exp ((core z d).re + rowPrice B*radius z d^3):=by
  let r:=radius z d
  have rn:0≤r:=rnon ..
  by_cases sm:r≤1
  · have u:=tangent_wild_factor (b:=B+B^2) ν wgt z d (by
      intro w hw
      simp only [Complex.sub_re,Complex.mul_re,←Complex.ofReal_pow,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,mul_comm w,mul_comm (w^2)]
      exact (tilt_bound hw z d).trans (add_le_add
        (mul_le_of_le_one_right bn sm) (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ rn sm))))
    rw [fit_real_tangent hz hd] at u
    have q:=(Complex.re_le_norm _).trans u
    rw [Complex.sub_re,Complex.ofReal_re,show (1+z^2/2-d)=(1:ℂ)+core z d by unfold core;ring,
      Complex.add_re,Complex.one_re] at q
    apply le_trans _ (Real.add_one_le_exp _)
    unfold rowPrice
    change mg ν z d - (1+(core z d).re) ≤ tangentTaylorConstant (B+B^2)*B^3*radius z d^3 at q
    linarith only [q,show 0≤(B+B^2+1)*radius z d^3 by have:=rnon z d;positivity]
  · have q:(1:ℝ)≤r:=le_of_not_ge sm
    have a:r≤r^3:=le_self_pow₀ q (by decide)
    have b:r^2≤r^3:=pow_le_pow_right₀ q (by decide)
    have f:= (Complex.abs_re_le_norm (core z d)).trans (core_le z d)
    have zc:0≤tangentTaylorConstant (B+B^2)*B^3*r^3:=by unfold tangentTaylorConstant;positivity
    unfold mg
    refine (integral_mono_ae (tilt_price wgt z d).1 (integrable_const
      (μ:=(ν:Measure ℝ)) (exp ((core z d).re+rowPrice B*r^3))) ?_).trans_eq (by simp [r])
    filter_upwards [wgt.2.2] with w hw
    apply exp_le_exp.mpr
    refine (tilt_bound hw z d).trans ?_
    change B*r+B^2*r^2≤_
    change |(core z d).re|≤r^2 at f
    unfold rowPrice
    linarith only [mul_le_mul_of_nonneg_left a bn,mul_le_mul_of_nonneg_left b
        (sq_nonneg B),b,(abs_le.mp f).1,zc]



def entryFee (B:ℝ) (z d u v:ℂ):=B*‖z-u‖ + B^2*‖d-v‖

theorem row_move (wgt:weightClass ν B) (z d u v:ℂ) :
    mg ν z d ≤ exp (entryFee B z d u v)*mg ν u v :=by
  unfold mg
  rw [←integral_const_mul]
  refine integral_mono_ae (tilt_price wgt z d).1
    ((tilt_price wgt u v).1.const_mul _) ?_
  filter_upwards [wgt.2.2] with w hw
  rw [←exp_add,exp_le_exp]
  have a:=mul_le_mul (Complex.abs_re_le_norm (z-u)) hw (abs_nonneg _) (norm_nonneg _)
  have b:=mul_le_mul (Complex.abs_re_le_norm (d-v)) (pow_le_pow_left₀ (abs_nonneg w) hw 2)
      (by positivity) (norm_nonneg _)
  rw [←abs_mul,Complex.sub_re] at a
  rw [←abs_pow,←abs_mul,Complex.sub_re] at b
  unfold tilt entryFee
  linarith only [(abs_le.mp a).2,(abs_le.mp b).1]

theorem row_two (wgt:weightClass ν B) (bn:0≤B) {z d u v:ℂ} (hu:u.im=0) (hv:v.im=0) :
    let a:=exp ((core u v).re+rowPrice B * radius u v^3 + entryFee B z d u v)
    ‖tangentWildFactor ν z d‖ ≤ a ∧ ‖tangentWildFactor ν (-z) d‖ ≤ a:=by
  intro a
  constructor
  · refine (tilt_price wgt z d).2.trans ((row_move wgt z d u v).trans ?_)
    exact (mul_le_mul_of_nonneg_left (row_real wgt bn hu hv)
      (exp_nonneg _)).trans_eq (by rw [mul_comm,←exp_add])
  · refine (tilt_price wgt (-z) d).2.trans ((row_move wgt (-z) d (-u) v).trans ?_)
    have ni:(-u).im=0:=by simp [hu]
    refine (mul_le_mul_of_nonneg_left (row_real wgt bn ni hv) (exp_nonneg _)).trans_eq ?_
    rw [mul_comm,←exp_add]
    simp only [a,core,radius,entryFee,neg_sq,norm_neg,neg_sub_neg,norm_sub_rev]

end OrdinaryWildThreeHalves.EvenFit
