import SelfNormalized.Section838Smooth
import SelfNormalized.Section838Central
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
open EvenFit.One.Trilinear (tensor unit)
variable (law:dataClass P M κ U) (fac:∀i j,(∑a,F i a*F j a)=correl P i j)
include law fac

theorem has_cut [NeZero p] (lo:0<a) (hi:a<1):
    ∃t,gaussianMaxCDF F t=a:=by
  let r := √(2*(log p-log a-log (1-a)))
  have rn : 0≤r:=sqrt_nonneg _
  have g:=left_tail law fac (neg_nonpos.mpr rn)
  rw [neg_sq] at g
  have l₁:=Real.log_nonpos lo.le hi.le
  have l₂:=Real.log_nonpos (sub_nonneg.mpr hi.le) (sub_le_self _ lo.le)
  have l₃:=Real.log_natCast_nonneg p
  have eq:r^2=2*(log p-log a-log (1-a)):=sq_sqrt (by linarith)
  have u:=gaussian_maximum_right_tail P F law fac rn
  have ll:gaussianMaxCDF F (-r)≤a:=g.trans ((exp_le_exp.mpr
    (show -r^2/2≤log a by linarith)).trans_eq (exp_log lo))
  have q : (0:ℝ)<p:=by exact_mod_cast NeZero.pos p
  have rr : a ≤ gaussianMaxCDF F r:=by
    have b : (p:ℝ)*exp (-r^2/2) ≤ 1-a:=by
      rw [←Real.log_le_log_iff (by positivity) (by linarith), Real.log_mul q.ne' (exp_pos _).ne',log_exp]
      linarith
    linarith only [b,u]
  obtain ⟨t,_,e⟩:=intermediate_value_Icc (show -r≤r by linarith) (cdf_cont law fac).continuousOn
    (show a ∈ Set.Icc _ _ from ⟨ll,rr⟩)
  exact ⟨t,e⟩

theorem row_cont (n:ℕ) (u:Vec p): Continuous (fun s=>rowFunction n P F s u):=by
  unfold rowFunction affinePartial affineLayer
  apply continuous_finset_sum;intro i _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum;intro J _
  by_cases e:J=∅
  · simp only [rowTerm,if_pos e];exact continuous_const
  simp only [rowTerm,if_neg e]
  apply continuous_finset_sum;intro a _
  apply continuous_finset_sum;intro b _
  apply continuous_finset_sum;intro c _
  exact (tensor_cont law fac (coreIndex J) _ _ _ _).mul continuous_const

theorem gram_cont (n:ℕ) (v:Table p):Continuous (fun s=>gramResponse n P F s v):=by
  simp only [gramResponse,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  apply continuous_finset_sum;intro i _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum;intro J _
  by_cases e:J=∅
  · simp only [gramLayer,if_pos e,LinearMap.zero_apply];exact continuous_const
  simp only [gramLayer,if_neg e,LinearMap.comp_apply]
  exact slope_cont law fac (coreIndex J) _ _

theorem lin_cont (n:ℕ) (v:Vec p):Continuous (fun s=>linearResponse n P F s v):=by
  unfold linearResponse affinePartial affineLayer
  apply continuous_finset_sum;intro i _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum;intro J _
  unfold linLayer leg
  apply continuous_finset_sum;intro a _
  apply continuous_finset_sum;intro b _
  exact continuous_const.mul (cone_cont law fac (coreIndex J)
    ((fit_quadratic_mem _ _).integrable (by norm_num)))

theorem calibration_cont (n:ℕ) {β:ℝ→ℝ} (hβ:Continuous β):
    Continuous (fun s=>calibrationLevel n P F s (β s)):=by
  unfold calibrationLevel
  simp_rw [pop_repr law]
  apply (cdf_cont law fac).add
  apply Continuous.div_const
  apply continuous_finset_sum;intro i _
  apply continuous_finset_sum;intro j _
  apply continuous_finset_sum;intro k _
  apply Continuous.mul _ continuous_const
  apply Continuous.add
  · unfold rc EvenFit.One.Trilinear.coeff
    have a:=row_cont law fac n
    exact ((((a _).sub (a _)).sub (a _)).sub (a _)).div_const _
  · exact (hβ.mul (lin_cont law fac n (unit k))).mul (gram_cont law fac n (basisTable i j))
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
