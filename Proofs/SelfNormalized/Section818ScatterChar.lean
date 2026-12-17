import SelfNormalized.Section818ScatterDamp
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}

variable {Ω:Type*} [MeasurableSpace Ω]

theorem transform_tilt (μ:Measure Ω) [IsProbabilityMeasure μ] (h X:Ω→ℝ)
    (xm:Measurable X) (u:ℝ):
    charFun ((μ.tilted h).map X) u =
      (∫w,(exp (h w):ℂ)*Complex.exp ((u:ℂ)*(X w:ℂ)*Complex.I) ∂μ) /
        ((∫w,exp (h w) ∂μ):ℂ):=by
  rw [charFun_apply_real,integral_map xm.aemeasurable
    (by apply Continuous.aestronglyMeasurable;fun_prop),integral_tilted,←integral_div]
  refine integral_congr_ae (ae_of_all _ (fun x=>?_))
  simp only [Complex.real_smul,Complex.ofReal_div,div_mul_eq_mul_div,integral_complex_ofReal]

theorem product_decay (wt:weightClass ν B) (gap:ScalarGap ν c)
    (z a:Fin n→ℂ) (bound:∀i w,|w|≤B→ |tilt (z i) (a i) w|≤T):
    ‖∏i,tangentWildFactor ν (z i) (a i)‖≤(∏i,mg ν (z i) (a i))*
      exp (-(exp (-(2*T))*c)*∑i,min 1 ((z i).im^2)):=by
  rw [norm_prod,mul_sum,exp_sum,←prod_mul_distrib]
  exact prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>damped_at wt gap _ _ T (bound i))

def slope (c T:ℝ):=exp (-(2*T))*c/4
theorem slope_positive (cp:0<c) (T:ℝ):0<slope c T:=by unfold slope;positivity

theorem exp_loss (sp:0<σ) (cp:0<c) :
    exp (-c*(1/(4*σ^2)))≤4/c*σ^2:=by
  rw [neg_mul,exp_neg,←one_div]
  have h:=le_trans (le_add_of_nonneg_right (by norm_num:(0:ℝ)≤1))
    (Real.add_one_le_exp (c*(1/(4*σ^2))))
  refine (one_div_le_one_div_of_le (by positivity) h).trans_eq ?_
  field_simp

end Scatter

end OrdinaryWildThreeHalves.EvenFit
