import SelfNormalized.Section819OneSkew
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

variable {z d:ℂ}
def Matches (ν : ProbabilityMeasure ℝ) := (∫ w : ℝ, w^3 ∂(ν:Measure ℝ)) = 1

theorem single_small (wgt:weightClass ν B) (match3 : Matches ν) (h:B*radius z d ≤ 1) :
    ‖tangentWildFactor ν z d - (1+core z d+skew z d)‖ ≤
      (exp 1 + 4)*(B*radius z d)^4 := by
  have iw (j:ℕ):Integrable (fun w:ℝ=>((w^j:ℝ):ℂ)) (ν:Measure ℝ):=
    (integrable_const (B^j)).mono'
      (show Continuous (fun w:ℝ=>((w^j:ℝ):ℂ)) by fun_prop).aestronglyMeasurable
      (wgt.2.2.mono fun w hw=>by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_pow]
          using pow_le_pow_left₀ (abs_nonneg w) hw j)
  obtain ⟨iq, eq⟩:=mean_quad wgt (core z d)
  have ip:=iphase wgt h
  let f : ℝ→ℂ:=fun w=>1+((w^2:ℝ):ℂ)*core z d+((w^1:ℝ):ℂ)*z+((w^3:ℝ):ℂ)*skew z d
  have ie:Integrable f (ν:Measure ℝ):=(iq.add ((iw 1).mul_const z)).add ((iw 3).mul_const _)
  have em:(∫ w,f w ∂(ν:Measure ℝ))=1+core z d+skew z d:=by
    unfold f
    erw [integral_add (iq.add ((iw 1).mul_const z)) ((iw 3).mul_const (skew z d)),
      integral_add iq ((iw 1).mul_const z),eq,integral_mul_const,integral_mul_const,
      integral_complex_ofReal,integral_complex_ofReal]
    unfold Matches at match3
    simp [wgt.1,match3]
  change ‖(∫ w,phase z d w ∂(ν:Measure ℝ))-(1+core z d+skew z d)‖ ≤ _
  rw [←em,←integral_sub ip ie]
  refine (norm_integral_le_of_norm_le_const (C:=(exp 1 + 4)*(B*radius z d)^4) ?_).trans (by simp)
  filter_upwards [wgt.2.2] with w hw
  have sc:=scaled w hw z d
  have t:=cubic_small (sc.trans h)
  have ce:f w = 1+(w:ℂ)*z+core ((w:ℂ)*z) ((w:ℂ)^2*d)+skew ((w:ℂ)*z) ((w:ℂ)^2*d):=by
    unfold f core skew;push_cast;ring
  rw [ce]
  exact t.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rnon _ _) sc 4) (by positivity))

end OrdinaryWildThreeHalves.EvenFit.One
