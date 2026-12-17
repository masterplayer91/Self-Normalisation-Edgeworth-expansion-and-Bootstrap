import SelfNormalized.Section827JoinArea
import SelfNormalized.Section823RunCoverage
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

namespace Pop

theorem square_from_move {y w A F:ℝ} (wn:0≤w) (fn:0≤F) (bd:|y|≤4)
    (h:|y|≤A*√w+F*w):y^2≤(A^2+8*F)*w:=by
  have s:=sq_nonneg (|y|-A*√w)
  have e:(A*√w)^2=A^2*w:=by rw [mul_pow,sq_sqrt wn]
  rw [sub_sq,e] at s
  have v:=mul_le_mul_of_nonneg_right h (abs_nonneg y)
  have u:=mul_le_mul_of_nonneg_left bd (mul_nonneg fn wn)
  nlinarith only [v,u,s,sq_abs y]

def expectedMove (P:RowLaw p) (n:ℕ) (a:ℝ):ℝ:=∫x,displacement a x ∂sample P n
def excess (P:RowLaw p) (n:ℕ) (a:ℝ):ℝ:=
  |cdf P n a-a-expectedMove P n a| + ∫x,displacement a x^2 ∂sample P n

theorem excess_small (P:RowLaw p) (n:ℕ) (ap:0<a) (au:a<1):excess P n a≤21:=by
  obtain ⟨i,j⟩:=disp_int P ap au n
  have b:|expectedMove P n a|≤4:=by
    refine abs_integral_le_integral_abs.trans ((integral_mono i.abs (integrable_const (4:ℝ))
      (disp_le ap au)).trans ?_)
    simp
  have d:(∫x,displacement a x^2 ∂sample P n)≤16:=by
    refine (integral_mono j (integrable_const (16:ℝ)) ?_).trans (by simp)
    intro x
    change displacement a x^2≤16
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (disp_le ap au x) 2).trans_eq (by norm_num)
  have c:cdf P n a≤1:=measureReal_le_one
  have e:0≤cdf P n a:=measureReal_nonneg
  unfold excess
  have h:|cdf P n a-a-expectedMove P n a|≤5:=by
    rw [abs_le] at b ⊢
    constructor <;> linarith
  linarith only [h,d]

def residual (P:RowLaw p) (n:ℕ) (a:ℝ):ℝ:=
  rankMove (n:=n) P a (displacement a)+expectedMove P n a

theorem crossing_identity (P:RowLaw p) (n:ℕ) (ap:0<a) (au:a<1):
    coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a-residual P n a =
      cdf P n a-a-expectedMove P n a:=by
  have eq:coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a=
      (sample P n).real {x|rawRank x≤a-displacement a x}:=by
    simp only [displacement,sub_sub_cancel];rfl
  rw [eq, residual]
  have j:=rankMove_identity P a (displacement (n:=n) a) (disp_meas ap au)
  change (sample P n).real _ = cdf P n a + rankMove (n:=n) P a (displacement a) at j
  rw [j]
  ring

#print axioms crossing_identity
end Pop

end SelfNormalized.TwoRunBounds
end
