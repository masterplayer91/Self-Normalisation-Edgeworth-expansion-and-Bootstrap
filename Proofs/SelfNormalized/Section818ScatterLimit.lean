import SelfNormalized.Section818ScatterTransform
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

def realBound (A B L:ℝ):=L*A*B + L*(A^2+1)*B^2

theorem square_cap (dp:1≤D) (ln:0≤L) (sp:0<σ) {x:ℝ}
    (rs:|r|≤L*(D+1/σ)) (mx:|x|≤A/√D) (q:x^4≤σ^2) :
    |r| * x^2 ≤ L*(A^2+1):=by
  have d0:=zero_lt_one.trans_le dp
  have a:x^2≤A^2/D:=by
    simpa only [sq_abs,div_pow,sq_sqrt d0.le] using pow_le_pow_left₀ (abs_nonneg _) mx 2
  have b:x^2≤σ:=(sq_le_sq₀ (sq_nonneg _) sp.le).mp
    ((show (x^2)^2=x^4 by ring).le.trans q)
  refine (mul_le_mul_of_nonneg_right rs (sq_nonneg _)).trans ?_
  rw [mul_assoc,add_mul,one_div,inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (by rw [mul_comm]; exact (le_div_iff₀ d0).mp a)
    ((div_le_one sp).mpr b)) ln

theorem cap_tilt (d:Vec n) (dp:1≤D) (ln:0≤L) (bn:0≤B) (sp:0<σ)
    (ts:|t|≤L*√D) (rs:|r|≤L*(D+1/σ))
    (mx:∀i,|d i|≤A/√D) (four:(∑i,d i^4)≤σ^2) (u:ℝ)
    (i:Fin n) (w:ℝ) (hw:|w|≤B):
    |tilt (phase1 d t u i) (phase2 d t r u i) w|≤realBound A B L:=by
  have dp':=zero_lt_one.trans_le dp
  have b:=square_cap dp ln sp rs (mx i)
    ((single_le_sum (s:=univ) (f:=fun j=>d j^4) (fun _ _=>by positivity) (mem_univ i)).trans four)
  have a:|t| * |d i|≤L*A:=(mul_le_mul ts (mx i) (abs_nonneg _) (by positivity)).trans_eq
    (by field_simp;ring)
  simp only [tilt,phase1,phase2,waveArgument,Complex.add_re,Complex.mul_re,
    Complex.I_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  refine (abs_sub ..).trans ?_
  simp only [abs_mul,abs_neg,abs_pow,sq_abs,realBound]
  exact add_le_add (mul_le_mul a hw (abs_nonneg _) ((by positivity:0≤|t| *|d i|).trans a))
    (mul_le_mul b (by simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2) (sq_nonneg _)
      (by positivity))

end Scatter

end OrdinaryWildThreeHalves.EvenFit
