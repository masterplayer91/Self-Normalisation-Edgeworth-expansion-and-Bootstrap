import SelfNormalized.Section819DiagonalHerm
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

/-- Exponential tilting of a linear score, evaluated using the product
Gaussian transform. -/
theorem mask_mgf (v:Vec p) (q b:ℝ) :
    Integrable (fun w=>exp (q*fitLinear v w-b)) (fitStd p) ∧
    (∫ w,exp (q*fitLinear v w-b) ∂fitStd p)=exp (q^2*energy v/2-b):=by
  let z:=fun i=>(↑(q*v i):ℂ)
  have eq: (fun w=>(1:ℂ)*fitPhase z w) = fun w=> (↑(exp (q*fitLinear v w)):ℂ):=by
    funext w
    simp only [fitPhase,fitLinear,herm_one_real,one_mul,Complex.ofReal_exp,mul_sum,
      Complex.ofReal_sum,Complex.ofReal_mul,z,mul_assoc]
  have mg : fitCore z=(↑(exp (q^2*energy v/2)):ℂ):=by
    simp only [fitCore,z,energy,mul_sum,sum_div,mul_pow,Complex.ofReal_exp,Complex.ofReal_sum,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have ii:=(fit_unit p).intg z
  have ee:=(fit_unit p).transform z
  simp only [Complex.ofReal_one] at ii ee
  rw [eq] at ii
  rw [eq,mg,one_mul,integral_complex_ofReal,Complex.ofReal_inj] at ee
  simp_rw [exp_sub]
  exact ⟨(by simpa only [Complex.ofReal_re] using ii.re.div_const (exp b)),by rw [integral_div,ee]⟩

theorem mask_sq_point {q v:ℝ} (hq:1≤q) (hv:0≤v) (x:ℝ):
    x^2 ≤ 4*v^2 + 16*(exp (q*x-q*v)+exp (-q*x-q*v)):=by
  have aux (a:ℝ)(ha:2*v≤a):a^2≤16*exp (q*a-q*v):=by
    have g:=exp_le_exp.mpr (show a/4+a/4≤q*a-q*v by nlinarith)
    rw [exp_add] at g
    have l:=add_one_le_exp (a/4)
    nlinarith [exp_pos (a/4),sq_nonneg (exp (a/4)-a/4)]
  rcases le_total (2*v) x with h|h
  · linarith [aux x h,sq_nonneg v,exp_pos (-q*x-q*v)]
  rcases le_total (2*v) (-x) with u|u
  · have g:=aux (-x) u
    rw [neg_sq,mul_neg,←neg_mul] at g
    linarith [sq_nonneg v,exp_pos (q*x-q*v)]
  nlinarith [mul_nonneg (show 0≤2*v-x by linarith) (show 0≤2*v+x by linarith),
    exp_pos (-q*x-q*v),exp_pos (q*x-q*v)]

end OrdinaryWildThreeHalves.EvenFit
