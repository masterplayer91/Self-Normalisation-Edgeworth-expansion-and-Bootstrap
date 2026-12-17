import SelfNormalized.Section821OneEnvelope
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

theorem scaled_deletion_price4 {D n m c M K : ℝ} (D1 : 1≤D) (np : 0<n)
    (m1 : 1≤m) (cp : 0<c) (Mn : 0≤M) (Kcap : m^8*(D^3/n) ≤ K) :
    n*(M/(c*√n/√D)^4) +
      (n^2/2)*(M/(c*√n/(m*√D))^4)^2 +
      2*(M/(c*√n/(m*D))^2)^2/1^2 ≤
      (M/c^4 + (M^2/(2*c^8) + 2*M^2/c^4)*K)*(D^2/n) := by
  have Dp : 0<D := by linarith
  have mp : 0<m := by linarith
  have qD : (√D)^2=D := sq_sqrt Dp.le
  have qn : (√n)^2=n := sq_sqrt np.le
  have qD4 : (√D)^4=D^2 := by rw [show (4:ℕ)=2*2 by decide, pow_mul,qD]
  have qn4 : (√n)^4=n^2 := by rw [show (4:ℕ)=2*2 by decide, pow_mul,qn]
  have exact_price :
      n*(M/(c*√n/√D)^4) + (n^2/2)*(M/(c*√n/(m*√D))^4)^2
        + 2*(M/(c*√n/(m*D))^2)^2/1^2 =
      (M/c^4)*(D^2/n) + (M^2/(2*c^8))*(m^8*(D^4/n^2)) +
        (2*M^2/c^4)*(m^4*(D^4/n^2)) := by
    simp only [div_pow,mul_pow,qD4,qn4,qD,qn]
    field_simp; ring
  rw [exact_price]

  have dsmall : D^2/n ≤ D^3/n := by
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ D1 (by norm_num)) np.le
  have s : m^8*(D^4/n^2) ≤ K*(D^2/n) := by
    rw [show m^8*(D^4/n^2)=m^8*(D^2/n)*(D^2/n) by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left dsmall (by positivity)).trans Kcap) (by positivity)
  have t : m^4*(D^4/n^2) ≤ K*(D^2/n) := by
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ m1 (by norm_num : 4≤8)) (by positivity)).trans s
  have b := mul_le_mul_of_nonneg_left s (by positivity : 0≤M^2/(2*c^8))
  have d := mul_le_mul_of_nonneg_left t (by positivity : 0≤2*M^2/c^4)
  linarith only [b,d]

def bootstrapNumeral:ℝ:=(40:ℝ)^8*exp 1

theorem log_variance_budget {D n m L:ℝ} (dp:0<D) (np:0<n) (mp:0<m)
    (mn:0≤M) (lp:0≤L) (eq:exp L=n/D^2) (u:m^8*(D^2/n)≤bootstrapNumeral):
    (n:ℝ)*((2*L*m*D)^2*exp (L/2))*(M/n^2)≤256*(bootstrapNumeral+1)*M:=by
  have k:0≤bootstrapNumeral:=by unfold bootstrapNumeral;positivity
  have v:m^8≤bootstrapNumeral*exp L:=by
    rw [eq];field_simp
    field_simp at u
    exact (le_div_iff₀ (by positivity:0<D^2)).mpr ((div_le_iff₀ np).mp u)
  have m2:m^2≤(bootstrapNumeral+1)*exp (L/4):=by
    have zz:0<bootstrapNumeral+1:=by linarith
    apply le_of_pow_le_pow_left₀ (by decide: (4:ℕ)≠0) (by positivity)
    rw [←pow_mul,mul_pow,←exp_nat_mul]
    norm_num
    rw [show 4*(L/4)=L by ring]
    exact v.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith) (by decide))) (exp_nonneg _))
  have l2:L^2≤64*exp (L/4):=by
    have w:=pow_le_pow_left₀ lp (by linarith [add_one_le_exp (L/8)] : L≤8*exp (L/8)) 2
    rw [mul_pow,←exp_nat_mul] at w
    norm_num at w
    rwa [show 2*(L/8)=L/4 by ring] at w
  have z:=mul_le_mul_of_nonneg_right (mul_le_mul m2 l2 (sq_nonneg _) (by positivity)) (exp_nonneg (L/2))
  have y:m^2*L^2*exp (L/2) ≤ (bootstrapNumeral+1)*64*(n/D^2):=by
    refine z.trans_eq ?_
    rw [←eq,show (bootstrapNumeral+1)*exp (L/4)*(64*exp (L/4))*exp (L/2)=
       (bootstrapNumeral+1)*64*(exp (L/4)*exp (L/4)*exp (L/2)) by ring,←exp_add,←exp_add]
    ring_nf
  have a:=mul_le_mul_of_nonneg_right y (show 0≤4*M*D^2/n by positivity)
  convert a using 1 <;> field_simp <;> ring

end OrdinaryWildThreeHalves.EvenFit.One
