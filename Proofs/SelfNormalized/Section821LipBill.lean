import SelfNormalized.Section821LipPair
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

open SelfNormalized.WildCube (Parameters Data fitted wildCDF signedError)
open SelfNormalized.Experiments (maximum uniformError wildSingle)
open SelfNormalized.Specification (projectedGap)
open Moving (edge dim_eq)
variable {ν:ProbabilityMeasure ℝ} {β u γ a c Q G C K W N d:ℝ}
  {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ} {H T:Table p}
set_option maxHeartbeats 4400000

def merged (T H:Table p):Table p:=fun i j=>|T i j|+√(logSize 1 p)*|H i j|

theorem merged_mass [NeZero p] (b:priceMass T≤C*(√(logSize 1 p))^3)
    (u:gramMass H≤W*logSize 1 p):
    priceMass (merged T H)≤(C+W)*(√(logSize 1 p))^3:=by
  have nn(i j):0≤merged T H i j:=by unfold merged;positivity
  have e:priceMass (merged T H)=priceMass T+√(logSize 1 p)*gramMass H:=by
    simp only [priceMass,abs_of_nonneg (nn _ _)]
    simp only [merged,gramMass,sum_add_distrib,mul_sum]
  rw [e]
  refine (add_le_add b (mul_le_mul_of_nonneg_left u (sqrt_nonneg _))).trans_eq ?_
  have q:=sq_sqrt (zero_le_one.trans (logSize_ge_one 1 p))
  rw [show (√(logSize 1 p))^3=√(logSize 1 p)*logSize 1 p by
    rw [pow_succ,q,mul_comm]]
  ring

theorem merged_square [NeZero p] (T H:Table p) (x:Rows n p):
    (contraction H (gramDiff P x))^2≤freezeBill P (merged T H) x:=by
  have hp:=zero_lt_one.trans_le (logSize_ge_one 1 p)
  have b:√(logSize 1 p)*|contraction H (gramDiff P x)|≤gramAbs P (merged T H) x:=by
    unfold contraction gramAbs
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (sqrt_nonneg _)).trans ?_
    rw [mul_sum]
    apply sum_le_sum;intro i _
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (sqrt_nonneg _)).trans ?_
    rw [mul_sum]
    apply sum_le_sum;intro j _
    rw [abs_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)
  have z:=pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow,sq_sqrt hp.le,sq_abs,mul_comm] at z
  rw [freezeBill,one_div,inv_mul_eq_div]
  exact (le_div_iff₀ hp).mpr z

theorem merged_move [NeZero p] (x:Rows n p)
    (control:∀i j,|priceTable n P A univ t i j-priceTable n P A univ s i j|≤T i j * |t-s|):
    |(fixedRank P A x t-curve A t)-(fixedRank P A x s-curve A s)| ≤
       (√(logSize 1 p)*|t-s|)^2 + freezeBill P (merged T H) x:=by
  have b:|(fixedRank P A x t-curve A t)-(fixedRank P A x s-curve A s)| ≤
      |t-s| *gramAbs P (merged T H) x:=by
    simp only [fixedRank,add_sub_cancel_left,contraction,←sum_sub_distrib,gramAbs,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _=>?_ )
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _=>?_ )
    rw [←sub_mul,abs_mul]
    have e:T i j≤|merged T H i j|:= (le_abs_self _).trans
      ((le_add_of_nonneg_right (by positivity:0≤√(logSize 1 p)*|H i j|)).trans (le_abs_self _))
    exact (mul_le_mul_of_nonneg_right
      ((control i j).trans (mul_le_mul_of_nonneg_right e (abs_nonneg _)))
      (abs_nonneg _)).trans_eq (by ring)
  refine b.trans ?_
  have lp:0<logSize 1 p:=zero_lt_one.trans_le (logSize_ge_one _ _)
  unfold freezeBill
  generalize gramAbs P (merged T H) x=y
  rw [mul_pow,sq_sqrt lp.le]
  apply le_of_mul_le_mul_left _ lp
  rw [mul_add,←mul_assoc _ (1/logSize 1 p),mul_one_div_cancel lp.ne',one_mul]
  nlinarith only [sq_nonneg (logSize 1 p*|t-s|-y),sq_nonneg y,sq_nonneg (logSize 1 p*|t-s|)]

theorem shifted_mass [NeZero p] (b:gramMass H≤W*logSize 1 p) (cp:0<c)
    (ql:c*√(logSize 1 p)≤Q):
    (1/Q)^2*gramMass H^2≤(W/c)^2*logSize 1 p:=by
  have lp:=zero_lt_one.trans_le (logSize_ge_one 1 p)
  have qp:0<Q:=lt_of_lt_of_le (by positivity) ql
  have v:=pow_le_pow_left₀ (gram_mass_nn H) b 2
  have d:=pow_le_pow_left₀ (by positivity) ql 2
  rw [mul_pow,sq_sqrt lp.le] at d
  rw [div_pow,div_pow,one_pow,one_div,inv_mul_eq_div,div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right v (sq_nonneg _)).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left d (by positivity))

end OrdinaryWildThreeHalves.EvenFit
