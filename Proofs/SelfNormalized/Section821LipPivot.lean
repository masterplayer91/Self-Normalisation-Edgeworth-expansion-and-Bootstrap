import SelfNormalized.Section821LipNear
import SelfNormalized.Section821LipBill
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

theorem shift_absorb [NeZero n] [NeZero p] (x:Rows n p)
    (ac:(ν:Measure ℝ)≪volume) (ap:0<a) (au:a<1) (hit:curve A s=a)
    (cp:0<c) (kp:0<K) (nn:4≤c*N) (ql:c*√(logSize 1 p)≤Q)
    (eq:H=priceTable n P A univ s)
    (bad:x∈shiftsDecision ν P H (1/Q) a s) :
    let m:=maximum .absolute x
    0<m →
    N * |wildCDF ν m x-fixedRank P A x m|<edge P H (1/Q) s x →
    8*(K+1)*(rootDim p*|m-s|)≤c →
    |curve A m-curve A s-Q*(m-s)| ≤ K*(√(logSize 1 p)*|m-s|)^2 →
    (∀i j,|priceTable n P A univ m i j-priceTable n P A univ s i j|≤T i j * |m-s|) →
    edge P H (1/Q) s x≤shrinkCost K c*freezeBill P (merged T H) x:=by
  intro m mp err near tay control
  rw [←dim_eq] at ql tay
  have rp:=root_pos p
  have qp:0<Q:=(mul_pos cp rp).trans_le ql
  let z:=contraction H (gramDiff P x)
  let y:=rootDim p*|m-s|
  let b:=rootDim p*|1/Q*z|
  let E:=edge P H (1/Q) s x
  have en:0≤E:=mul_nonneg rp.le (abs_nonneg _)
  have yn:0≤y:=mul_nonneg rp.le (abs_nonneg _)
  have tri:y≤E+b:=by
    unfold y E b edge
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ rp.le
    change |m-s|≤|m+1/Q*z-s|+|1/Q*z|
    exact (show |m-s|=|(m+1/Q*z-s)-1/Q*z| by congr 1;ring).le.trans (abs_sub ..)
  have sq:b^2≤z^2/c^2:=by
    have ub:b≤|z|/c:=by
      unfold b
      rw [abs_mul,abs_of_pos (by positivity:0<1/Q),one_div,inv_mul_eq_div,
        ←mul_div_assoc,div_le_div_iff₀ qp cp]
      linarith only [mul_le_mul_of_nonneg_right ql (abs_nonneg z)]
    refine (pow_le_pow_left₀ (show 0≤b from mul_nonneg rp.le (abs_nonneg _)) ub 2).trans_eq ?_
    rw [div_pow,sq_abs]
  refine absorb_shift cp kp nn en yn (abs_nonneg _) ?_ err near tri sq
    (merged_square (P:=P) T H x)
  have left:c*E ≤ |wildCDF ν m x-(a+Q*(m-s)+z)|:=by
    rw [show c*E=c*rootDim p*|m+1/Q*z-s| by unfold E edge;rw [mul_assoc]]
    exact (mul_le_mul_of_nonneg_right ql (abs_nonneg _)).trans (shift_pivot x ac ap au qp bad mp)
  have mv:=merged_move (H:=H) (P:=P) x control
  rw [←dim_eq,hit] at mv
  rw [hit] at tay
  have e:fixedRank P A x s=a+z:=by rw [fixedRank,hit,←eq]
  rw [e] at mv
  refine left.trans ((abs_sub_le _ (fixedRank P A x m) _).trans ?_)
  have comb:=abs_add_le ((fixedRank P A x m-curve A m)-(a+z-a)) (curve A m-a-Q*(m-s))
  rw [show (fixedRank P A x m-curve A m-(a+z-a))+(curve A m-a-Q*(m-s))=
    fixedRank P A x m-(a+Q*(m-s)+z) by ring] at comb
  unfold y
  linarith only [comb,mv,tay]

def shiftWindow (d₁ d₂ c K I:ℝ):=min (min d₁ d₂)
    (min (1/(2*K*I^2)) (c/(8*(K+1)*I)))

theorem window_props {d₁ d₂ I:ℝ} (p₁:0<d₁) (p₂:0<d₂)
    (cp:0<c) (kp:0<K) (ip:0<I):
    let d:=shiftWindow d₁ d₂ c K I
    0<d ∧ d≤d₁ ∧ d≤d₂ ∧ K*(I*d)^2≤d/2 ∧ 8*(K+1)*(I*d)≤c:=by
  intro d
  have dp:0<d:=by unfold d shiftWindow;positivity
  have e₁:d≤1/(2*K*I^2):=(min_le_right ..).trans (min_le_left ..)
  have e₂:d≤c/(8*(K+1)*I):=(min_le_right ..).trans (min_le_right ..)
  refine ⟨dp,(min_le_left ..).trans (min_le_left ..),(min_le_left ..).trans (min_le_right ..),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp e₁) dp.le]
  · linarith only [(le_div_iff₀ (by positivity)).mp e₂]

end OrdinaryWildThreeHalves.EvenFit
