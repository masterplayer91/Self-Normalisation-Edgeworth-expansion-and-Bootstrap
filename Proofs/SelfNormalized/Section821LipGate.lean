import SelfNormalized.Section821LipPivot
import SelfNormalized.Section821Cross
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

theorem fixed_outlier [NeZero p] [NeZero n] (h:Parameters ν B η β M κ U u γ)
    (data:dataClass P M κ U)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (sc:curve A s∈Icc η (1-η)) (dp:0<d):
    (sample P n).real {x|(d/2)^2≤contraction (priceTable n P A univ s) (gramDiff P x)^2} ≤
      (M*priceConst κ U η ^ 2/(d/2)^2)*(logSize n p^3/n):=by
  have ep:=h.eta_pos
  have ct:curve A s∈Icc (η/2) (1-η/2):=⟨by linarith only [ep,sc.1],by linarith only [ep,sc.2]⟩
  have g:=fixed_variance (n:=n) data h.lower (h.lower.trans_le h.ordered) h.moment fac ep h.eta_lt ct
  simp only [fixedRank,add_sub_cancel_left] at g
  refine (g.large (by positivity:0<(d/2)^2)).trans ?_
  have z: (logSize 1 p)^2 ≤ logSize n p^3:=
    (pow_le_pow_left₀ (zero_le_one.trans (logSize_ge_one ..)) (log_restrict p) 2).trans
      (pow_le_pow_right₀ (logSize_ge_one n p) (by decide))
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left z (mul_nonneg h.moment (sq_nonneg _))) (Nat.cast_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  ring

theorem shift_gate [NeZero n] [NeZero p] (h:Parameters ν B η β M κ U u γ)
    (data:Data 1 M κ U u γ n P)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (sc:curve A s∈Icc η (1-η))
    {I:ℝ} (ip:0<I) (kp:0<K) (cp:0<c) (dp:0<d) (du:d≤η/2)
    (dk:K*(I*d)^2≤d/2) (di:8*(K+1)*(I*d)≤c) (nn:4≤c*N)
    (inv:∀t:ℝ, |curve A t-curve A s|≤η/2 →
      rootDim p * |t-s|≤I * |curve A t-curve A s|)
    (eq:H=priceTable n P A univ s)
    (ql:c*√(logSize 1 p)≤Q)
    (tay:∀t:ℝ,curve A t∈Icc (η/2) (1-η/2) →
      |curve A t-curve A s-Q*(t-s)|≤K*(√(logSize 1 p)*|t-s|)^2)
    (ctl:∀t:ℝ,curve A t∈Icc (η/2) (1-η/2) →
      ∀i j,|priceTable n P A univ t i j-priceTable n P A univ s i j|≤T i j * |t-s|)
    (x:Rows n p) (bad:x∈shiftsDecision ν P H (1/Q) (curve A s) s)
    (out:∀t:ℝ, |curve A t-curve A s|≤d →
      0<t ∧ N * |wildCDF ν t x-fixedRank P A x t|<edge P H (1/Q) s x)
    (close:∀t:ℝ, |curve A t-curve A s|≤d → (wildCDF ν t x-curve A t)^2<d^2)
    (small:contraction H (gramDiff P x)^2<(d/2)^2):
    edge P H (1/Q) s x≤shrinkCost K c*freezeBill P (merged T H) x:=by
  have ep:=h.eta_pos
  have qp:0<Q:=(mul_pos cp (sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one ..)))).trans_le ql
  have near(t:ℝ)(ht:|curve A t-curve A s|≤d):curve A t∈Icc (η/2) (1-η/2):=by
    exact ⟨by linarith only [sc.1,du,(abs_le.mp ht).1],by linarith only [sc.2,du,(abs_le.mp ht).2]⟩
  have rs(t:ℝ)(ht:|curve A t-curve A s|≤d):rootDim p * |t-s|≤I*d:=
    (inv t (ht.trans du)).trans (mul_le_mul_of_nonneg_left ht ip.le)
  have wild(t:ℝ)(ht:|curve A t-curve A s|≤d):|wildCDF ν t x-curve A t|<d:=by
    nlinarith only [sq_abs (wildCDF ν t x-curve A t),dp,close t ht]
  have err(t:ℝ)(ht:|curve A t-curve A s|≤d):|curve A t-curve A s-Q*(t-s)|≤d/2:=by
    refine (tay t (near t ht)).trans ?_
    rw [←dim_eq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (root_pos p).le (abs_nonneg _)) (rs t ht) 2) kp.le).trans dk
  have z:|contraction H (gramDiff P x)|<d/2:=by
    nlinarith only [sq_abs (contraction H (gramDiff P x)),small,dp]
  have m:=shift_local x data.std fac ep sc qp dp du bad wild err z
  obtain ⟨mp,v⟩:=out _ m
  have md:=(mul_le_mul_of_nonneg_left (rs _ m) (by positivity:0≤8*(K+1))).trans di
  exact shift_absorb x h.weights.1 (ep.trans_le sc.1) (by linarith only [sc.2,ep]) rfl
    cp kp nn ql eq bad mp v md (tay _ (near _ m)) (ctl _ (near _ m))

end OrdinaryWildThreeHalves.EvenFit
