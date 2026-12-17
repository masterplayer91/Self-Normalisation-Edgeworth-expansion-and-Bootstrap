import SelfNormalized.Section821LipCharge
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

variable {h l:ℕ} {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}

/-- Freezing the deterministic coefficient matrix costs a quadratic radius
term and two nonnegative charges on independent row groups. -/
theorem freeze_move [NeZero h] [NeZero l] [NeZero p]
    (H:Table p) (x:Rows (h+l) p)
    (control:∀i j, |priceTable (h+l) P A univ t i j-priceTable (h+l) P A univ s i j|≤
      H i j * |t-s|):
    |(fixedRank P A x t-curve A t)-(fixedRank P A x s-curve A s)| ≤
       (√(logSize 1 p)*|t-s|)^2 + freezeBill P H (halves h l x).1 +
         freezeBill P H (halves h l x).2:=by
  have c:|(fixedRank P A x t-curve A t)-(fixedRank P A x s-curve A s)| ≤
      |t-s| *gramAbs P H x:=by
    simp only [fixedRank,add_sub_cancel_left,contraction,←sum_sub_distrib,gramAbs,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _=>?_ )
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _=>?_ )
    rw [←sub_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right
      ((control i j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))
      (abs_nonneg _)).trans_eq (by ring)
  refine (c.trans (mul_le_mul_of_nonneg_left (split_gram_abs P H x) (abs_nonneg _))).trans ?_
  have lp:0<logSize 1 p:=zero_lt_one.trans_le (logSize_ge_one _ _)
  have q(a:ℝ):|t-s| *a≤(√(logSize 1 p)*|t-s|)^2/2+1/logSize 1 p*a^2:=by
    rw [mul_pow,sq_sqrt lp.le]
    apply le_of_mul_le_mul_left _ lp
    rw [mul_add,←mul_assoc _ (1/logSize 1 p),mul_one_div_cancel lp.ne',one_mul]
    nlinarith only [sq_nonneg (logSize 1 p*|t-s|-a),sq_nonneg a]
  unfold freezeBill
  rw [mul_add]
  linarith only [q (gramAbs P H (halves h l x).1),q (gramAbs P H (halves h l x).2)]

/-- A single table H works for all sample sizes, balanced splits and
central radius pairs. Only the tilted expectation requires the third
power of the logarithm. -/
theorem freeze_price (kp:0<κ) (up:0<U) (ep:0<η) (eu:η<1/2) (mn:0≤M):
    ∃K:ℝ,0<K ∧ ∀(p:ℕ)[NeZero p]
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∃H:Table p, ∀s:ℝ,curve A s∈Icc η (1-η) →
      (∀(h l:ℕ)[NeZero h][NeZero l] (x:Rows (h+l) p) (t:ℝ),curve A t∈Icc η (1-η) →
        |(fixedRank P A x t-curve A t)-(fixedRank P A x s-curve A s)| ≤
          (√(logSize 1 p)*|t-s|)^2 + freezeBill P H (halves h l x).1 +
          freezeBill P H (halves h l x).2) ∧
      (∀(h n:ℕ)[NeZero h][NeZero n], n≤3*h →
        Charge (sample P h) (freezeBill P H) (K*((logSize 1 p)^2/n)) ∧
        ∀j:Fin p,Charge (tiltedRows P h (s/√n) (1*√n/√(logSize n p)) j)
          (freezeBill P H) (K*rate n p^2)):=by
  obtain ⟨C,cp,c⟩:=common_price_lipschitz (M:=M) kp up ep eu
  let S:=gaussianSaddleCap (η/2)
  let F:=varC M S S*C^2
  have fn:0≤F:=by unfold F varC;positivity
  refine ⟨F+1,by positivity,?_⟩
  intro p _ P A data fac
  obtain ⟨H,mass,ctrl⟩:=c p P A data fac
  refine ⟨H,?_⟩
  intro s sc
  refine ⟨fun h l _ _ x t tc=>freeze_move H x (ctrl _ s t sc tc),?_⟩
  intro h n _ _ bal
  obtain ⟨a,b⟩:=freeze_half bal data fac ep eu sc mn mass
  have e:F≤F+1:=le_add_of_nonneg_right zero_le_one
  refine ⟨⟨a.meas,a.nn,a.int,a.est.trans (mul_le_mul_of_nonneg_right e (by positivity))⟩,?_⟩
  intro j
  exact ⟨(b j).meas,(b j).nn,(b j).int,
    (b j).est.trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))⟩

end OrdinaryWildThreeHalves.EvenFit
