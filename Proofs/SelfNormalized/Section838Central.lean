import SelfNormalized.Section838Sum
import SelfNormalized.Section838Norm
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)
theorem left_tail [NeZero p] (law:dataClass P M κ U)
    (fac:∀i j,(∑a,F i a*F j a)=correl P i j) (sn:s≤0) :
    gaussianMaxCDF F s ≤ exp (-s^2/2):=by
  let G : Matrix (Fin p) (Fin p) ℝ := -F
  let μ:=standardArray p
  letI : IsProbabilityMeasure μ:=by dsimp only [μ,standardArray];infer_instance
  let X:=correlatedObservation G
  let j:Fin p:=⟨0,NeZero.pos p⟩
  have xm:Measurable (fun z=>X z j):=by dsimp only [X,correlatedObservation];fun_prop
  have m:μ.map (fun z=>X z j)=gaussianReal 0 1:=by
    have d(i:Fin p):(G*G.transpose) i i=1:=by
      simp only [G,Matrix.mul_apply,Matrix.transpose_apply,Matrix.neg_apply,neg_mul_neg,fac]
      exact ((gaussian_class_from_data P law).1 i).2
    have e:=WildCountSupport.ProjectedSandwich.factorLaw_marginal G d j
    have me:Measurable G.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply _) me] at e
    exact e
  have sub : {g | ∀ i,correlatedObservation F g i≤s} ⊆ (fun z=>X z j) ⁻¹' Set.Ici (-s) := by
    intro g hg
    change -s≤X g j
    simpa only [X,G,correlatedObservation,Matrix.neg_apply,neg_mul,sum_neg_distrib,neg_le_neg_iff] using hg j
  refine (measureReal_mono (μ:=μ) sub).trans ?_
  rw [←map_measureReal_apply xm measurableSet_Ici,m]
  simpa only [neg_sq] using std_gaussian_one_sided_tail (neg_nonneg.mpr sn)

def factor (η:ℝ):=1+gaussianSaddleCap η
def height (η:ℝ) (p:ℕ):=factor η*√(logSize 1 p)
theorem fac_one (η:ℝ) : 1 ≤ factor η := le_add_of_nonneg_right (sqrt_nonneg _)
theorem central [NeZero p] (law:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (fac:∀i j,(∑a,F i a*F j a)=correl P i j) (ep:0<η) (eu:η<1)
    (lower:η ≤ gaussianMaxCDF F s) (upper:gaussianMaxCDF F s≤1-η) :
    Central P F M κ U η (height η p) s := by
  have d1:=logSize_ge_one 1 p
  have l1:1≤√(logSize 1 p):=by simpa using sqrt_le_sqrt d1
  have hn:√(logSize 1 p)≤height η p:=le_mul_of_one_le_left (sqrt_nonneg _) (fac_one η)
  refine ⟨law,kp,up,fac,ep,eu,lower,upper,l1.trans hn,?_,?_⟩
  · rw [abs_le]
    have cap : 0≤gaussianSaddleCap η:=sqrt_nonneg _
    have e:gaussianSaddleCap η*√(logSize 1 p)≤height η p:=
      mul_le_mul_of_nonneg_right (by unfold factor;linarith) (sqrt_nonneg _)
    refine ⟨?_,(le_max_left _ _).trans ((gaussian_moving_saddle_cap P F law fac ep eu upper).trans e)⟩
    rcases le_total s 0 with sn|sp
    · have lg:=Real.log_le_log ep (lower.trans (left_tail law fac sn))
      rw [log_exp] at lg
      have h : -s ≤ gaussianSaddleCap η := by
        apply le_sqrt_of_sq_le
        linarith only [lg]
      linarith only [h,(le_mul_of_one_le_right cap l1).trans e]
    · linarith only [l1,hn,sp]
  · have a:=pow_le_pow_left₀ (sqrt_nonneg _) hn 2
    rw [sq_sqrt (zero_le_one.trans d1)] at a
    exact le_trans (by unfold logSize;rw [Nat.cast_one,log_one];linarith) a
def coeffCost (κ U η:ℝ) (d:ℕ) := price κ (factor η) d * amount U η
def normCost (κ U η:ℝ) := 1+coeffCost κ U η 2+coeffCost κ U η 3
theorem cost_nonneg (kp:0<κ) (U η:ℝ) (d:ℕ) : 0 ≤ coeffCost κ U η d :=
  mul_nonneg (price_nn kp (fac_one η) d) (add_nonneg (exp_pos _).le (exp_pos _).le)
theorem cost_id (κ U η:ℝ) (d p:ℕ):
    price κ (height η p) d * amount U η =
    coeffCost κ U η d * (√(logSize 1 p))^d:=by
  unfold coeffCost height price
  rw [show factor η*√(logSize 1 p)*(1+1/κ)=factor η*(1+1/κ)*√(logSize 1 p) by ring, mul_pow]
  ring

variable [NeZero p] (h:Central P F M κ U η (height η p) s) {l β:ℝ}
include h
theorem Central.scale (n:ℕ) (hl:logSize 1 p ≤ l):
    responseScale n P F s l ≤ normCost κ U η :=by
  have d1:=logSize_ge_one 1 p
  have dn:0≤logSize 1 p:=zero_le_one.trans d1
  have lp:0<l:=zero_lt_one.trans_le (d1.trans hl)
  obtain ⟨v,hv,qv⟩:=quad_norm lp n P F s
  obtain ⟨σ,hσ,cv⟩:=cube_norm lp n P F s
  have q:=(le_abs_self _).trans (h.gram n v hv)
  have c:=(le_abs_self _).trans (h.cube n σ hσ)
  rw [cost_id,sq_sqrt dn] at q
  rw [cost_id,pow_succ, sq_sqrt dn] at c
  unfold responseScale normCost
  rw [qv,cv]
  refine add_le_add (add_le_add le_rfl ((div_le_iff₀ lp).mpr
    (q.trans (mul_le_mul_of_nonneg_left hl (cost_nonneg h.kp _ _ _))))) ?_
  exact (div_le_iff₀ (by positivity : 0<l*√l)).mpr
    (c.trans (mul_le_mul_of_nonneg_left (mul_le_mul hl (sqrt_le_sqrt hl) (sqrt_nonneg _) lp.le)
      (cost_nonneg h.kp _ _ _)))

theorem Central.linear (n:ℕ) (β:ℝ):
    mass (linearArray n P F s β) ≤ |β| * (coeffCost κ U η 2*logSize 1 p):=by
  obtain ⟨v,hv,eq⟩:=lin_norm β n P F s
  have a:=h.lin n v hv
  rw [cost_id,sq_sqrt (zero_le_one.trans (logSize_ge_one _ _))] at a
  rw [eq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
