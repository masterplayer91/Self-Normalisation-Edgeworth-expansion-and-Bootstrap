import SelfNormalized.Section840Identify
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open EvenFit.Signed
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} {Y:Vec p→ℝ} {g:ℝ} {I:Fin k→Fin p}
set_option maxHeartbeats 6000000

open EvenFit.One.Trilinear (monomial)
open Response (score_cross)
theorem prediction_formula (law:dataClass P M κ K) (hy:HasScore (P:Measure (Vec p)) Y L)
    (n:ℕ) (V:Fin k→Vec p) (I:Fin k→Fin p) (s g:ℝ) (E:Set (Vec p)):
    (∫w in E,predictionDensity n P V I s g Y w ∂fitStd p)=
    (fitStd p).real E+
      ((∑i,∑j,∑l,tensor V s E i j l*Response.mom3 P (I i) (I j) (I l))+
       leg V E (fun i=>g*Response.crossScore P Y (I i)))/√n:=by
  have r:=row_joint law hy V I s g
  have i: IntegrableOn (fun w=>(∫v,rowDensity V I s g Y v w ∂(P:Measure (Vec p)))/√n)
      E (fitStd p):=(r.real E).integral_prod_right.div_const _
  have t(a j l):Integrable (fun v:Vec p=>tensor V s E a j l*(v (I a)*v (I j)*v (I l))) (P:Measure (Vec p)):=
    (cubic_integrable law (monomial _ _ _)).const_mul _
  have hi:Integrable (fun v:Vec p=>g*leg V E (fun i=>v (I i))*Y v) (P:Measure (Vec p)):=by
    simp only [leg,mul_sum,sum_mul]
    apply integrable_finset_sum;intro a _
    apply integrable_finset_sum;intro b _
    let u:=∫w in E,fitQuadratic (V a) (V b) w ∂fitStd p
    convert ((score_cross law hy (I a)).1.const_mul (g*u)) using 1
    funext v
    unfold u
    ring
  unfold predictionDensity
  rw [integral_add (integrable_const _) i,setIntegral_const,smul_eq_mul,mul_one,
    integral_div,r.rectangle E]
  simp_rw [row_integral]
  rw [integral_add (integrable_finset_sum _ (fun a _=>integrable_finset_sum _
    (fun j _=>integrable_finset_sum _ (fun l _=>t a j l)))) hi,avg3 law,avgLeg law hy]

def polynomialPrice (κ q M H L:ℝ):=
  1+(Response.price κ q 3+Response.price κ q 2)*(1+2*M+H*(1+L))

theorem poly_one (kp:0<κ) (qo:1≤q) (mn:0≤M) (hn:0≤H) (ln:0≤L):
    1≤polynomialPrice κ q M H L:=by
  have qp:=zero_lt_one.trans_le qo
  unfold polynomialPrice Response.price
  exact le_add_of_nonneg_right (by positivity)

theorem weight_one:1≤Response.weight:=by
  unfold Response.weight
  exact Real.one_le_exp (by norm_num)

theorem window_eval [NeZero n] [NeZero p] (law:dataClass P M κ K) (kp:0<κ)
    (mn:0≤M) (hy:HasScore (P:Measure (Vec p)) Y L) (ln:0≤L)
    (en:∀j,OrdinaryWildThreeHalves.energy (V j)≤1/κ)
    (qo:1≤q) (hi:|s|≤q*√(logSize n p)) (hn:0≤H) (gb:|g|≤H*√(logSize n p))
    (sm:rate n p≤1) (mp:(1/(p:ℝ))^k/(n:ℝ)≤μ) (hm:(fitStd p).real E≤μ) (I:Fin k→Fin p):
    |∫w in E,predictionDensity n P V I s g Y w ∂fitStd p|≤
      polynomialPrice κ q M H L * Response.weight^k * μ:=by
  let D:=logSize n p
  have dd:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dd
  have w:=short_window kp en dd rfl qo hi mp hm
  let C:=1+2*M+H*(1+L)
  have cp:0<C:=by unfold C;positivity
  let r:=C*(D*√D)
  have rp:0<r:=by unfold r;positivity
  let u:=fun i j l=>Response.mom3 P (I i) (I j) (I l)
  let v:=fun i=>g*Response.crossScore P Y (I i)
  have h₁(i j l):(√D)^3*|u i j l|≤r:=by
    rw [pow_succ,sq_sqrt dp.le,mul_comm]
    exact mul_le_mul_of_nonneg_right ((Response.mom3_le law _ _ _).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  have h₂(i):D*|v i|≤r:=by
    unfold v
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul gb (score_cross law hy _).2
      (abs_nonneg _) (by positivity)) dp.le).trans ?_
    rw [show D*(H*√D*(1+L))=H*(1+L)*(D*√D) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  obtain ⟨a,b,_⟩:=scaled_D dd w rp u v 0 h₁ h₂ (fun i j=>by simpa using rp.le)
  have np:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  have qp:=zero_lt_one.trans_le qo
  have rr:r/√n≤C:=by
    rw [rate_sqrt_form] at sm
    unfold r
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right cp.le sm
  have mp':=w.hp
  have xy:0≤(Response.price κ q 3+Response.price κ q 2)*(Response.weight^k*μ):=by
    unfold Response.price Response.weight;positivity
  have smp:=mul_le_mul_of_nonneg_right rr xy
  have ht:=div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add a b)) (sqrt_nonneg (n:ℝ))
  have base:=hm.trans (le_mul_of_one_le_left mp'.le (one_le_pow₀ (n:=k) weight_one))
  rw [prediction_formula law hy]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg measureReal_nonneg,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  refine (add_le_add base ht).trans ?_
  refine le_trans ?_ (le_trans (add_le_add (le_refl (Response.weight^k*μ)) smp) (le_of_eq ?_))
  · exact (add_le_add le_rfl (le_of_eq (by ring)))
  · unfold polynomialPrice C
    ring
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
