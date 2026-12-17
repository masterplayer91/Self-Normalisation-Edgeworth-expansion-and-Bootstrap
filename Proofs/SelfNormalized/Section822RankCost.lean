import SelfNormalized.Section822RankMod

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}


theorem mod_charge [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω)
    {D:Ω→Table p} {R:ℝ} (rn:0≤R)
    (g:∀i j,Charge μ (fun u=>D u i j^2) R):
    Charge μ (fun u=>gramMod A s κ U (D u)) (modConst κ U η*R):=by
  let W:=motionWeight A s κ U
  let F:=fun (J:Finset (Fin p)) (u:Ω)=>W J*total (extract (coreIndex J) (D u))
  have w(J):0≤W J:=motion_weight_nn ..
  have z(J:Finset (Fin p)):Charge μ (F J) (W J*(J.card*(J.card*R))):=by
    let h:=coreIndex J
    let e:=fun i j u=>D u (h i) (h j)^2
    have a(i):Charge μ (fun u=>∑j,e i j u) (J.card*R):=
      sum_charge (f:=fun j=>e i j) (fun j=>g (h i) (h j))
    exact (sum_charge (f:=fun i u=>∑j,e i j u) a).mul (w J)
  change Charge μ (fun u=>∑J,F J u) _
  refine ⟨Finset.measurable_sum _ (fun J _=>(z J).meas),fun u=>sum_nonneg
    (fun J _=>(z J).nn _),integrable_finset_sum _ (fun J _=>(z J).int),?_⟩
  rw [integral_finset_sum _ (fun J _=>(z J).int)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_bound data fac up ep
    (exp_nonneg (fitShift κ U)) cent) rn)
  rw [sum_mul]
  apply sum_le_sum;intro J _
  have l:(1+J.card:ℝ)^2*(J.card:ℝ)^3≤(1+(J.card:ℝ))^9:=by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) 3)
      (sq_nonneg _)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ (by simp) (by decide)
  apply (z J).est.trans
  have f:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (weight_nn (exp_nonneg (fitShift κ U)) A s J)) rn
  unfold W motionWeight
  exact le_trans (le_of_eq (by ring)) f

/-- The same random quantity controls every pair of radii, even if
chosen after observing the first resample. -/
def modulus (n:ℕ) (A:Matrix (Fin p) (Fin p) ℝ) (r κ U L:ℝ) (X:Table p):=
  lipFactor κ U * (|L|+2)^3 * logSize n p * gramModRoot A r κ U X

def modPrice (κ U L η:ℝ):=
  (lipFactor κ U*(|L|+2)^3)^2 * (modConst κ U η)^2

theorem modulus_nn [NeZero n] [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ)
    (r:ℝ) (kp:0<κ) (U L:ℝ) (X:Table p):0≤modulus n A r κ U L X:=by
  have :=lip_factor_pos kp U
  have :=zero_lt_one.trans_le (logSize_ge_one n p)
  exact mul_nonneg (by positivity) (mod_root_nn ..)

theorem modulus_sq_charge [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (L:ℝ) {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:Ω→Table p) {T:ℝ} (tn:0≤T) (meas:∀i j,Measurable fun u=>X u i j)
    (g:∀i j,Charge μ (fun u=>X u i j^2) (T/n)):
    Charge μ (fun u=>(modulus n A r κ U L (X u))^2)
      (modPrice κ U L η*T*(logSize n p^2/n)):=by
  let f:=lipFactor κ U*(|L|+2)^3*logSize n p
  have c0:0≤modConst κ U η:=(exp_pos _).le
  have h:=(mod_charge data up ep A fac cent μ (D:=X) (show 0≤T/n by positivity) g).mul
    (mul_nonneg (sq_nonneg f) c0)
  rw [show modPrice κ U L η*T*(logSize n p^2/n)=
    f^2*modConst κ U η*(modConst κ U η*(T/n)) by unfold modPrice f;ring]
  refine RefitGram.charge_mono h ?_ (fun _=>sq_nonneg _) ?_
  · change Measurable (fun u=>(f*∑J:Finset (Fin p),motionWeight A r κ U J *
      √(∑i:Fin J.card,∑j:Fin J.card, X u (coreIndex J i) (coreIndex J j)^2))^2)
    fun_prop
  · intro x
    change (f*gramModRoot A r κ U (X x))^2≤(f^2*modConst κ U η)*gramMod A r κ U (X x)
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mod_square data up ep A fac cent _) (sq_nonneg _)

end OrdinaryWildThreeHalves.EvenFit.One
