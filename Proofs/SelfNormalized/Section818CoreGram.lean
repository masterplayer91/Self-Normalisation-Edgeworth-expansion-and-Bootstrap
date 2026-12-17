import SelfNormalized.Section818CoreScale
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n p:ℕ} {M κ K c:ℝ} {P:ProbabilityMeasure (Vec p)}

def midPairVar (P:ProbabilityMeasure (Vec p)) (lo:ℝ) (j l:Fin p) :=
  ∫y,cut lo (y j)*cut lo (y l) ∂(P:Measure (Vec p))

def midPair (P:ProbabilityMeasure (Vec p)) (a lo:ℝ) (j l:Fin p) (y:Vec p) :=
  a*(cut lo (y j)*cut lo (y l) - midPairVar P lo j l)

theorem midGram [NeZero n] (P:ProbabilityMeasure (Vec p)) (data:dataClass P M κ K)
    (mn:0≤M) {D a lo:ℝ} (dp:0<D) (ap:0<a) (lp:0<lo) (j l:Fin p)
    (aq:a^2≤n/D*uniformOrderConstant) (cap:a*lo^2≤n/D) :
    (sample P n).real {x|midBar M≤|blockAverage univ (midPair P a lo j l) x|}≤2*exp (-3*D):=by
  let μ:Measure (Vec p):=P
  let f:=fun y:Vec p=>cut lo (y j)*cut lo (y l)
  let V:=∫y,f y ∂μ
  have cm(i:Fin p) : Measurable (fun y:Vec p=>cut lo (y i)):=
    (cut_measurable _).comp (measurable_pi_apply _)
  have fm:Measurable f:=(cm j).mul (cm l)
  have fc(y):|f y|≤lo^2:=by
    unfold f;rw [abs_mul,sq]
    exact mul_le_mul (abs_cut_cap lp.le _) (abs_cut_cap lp.le _) (abs_nonneg _) lp.le
  have fi:Integrable f μ:=int_bdd μ fm fc
  have vi:Integrable (fun y=>f y^2) μ:=int_bdd μ (fm.pow_const _)
    (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (fc y) 2)
  have vc:|V|≤lo^2:=by
    unfold V;rw [←Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C:=lo^2) (ae_of_all _ fc)).trans
    simp [μ]
  have q(y):f y^2≤(y j)^4+(y l)^4:=by
    unfold f cut
    split_ifs <;> nlinarith only [sq_nonneg ((y j)^2-(y l)^2),
      sq_nonneg ((y j)^2),sq_nonneg ((y l)^2)]
  have var:(∫y,f y^2 ∂μ)≤2*M:=by
    have ia:=(data.1 j).2.2.1
    have ib:=(data.1 l).2.2.1
    refine (integral_mono vi (ia.add ib) q).trans ?_
    change ∫y,y j^4+y l^4 ∂(P:Measure (Vec p))≤_
    rw [integral_add ia ib];linarith only [(data.1 j).2.2.2,(data.1 l).2.2.2]
  have cent:(∫y,(f y-V)^2 ∂μ)≤2*M:=by
    simp_rw [show ∀x:ℝ,(x-V)^2=x^2-2*V*x+V^2 by intro;ring]
    rw [integral_add (show Integrable (fun y=>f y^2-2*V*f y) μ from vi.sub (fi.const_mul (2*V))) (integrable_const _),
      integral_sub vi (fi.const_mul (2*V)),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    change (∫y,f y^2 ∂μ) - 2*V*V+V^2≤2*M
    linarith only [var,sq_nonneg V]
  change (sample P n).real {x|6+2*midPrice M≤|blockAverage univ (fun y=>a*(f y-V)) x|}≤_
  apply midDeviation dp P _ (measurable_const.mul (fm.sub_const V))
  · intro y
    rw [abs_mul,abs_of_pos ap]
    apply (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (fc y) vc)) ap.le).trans
    rw [mul_div_assoc 2]
    linarith only [cap]
  · change |∫y,a*(f y-V) ∂μ|≤_
    rw [integral_const_mul,integral_sub fi (integrable_const _),integral_const,
      measureReal_univ_eq_one,one_smul]
    change |a*(V-V)| ≤ _
    rw [sub_self,mul_zero,abs_zero]
    unfold midPrice uniformOrderConstant;positivity
  · simp_rw [mul_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left cent (sq_nonneg a)).trans ?_
    apply (mul_le_mul_of_nonneg_right aq (show 0≤2*M by positivity)).trans
    unfold midPrice
    have z:0≤(n:ℝ)/D*uniformOrderConstant:=by unfold uniformOrderConstant;positivity
    rw [mul_div_assoc 2]
    linarith only [z]

end OrdinaryWildThreeHalves.EvenFit
