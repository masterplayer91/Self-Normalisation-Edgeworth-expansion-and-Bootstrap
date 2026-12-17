import SelfNormalized.Section821OneScale
import SelfNormalized.Section819OneWeights

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
def unmaskFactor (κ U L:ℝ):=1+maskFactor κ U L+skewConst (1/κ) (maskConst κ U) L

theorem unmask_nn (kp:0<κ) (U L:ℝ):0≤unmaskFactor κ U L:=by
  have :=mask_factor_nn kp U L
  unfold unmaskFactor skewConst hermCost maskConst;positivity

theorem signed_size [NeZero n] [NeZero p] (x:Rows n p) (J:Fin k→Fin p)
    (hk:1≤k) (R:Table k) (diag:∀j,R j j=1) (V:Fin k→Vec p)
    (kp:0<κ) (en:∀j,energy (V j)≤1/κ) (tu:|t|≤L*√(logSize n p))
    (E:Set (Vec p)) (hp:0<(fitStd p).real E)
    (he:(1+|t|)^2*(1/κ)/2-(1+|t|)*((1+|t|)*(1+k)*maskConst κ U)≤log ((fitStd p).real E)):
    |∫w in E,fitSigned V (raw J x-R) t J x w ∂fitStd p| ≤
    unmaskFactor κ U L * (exp 7^k * (fitStd p).real E *
      (1+width (1*(1+k)*√(logSize n p)) R J x)):=by
  let m:=(fitStd p).real E
  let q:=1+|t|
  let b:=q*(1+k)*maskConst κ U
  let a:=1+(k:ℝ)
  let r:=√(logSize n p)
  let W:=width (1*a*r) R J x
  let G:=exp 7^k*m*(1+W)
  have wn:0≤W:=width_nn ..
  have mp:0≤m:=hp.le
  have q1:1≤q:=le_add_of_nonneg_right (abs_nonneg _)
  have hn:0≤maskConst κ U:=by unfold maskConst; positivity
  have bn:0≤b:=by unfold b q;positivity
  have dp:=logSize_ge_one n p
  have rp:0≤r:=sqrt_nonneg _
  have row(i:Fin n):=row_bound V kp en (centeredDesign J x i) t q1 (le_add_of_nonneg_left zero_le_one)
    bn E hp he
  have h:=sum_le_sum (s:=univ) fun i _=>row i
  simp only [mul_pow (1+(k:ℝ)),←mul_sum] at h
  have d:=cubic_design J x R diag hk rp
  have hc:0≤hermCost q b (1/κ):=by unfold hermCost q;positivity
  have sk:=herm_scale hn (one_div_nonneg.mpr kp.le) k (one_le_sqrt.mpr dp) tu
  have cost:(∑i,|∫w in E,rowSkew V t (centeredDesign J x i) w ∂fitStd p|)≤
      skewConst (1/κ) (maskConst κ U) L * G:=by
    refine h.trans ?_
    have hc':0≤skewConst (1/κ) (maskConst κ U) L:=by unfold skewConst hermCost;positivity
    apply le_of_mul_le_mul_right _ (show 0<2*a by unfold a; positivity)
    have y:0≤∑i,size (centeredDesign J x i)^3:=
      sum_nonneg fun i _=>pow_nonneg (sqrt_nonneg _) _
    have p:=mul_le_mul_of_nonneg_right sk (mul_nonneg mp y)
    have w:=mul_le_mul_of_nonneg_left d (show 0≤exp 7^k*skewConst (1/κ) (maskConst κ U) L*m by positivity)
    apply le_trans _ (p.trans (le_trans _ (w.trans_eq ?_)))
    · unfold b m a q;exact le_of_eq (by ring)
    · unfold r;exact le_of_eq (by ring)
    · unfold G W a r;ring
  have slope:|orthantSlope V t E (raw J x-R)|≤maskFactor κ U L * G:=by
    have g:=mask_orthant t q1 bn (one_div_nonneg.mpr kp.le) E hp he V en (raw J x-R)
    have f:=mask_scale k dp tu (one_div_nonneg.mpr kp.le) (maskConst κ U)
    have h:=mask_width_sqrt x J R (zero_le_one.trans dp)
    have e:logSize n p*√(total (raw J x-R))≤1+W:=h.trans (by
      change √W≤1+W; nlinarith [sq_sqrt wn,sq_nonneg (1-√W)])
    have nn:=mask_factor_nn kp U L
    refine g.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f
      (sqrt_nonneg _)) hp.le).trans ?_)
    have p:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg 4)
      (exp_le_exp.mpr (by norm_num: (4:ℝ)≤7)) k) (show 0≤maskFactor κ U L*m by positivity)
    apply le_trans _ ((mul_le_mul p e (mul_nonneg (zero_le_one.trans dp)
      (sqrt_nonneg _)) (by positivity)).trans_eq ?_)
    · unfold maskFactor m;exact le_of_eq (by ring)
    · unfold G;ring
  have i(i:Fin n):IntegrableOn (rowSkew V t (centeredDesign J x i)) E (fitStd p):=
    ((row_skew_mem ..).integrable (by norm_num)).integrableOn
  rw [show (fun w=>fitSigned V (raw J x-R) t J x w) =
    (fun w=>EvenFit.fitSigned V (raw J x-R) t w + ∑i,rowSkew V t (centeredDesign J x i) w) by rfl,
    integral_add (((EvenFit.fit_signed_mem ..).integrable (by norm_num)).integrableOn)
      (integrable_finset_sum _ (fun j _=>i j)),integral_finset_sum _ (fun j _=>i j),slope_expansion]
  have g:m≤G:=(le_mul_of_one_le_left mp (one_le_pow₀ (Real.one_le_exp (by norm_num)))).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right wn))
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_of_pos hp).le.trans g) slope)) ((abs_sum_le_sum_abs ..).trans cost)).trans_eq ?_)
  change _ = unmaskFactor κ U L * G;unfold unmaskFactor;ring

end OrdinaryWildThreeHalves.EvenFit.One
