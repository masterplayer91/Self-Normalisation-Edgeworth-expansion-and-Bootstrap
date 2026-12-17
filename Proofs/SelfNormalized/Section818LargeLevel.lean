import SelfNormalized.Section818LargeRaw
import SelfNormalized.Section818LargeAggregate
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.WildCube (Parameters Data curve)

theorem order_drop {r:ℝ} (rp:0<r) (ru:r≤1):
    1≤truncOrder r ∧ exp (-(truncOrder r:ℝ))≤r^2:=by
  have e:4*log (exp 1/r) ≤ (truncOrder r:ℝ):=Nat.le_ceil _
  rw [log_div (exp_pos _).ne' rp.ne',log_exp] at e
  have l:=log_nonpos rp.le ru
  constructor
  · exact_mod_cast (show (1:ℝ)≤truncOrder r by linarith)
  · refine (exp_le_exp.mpr (show -(truncOrder r:ℝ)≤2*log r by linarith)).trans_eq ?_
    rw [two_mul,exp_add,exp_log rp,sq]

theorem end_level [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} (ap : 0 < C) (m1 : 20 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (st: |min s t-s| *(1+|s|)≤1) (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2)

    {α η :ℝ} (a1:1≤α) (rc:AllCaps ν P b t L α x)
    (ep:0<η) (central:curve A s∈Icc η (1-η)) (tp:0<t):
    level (tangentWeights ν b x t) (truncOrder (rate n p)) ≤
      (sumBudget U η (boundZ L (fitDecay c κ) κ U α * exp (fitShift κ U) * exp 1) +
      fitNoiseConst (fitDecay c κ) κ * exp 1) * rate n p ^ 2 := by
  classical
  let a:=fitDecay c κ
  let z:=boundZ L a κ U α
  let F:=exp (fitShift κ U)
  let Z:=z*F*exp 1
  let D:=logSize n p
  let r:=rate n p
  let K:=fitNoiseConst a κ*r^2
  let price (J:Finset (Fin p)):=K*((2:ℝ)^J.card*(exp D^J.card)⁻¹)
  have rp:0<r:=by
    have en:=zero_lt_one.trans_le (logSize_ge_one n p)
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    unfold r;rw [rate_sqrt_form];positivity
  have mp:1≤truncOrder r:=(order_drop rp ru).1
  have dexp:= (order_drop rp ru).2
  have zn:0≤z:=zero_le_one.trans (boundZ_pos a1)
  have Zn:0≤Z:=by unfold Z F;positivity
  have kn:0≤K:=by have :=fit_noise_const_nn a κ;unfold K;positivity
  have sumP:(∑ J,price J) ≤ fitNoiseConst a κ*exp 1*r^2:=by
    unfold price;rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left fit_subset_sum kn).trans_eq (by unfold K;ring)
  have sumW:(∑J:Finset (Fin p),r^2*weight A s Z J) ≤ sumBudget U η Z*r^2:=by
    rw [←mul_sum,mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans (sum_le_sum ?_)
      (weight_bound data fac up ep Zn central)) (sq_nonneg _)
    intro J _
    exact le_mul_of_one_le_right (weight_nn Zn A s J)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [add_mul]
  refine le_trans ?_ (add_le_add sumW sumP)
  rw [←sum_add_distrib]
  let g:=fun J:Finset (Fin p)=>r^2*weight A s Z J+price J
  have gn(J):0≤g J:=add_nonneg (mul_nonneg (sq_nonneg _) (weight_nn Zn A s J)) (by unfold price;positivity)
  let S:=(univ:Finset (Fin p)).powersetCard (truncOrder r)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun J _ _=>gn J))
  apply sum_le_sum
  intro J jS
  have eq:= (mem_powersetCard.mp jS).2
  have k1:1≤J.card:=mp.trans eq.ge
  have hk:J.card∈Finset.Icc 1 (truncOrder (rate n p)):=Finset.mem_Icc.mpr ⟨k1,eq.le⟩
  rw [tangent_atoms _ _ _ tp]
  split_ifs with keep'
  case neg => exact gn J
  have keep:=(kept_iff J x b).mpr keep'
  unfold rawLevel weight
  rw [←avg_mul]
  apply le_trans _ (le_of_eq (congrArg (fun u => _ + u) (avg_const p (price J))))
  dsimp only
  rw [←avg_add]
  apply avg_le;intro o
  let Q:=law o P
  let A':=factor o A
  let y:=rows o x
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  have kf : ∀ l, y ∉ omittedColumn b (j l) :=
    fun l e => keep l ((omitted_iff o x (j l) _ _ _ _).mp e)
  have eh : 2 * (((1/κ)/κ) * ((J.card:ℝ)*|t|^2) + J.card) ≤
      J.card*(L*√(logSize n p))^2 := by
    rw [sq_abs]
    linarith only [mul_le_mul_of_nonneg_left eH (Nat.cast_nonneg J.card)]
  have raw:=large_raw (rotated o P data) wgt bn kp up cp gap j y t ap (show 1≤m by linarith)
    (same_exception o x good) hk kf ru small₁ small₂ (flatCut t) (fun _=>le_rfl) hH sh eh a1 (rc J o hk keep)
  have pr := population_intersection_precision Q (rotated o P data) kp up A' (factor_ok o fac) J t
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have gm : upperIntersection A' J t ≤ upperIntersection A' J (min s t) :=
    measureReal_mono (fun _ hx i hi => (min_le_right _ _).trans_lt (hx i hi)) (measure_ne_top _ _)
  let H : Matrix (Fin J.card) (Fin J.card) ℝ := (blockPopulation Q j)⁻¹
  have sp := population_block_inverse_spectrum Q (rotated o P data) kp up j
  have e := fit_shift_mass H kp up (fun z => (sp.2.2.2 z).1) (fun z => (sp.2.2.2 z).2) st
  have ge : upperIntersection A' J (min s t) ≤ F^J.card*upperIntersection A' J s := by
    rw [population_intersection_precision Q (rotated o P data) kp up A' (factor_ok o fac),
      population_intersection_precision Q (rotated o P data) kp up A' (factor_ok o fac)]
    exact e
  have he:=gm.trans ge
  rw [pr] at he
  refine (mul_le_mul_of_nonneg_left raw (by positivity : 0≤(2:ℝ)^J.card)).trans ?_
  rw [mul_add]
  apply add_le_add
  · have bnd: fitMult a * fitBasis L a κ U ^ J.card * α^J.card ≤ z^J.card:=by
      unfold z boundZ
      rw [mul_pow]
      have h:=zero_le_one.trans (fitZ_pos L a κ U)
      exact mul_le_mul (fitZ_ge L a κ U k1).2
        (pow_le_pow_left₀ (zero_le_one.trans a1) (by linarith) _) (by have:=zero_le_one.trans a1;positivity)
        (by positivity)
    have e1: exp (-(J.card:ℝ))≤r^2:=by rw [eq];exact dexp
    have ng:0≤upperIntersection A' J s:=measureReal_nonneg
    have fp:0<F:=exp_pos _
    have c₁:0≤SelfNormalized.GaussianOrthant.gaussianOrthantMass
        ((blockPopulation Q j)⁻¹ : Matrix (Fin J.card) (Fin J.card) ℝ) (flatCut t):=by
      unfold SelfNormalized.GaussianOrthant.gaussianOrthantMass
      exact div_nonneg (integral_nonneg fun _=>exp_nonneg _) (integral_nonneg fun _=>exp_nonneg _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul bnd he c₁ (by positivity))
      (by positivity:(0:ℝ)≤2^J.card)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e1 (show 0≤(2*Z)^J.card*upperIntersection A' J s by positivity))
    rw [show exp (-(J.card:ℝ))=(exp 1^J.card)⁻¹ by rw [exp_neg,←exp_nat_mul,mul_one]]
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    unfold Z A'
    simp only [mul_pow]
    exact le_of_eq (by ring)
  · have ku:J.card≤p:=by simpa using card_le_univ J
    have err:=fit_noise_slack (n:=n) (a:=a) (κ:=κ) (by linarith : 12≤m) (le_refl 0)
      (by unfold fitNormBase;positivity) k1 ku
    exact (mul_le_mul_of_nonneg_left err (by positivity:(0:ℝ)≤2^J.card)).trans_eq
      (by unfold price K D r;ring)

end OrdinaryWildThreeHalves.EvenFit
end
