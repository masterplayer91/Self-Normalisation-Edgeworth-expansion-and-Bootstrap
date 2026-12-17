import SelfNormalized.Section821OneNoise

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

def baseSkew (V:Fin k→Vec p) (E:Set (Vec p)) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p):=
  (fitStd p).real E+∑i,∫w in E,rowSkew V t (centeredDesign J x i) w ∂fitStd p

theorem signed_split (V:Fin k→Vec p) (E:Set (Vec p)) (t:ℝ) (J:Fin k→Fin p)
    (x:Rows n p) (Δ:Table k):
    (∫w in E,fitSigned V Δ t J x w ∂fitStd p)=
    baseSkew V E t J x + orthantSlope V t E Δ:=by
  have i(i:Fin n):IntegrableOn (rowSkew V t (centeredDesign J x i)) E (fitStd p):=
    ((row_skew_mem ..).integrable (by norm_num)).integrableOn
  unfold fitSigned baseSkew
  rw [integral_add (((EvenFit.fit_signed_mem ..).integrable (by norm_num)).integrableOn)
      (integrable_finset_sum _ (fun j _=>i j)),integral_finset_sum _ (fun j _=>i j),slope_expansion]
  ring

def noiseTerm (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ) (J:Finset (Fin p)):ℝ:=
  if J=∅ then 1 else
    let j:=coreIndex J
    let R:=fun i=>A (j i)
    let V:=fitDual P j R
    let E:=fitFactor R ⁻¹' orthant (flatCut t)
    baseSkew V E t j (resample x w) + orthantSlope V t E (raw j x-pop j P) +
      orthantSlope V t E (gramNoise j x w)

def noiseCDF (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ):=affinePartial (noiseTerm P A x w t) (truncOrder (rate n p))

def noiseFormula (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ):=max 0 (min 1 (noiseCDF P A x w t))

/-- A signed difference at the same radius has no Gaussian mass or original
Gram term. The two varying terms are the cubic skew difference and the
linear response to the uncentered squared-multiplier score. -/
theorem noise_sub (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ) (J:Finset (Fin p)) (ne:J≠∅):
    let j:=coreIndex J
    let R:=fun i=>A (j i)
    let V:=fitDual P j R
    let E:=fitFactor R ⁻¹' orthant (flatCut t)
    noiseTerm P A x w t J-fullTerm P A x t J=
      (baseSkew V E t j (resample x w)-baseSkew V E t j x)+
      orthantSlope V t E (gramNoise j x w):=by
  simp only [noiseTerm,fullTerm,if_neg ne,signedRawOrthant,signed_split];ring

def recenterBill (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) (x:Rows n p) (w:Vec n):=
  ∑J:Finset (Fin p),weight A s (exp 4) J *
    (J.card*(2*∑i,centerBill x w (coreIndex J i)))

theorem recenter_bound [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) (w:Vec n) (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t):
    |fullFormula P A (resample x w) t-noiseFormula P A x w t| ≤
    maskFactor κ U L * logSize n p * recenterBill A s x w:=by
  have cap(a d:ℝ):|max 0 (min 1 a)-max 0 (min 1 d)|≤|a-d|:=by
    simp only [max_def,min_def];split_ifs <;> rw [abs_le] <;>
      constructor <;>linarith [le_abs_self (a-d),neg_le_abs (a-d)]
  refine (cap _ _).trans ((partial_bound _ _ _).trans ?_)
  rw [recenterBill,mul_sum]
  apply sum_le_sum
  intro J _
  have d1:=logSize_ge_one n p
  have nn:=mask_factor_nn kp U L
  have dn:=zero_le_one.trans d1
  have wn:=weight_nn (exp_nonneg 4) A s J
  by_cases ne:J=∅
  · simp [ne,noiseTerm,fullTerm]
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation P j)⁻¹
  let R:=fun i=>A (j i)
  let E:=fitFactor R ⁻¹' orthant (flatCut t)
  let Δ:=(raw j (resample x w)-pop j P)-(raw j x-pop j P+gramNoise j x w)
  have sp:=population_block_inverse_spectrum P data kp up j
  have c:(fitStd p).real E=upperIntersection A J t:=ordinary_Gaussian data A fac J t
  have e:(fitStd p).real E=gaussianOrthantMass H (flatCut t):=by
    rw [population_intersection_precision P data kp up A fac J t] at c;exact c
  have hp:0<(fitStd p).real E:=e.symm ▸
    (gaussianMass_pos_one H (one_div_pos.mpr up) (fun z=>(sp.2.2.2 z).1) (flatCut t)).1
  have g:=mask_log H kp up (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2) t
  rw [←e] at g
  have en:=fit_dual_energy data kp up R j (fun i l=>fac (j i) (j l))
  have pn:0≤maskConst κ U:=by unfold maskConst; positivity
  have h:=mask_orthant (L:=1/κ) (b:=(1+|t|)*(1+J.card)*maskConst κ U)
    t (le_add_of_nonneg_right (abs_nonneg t)) (by positivity) (by positivity) E hp g (fitDual P j R) en Δ
  have a:=mask_scale J.card d1 tu (one_div_nonneg.mpr kp.le) (maskConst κ U)
  have eq:fullTerm P A (resample x w) t J-noiseTerm P A x w t J=orthantSlope (fitDual P j R) t E Δ:=by
    change _=orthantSlope (fitDual P (coreIndex J) (fun i=>A (coreIndex J i))) t
      (fitFactor (fun i=>A (coreIndex J i)) ⁻¹' orthant (flatCut t))
      ((raw (coreIndex J) (resample x w)-pop (coreIndex J) P)-
        (raw (coreIndex J) x-pop (coreIndex J) P+gramNoise (coreIndex J) x w))
    simp only [fullTerm,noiseTerm,if_neg ne,signedRawOrthant,signed_split,map_sub,map_add];ring
  rw [eq];rw [c] at h
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have gm : upperIntersection A J t ≤ upperIntersection A J s :=
    measureReal_mono (fun _ hx i hi => st.trans_lt (hx i hi)) (measure_ne_top _ _)
  have u:=(mul_le_mul_of_nonneg_left gm (show 0≤exp 4^J.card by positivity)).trans
    (weight_upper (exp_nonneg _) sn A J)
  have v:=gram_center_bound j x w P
  have z:=mul_le_mul u v (sqrt_nonneg _) wn
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (sqrt_nonneg _))
    (hp.le.trans_eq c)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (mul_nonneg nn dn))
  change exp 4 ^ J.card*(maskScale (1/κ) L (maskConst κ U)*logSize n p)*√(total Δ)*upperIntersection A J t ≤
    maskFactor κ U L*logSize n p*(exp 4^J.card*upperIntersection A J t*√(total Δ))
  unfold maskFactor;exact le_of_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit.One
