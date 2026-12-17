import SelfNormalized.Section821OneBound
import SelfNormalized.Section819MaskCost
import SelfNormalized.Section820TwoPass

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

def fullTerm (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ) (J:Finset (Fin p)):ℝ:=
  if J=∅ then 1 else
    signedRawOrthant P (fun i=>A (coreIndex J i)) (coreIndex J) x t (flatCut t)

def fullCDF (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ):=affinePartial (fullTerm P A x t) (truncOrder (rate n p))

def fullFormula (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ):=max 0 (min 1 (fullCDF P A x t))

theorem full_bound [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t)
    (J:Finset (Fin p)) (ne:J≠∅):
    |fullTerm P A x t J| ≤ unmaskFactor κ U L * (weight A s (exp 7) J *
      (1+width (1*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) x)):=by
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation P j)⁻¹
  let R:=fun i=>A (j i)
  let E:=fitFactor R ⁻¹' orthant (flatCut t)
  have sp:=population_block_inverse_spectrum P data kp up j
  have c:(fitStd p).real E=upperIntersection A J t:=ordinary_Gaussian data A fac J t
  have e:(fitStd p).real E=gaussianOrthantMass H (flatCut t):=by
    rw [population_intersection_precision P data kp up A fac J t] at c;exact c
  have hp:0<(fitStd p).real E:=e.symm ▸
    (gaussianMass_pos_one H (one_div_pos.mpr up) (fun z=>(sp.2.2.2 z).1) (flatCut t)).1
  have g:=mask_log H kp up (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2) t
  rw [←e] at g
  have en:=fit_dual_energy data kp up R j (fun i l=>fac (j i) (j l))
  have h:=signed_size x j (card_pos.mpr (nonempty_iff_ne_empty.mpr ne)) (pop j P)
    (pop_diag data j) _ kp en tu E hp g
  rw [c] at h
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have gm : upperIntersection A J t ≤ upperIntersection A J s :=
    measureReal_mono (fun _ hx i hi => st.trans_lt (hx i hi)) (measure_ne_top _ _)
  rw [fullTerm,if_neg ne]
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (add_nonneg zero_le_one (width_nn ..))) (unmask_nn kp U L))
  exact (mul_le_mul_of_nonneg_left gm (by positivity)).trans (weight_upper (exp_nonneg _) sn A J)

theorem partial_bound (f g:Finset (Fin p)→ℝ) (m:ℕ):
    |affinePartial f m-affinePartial g m|≤∑J,|f J-g J|:=by
  unfold affinePartial affineLayer
  simp only [←sum_sub_distrib,←mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have a: (∑i∈range m, ∑J∈(univ:Finset (Fin p)).powersetCard i,|f J-g J|)≤∑J,|f J-g J|:=by
    have eq(i:ℕ):(univ:Finset (Fin p)).powersetCard i=
        (univ:Finset (Finset (Fin p))).filter (fun J=>J.card=i):=by ext J;simp
    simp_rw [eq];rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>abs_nonneg _)
  apply le_trans _ a
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact abs_sum_le_sum_abs ..

theorem no_screen [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {x y z:Rows n p} (agg:agrees b x y) (sub:keepColumns c z ⊆ keepColumns b x)
    (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t):
    |clippedFormula P A b x t-fullFormula P A y t| ≤ unmaskFactor κ U L *
       (maskBill A s (exp 7) c z + allWidth n P A s (exp 7) 1 y):=by
  have cap(a d:ℝ):|max 0 (min 1 a)-max 0 (min 1 d)|≤|a-d|:=by
    simp only [max_def,min_def];split_ifs <;> rw [abs_le] <;>
      constructor <;>linarith [le_abs_self (a-d),neg_le_abs (a-d)]
  refine (cap _ _).trans ((partial_bound _ _ _).trans ?_)
  rw [maskBill,allWidth,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro J _
  rw [←mul_add]
  have wn:=weight_nn (exp_nonneg 7) A s J
  have nn:=unmask_nn kp U L
  by_cases h:J⊆keepColumns b x
  · have e:affineTerm P A b x t J=fullTerm P A y t J:=by
      have k:=(kept_iff J x b).mpr h
      have eq(i l):x i (coreIndex J l)=y i (coreIndex J l):=
        agg _ ((mem_keep b x _).mpr (k l)) i
      have rawEq:raw (coreIndex J) x=raw (coreIndex J) y:=by
        funext i j;simp only [raw,eq]
      have cenEq:centeredDesign (coreIndex J) x=centeredDesign (coreIndex J) y:=by
        funext i j;simp only [centeredDesign,eq]
      simp only [affineTerm,fullTerm,if_pos h,signedRawOrthant,fitSigned,rawEq,cenEq]
    rw [e,sub_self,abs_zero]
    exact mul_nonneg nn (mul_nonneg wn (add_nonneg (by split<;>simp) (width_nn ..)))
  · have ne:J≠∅:=by intro eq;apply h;rw [eq];simp
    rw [affineTerm,if_neg ne,if_neg h,zero_sub,abs_neg,if_neg (fun u=>h (Finset.Subset.trans u sub))]
    exact full_bound data kp up A fac y tu sn st J ne

end OrdinaryWildThreeHalves.EvenFit.One
