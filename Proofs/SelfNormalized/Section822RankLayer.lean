import SelfNormalized.Section821OneEnvelope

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



def motionWeight (A:Matrix (Fin p) (Fin p) ℝ) (r κ U:ℝ) (J:Finset (Fin p)):=
  weight A r (exp (fitShift κ U)) J * ((1+J.card:ℝ)^2*J.card)

theorem motion_weight_nn (A:Matrix (Fin p) (Fin p) ℝ) (r κ U:ℝ) (J:Finset (Fin p)):
    0≤motionWeight A r κ U J:=
  mul_nonneg (weight_nn (exp_pos _).le ..) (by positivity)

theorem layer_motion [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (X:Table p) (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B)
    (ht:|t|≤B) (rn:0≤r) (rs:r≤s) (st:s≤t) (J:Finset (Fin p)):
    |gramLayer P A t J X - gramLayer P A s J X| ≤
      (lipFactor κ U * B^3 * (t-s)) *
        (motionWeight A r κ U J * √(total (extract (coreIndex J) X))):=by
  have lp:=lip_factor_pos kp U
  have bn:0≤B:=by linarith
  have zn:=sub_nonneg.mpr st
  by_cases ne:J=∅
  · rw [gramLayer,if_pos ne,gramLayer,if_pos ne,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (motion_weight_nn ..) (sqrt_nonneg _))
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation P j)⁻¹
  let R:Matrix (Fin J.card) (Fin p) ℝ:=fun i=>A (j i)
  let Δ:=extract j X
  have sp:=population_block_inverse_spectrum P data kp up j
  have ff: R*R.transpose=blockPopulation P j:=by ext i l;exact fac (j i) (j l)
  have en:=fit_dual_energy data kp up R j (fun i l=>fac (j i) (j l))
  have hd(i l): |∑a,fitDual P j R i a*R l a|≤1:=by
    unfold fitDual
    rw [fit_dual R (blockPopulation P j) H (fun i l=>fac (j i) (j l)) sp.2.1]
    split_ifs <;> simp
  obtain ⟨he,hf⟩:=shell_tilt R _ ff sp.1 kp up (fun z=>(sp.2.2.2 z).1)
    (fun z=>(sp.2.2.2 z).2) hb hr hs rs st
  have h:=shell_slope_diff hb he hf en hd Δ kp ht st
  have u:=weight_upper (exp_nonneg (fitShift κ U)) rn A J
  rw [population_intersection_precision P data kp up A fac] at u
  rw [gramLayer,if_neg ne,gramLayer,if_neg ne]
  apply h.trans
  unfold motionWeight
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right u (by positivity)) (sqrt_nonneg _)) (by positivity))
  unfold lipFactor shellRate
  change _ ≤ _ * ((exp (fitShift κ U)^J.card*gaussianOrthantMass H (flatCut r)*_)*√(total Δ))
  exact le_of_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit.One
