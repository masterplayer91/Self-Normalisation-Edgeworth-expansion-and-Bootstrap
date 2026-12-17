import SelfNormalized.Section822RankSignedSieve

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



def grow (κ U R:ℝ):=exp (2*(1+R)^2*maskConst κ U)
theorem grow_positive (κ U R:ℝ):0<grow κ U R:=exp_pos _

theorem signed_majorant [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {R:ℝ} (sr:|s|≤R) (J:Finset (Fin p)) (j1:1≤J.card):
    1≤grow κ U R^J.card*upperIntersection A J s:=by
  let h:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation P h)⁻¹
  have sp:=population_block_inverse_spectrum P data kp up h
  have b:=mask_log H kp up (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2) s
  have hp:0<gaussianOrthantMass H (flatCut s):=
    (gaussianMass_pos_one H (one_div_pos.mpr up) (fun z=>(sp.2.2.2 z).1) (flatCut s)).1
  have e:upperIntersection A J s=gaussianOrthantMass H (flatCut s):=
    population_intersection_precision P data kp up A fac J s
  have j:1≤(J.card:ℝ):=by exact_mod_cast j1
  have nn:0≤maskConst κ U:=by unfold maskConst;positivity
  have m:(1+|s|)^2*(1+J.card:ℝ)*maskConst κ U ≤
      (1+R)^2*(2*J.card:ℝ)*maskConst κ U:=by
    apply mul_le_mul_of_nonneg_right _ nn
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (by linarith only [j]) (by positivity) (sq_nonneg _)
  rw [e,grow,←exp_nat_mul,←exp_log hp,←exp_add,one_le_exp_iff]
  dsimp only at b
  linarith only [b,m,show 0≤(1+|s|)^2*(1/κ)/2 by positivity]

theorem signed_weight [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {R:ℝ} (sn:0≤s) (sr:|s|≤R) (zn:0≤z) (J:Finset (Fin p)):
    z^J.card ≤ weight A s (z*grow κ U R) J:=by
  have gp:=grow_positive κ U R
  refine le_trans ?_ (weight_upper (mul_nonneg zn gp.le) sn A J)
  rcases Nat.eq_zero_or_pos J.card with h|h
  · have ne:=card_eq_zero.mp h
    letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
    simp [ne,upperIntersection,exceed]
  rw [mul_pow,mul_assoc]
  exact le_mul_of_one_le_right (pow_nonneg zn _) (signed_majorant data kp up A fac sr J h)

theorem lift_zero_window [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {R:ℝ} (sn:0≤s) (sr:|s|≤R) (zn:0≤z) (x:Rows n p):
    allWidth n P A 0 z 1 x ≤ allWidth n P A s ((2*z)*grow κ U R) 1 x:=by
  letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  apply sum_le_sum
  intro J _
  apply mul_le_mul_of_nonneg_right _ (width_nn ..)
  refine le_trans ?_ (signed_weight data kp up A fac sn sr (by positivity) J)
  unfold weight
  refine le_trans (avg_le (g:=fun _=>(2*z)^J.card) ?_) (avg_const ..).le
  intro o
  exact mul_le_of_le_one_right (by positivity) measureReal_le_one

end OrdinaryWildThreeHalves.EvenFit.One
