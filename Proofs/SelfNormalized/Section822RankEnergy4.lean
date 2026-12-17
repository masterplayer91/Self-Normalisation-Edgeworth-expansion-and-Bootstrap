import SelfNormalized.Section822RankBase4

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



open Trilinear (weightedBase)

def rankEnergy4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r κ U L η:ℝ) (x:Rows n p) (w:Vec n):=
  (2*√(cubeEnergy P A r κ U L η x w))^2 + responseEnergy P A r κ U L η x w +
    (rankWidth n A r κ U L (gramDiff P x+gramNoise id x w))^2

def rankPrice4 (κ U L η M B T:ℝ):=
  4*coreCost κ U L η M B T + deprojectPrice κ U η 1 L M B +
    modPrice κ U L η*jointGramCost M B

theorem rank_price_nn4 (kp:0<κ) (U L η M B T:ℝ) (mn:0≤M) (tn:0≤T):
    0≤rankPrice4 κ U L η M B T:=by
  have :=Trilinear.price_nn kp U L
  unfold rankPrice4 deprojectPrice deprojectScale modPrice coreCost jointPrice
    Trilinear.centeringPrice sumBudget jointGramCost;positivity

theorem rank_energy_charge4 [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (wt:weightClass ν B) (kp:0<κ) (up:0<U)
    (ep:0<η) (mn:0≤M) (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) {T:ℝ} (tn:0≤T)
    (j:∀i j l, Charge ((sample P n).prod (sample ν n))
      (fun z=>cubeEntry P (resample z.1 z.2) i j l) (T/n)) (L:ℝ):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>rankEnergy4 P A r κ U L η z.1 z.2)
      (rankPrice4 κ U L η M B T*(logSize n p^3/n)):=by
  have c:=cube_energy_charge data wt kp up ep mn A fac cent tn j L
  have a:Charge ((sample P n).prod (sample ν n))
      (fun z=>(2*√(cubeEnergy P A r κ U L η z.1 z.2))^2)
      (4*coreCost κ U L η M B T*(logSize n p^3/n)):=by
    rw [mul_assoc]
    refine RefitGram.charge_mono (c.mul (by norm_num:(0:ℝ)≤4)) ?_ (fun _=>sq_nonneg _) ?_
    · exact (measurable_const.mul c.meas.sqrt).pow_const _
    · intro z
      have nn:0≤cubeEnergy P A r κ U L η z.1 z.2:=c.nn z
      rw [mul_pow,sq_sqrt nn];norm_num
  have h:=projection_charge (n:=n) data wt up ep mn zero_lt_one κ A fac cent L
  have z:0≤deprojectPrice κ U η 1 L M B:=by
    unfold deprojectPrice deprojectScale sumBudget jointGramCost;positivity
  have b:Charge ((sample P n).prod (sample ν n)) (fun z=>responseEnergy P A r κ U L η z.1 z.2)
      (deprojectPrice κ U η 1 L M B*(logSize n p^3/n)):=
    ⟨h.meas,h.nn,h.int,h.est.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (logSize_ge_one _ _) (by decide)) (Nat.cast_nonneg _)) z)⟩
  rw [rankPrice4,add_mul,add_mul]
  exact (a.add b).add (rankWidth_charge data wt up ep mn A fac cent L)


theorem small_cube [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (tu:|t|≤L*√(logSize n p)) (rt:r≤t)
    (x:Rows n p) (w:Vec n) (small:rankEnergy4 P A r κ U L η x w≤1):
    cubeEnergy P A r κ U L η x w≤1:=by
  have d:=pair_energy data kp up ep A fac cent tu rt tu rt x w
  by_cases a:0≤cubeEnergy P A r κ U L η x w
  · unfold rankEnergy4 at small
    rw [mul_pow,sq_sqrt a] at small
    linarith only [small,d,a,sq_nonneg (gramResponse n P A t (gramDiff P x)),
      sq_nonneg (gramResponse n P A t (gramDiff P x+gramNoise id x w)),
      sq_nonneg (rankWidth n A r κ U L (gramDiff P x+gramNoise id x w))]
  exact (le_of_not_ge a).trans zero_le_one

end OrdinaryWildThreeHalves.EvenFit.One
