import SelfNormalized.Section822RankPopulation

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



variable {M₆:ℝ}

def responseEnergy (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r κ U L η:ℝ) (x:Rows n p) (w:Vec n):=
  deprojectScale κ U η 1 L (logSize n p)*
    (gramBudget A r (gramDiff P x)+gramBudget A r (gramDiff P x+gramNoise id x w))

def rankEnergy (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r κ U L η M₆:ℝ) (x:Rows n p) (w:Vec n):=
  (populationPrice κ U L M₆ η * rate n p)^2 + responseEnergy P A r κ U L η x w +
    (rankWidth n A r κ U L (gramDiff P x+gramNoise id x w))^2

def rankPrice (κ U L η M M₆ B:ℝ):=
  populationPrice κ U L M₆ η ^2 + deprojectPrice κ U η 1 L M B +
    modPrice κ U L η*jointGramCost M B

theorem rank_price_nn (κ U L η M M₆ B:ℝ) (mn:0≤M):0≤rankPrice κ U L η M M₆ B:=by
  unfold rankPrice deprojectPrice deprojectScale modPrice sumBudget jointGramCost;positivity

theorem rank_energy_charge [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (wt:weightClass ν B) (up:0<U) (ep:0<η) (mn:0≤M)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (L M₆:ℝ):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>rankEnergy P A r κ U L η M₆ z.1 z.2)
      (rankPrice κ U L η M M₆ B*(logSize n p^3/n)):=by
  have a:Charge ((sample P n).prod (sample ν n))
      (fun _=>(populationPrice κ U L M₆ η * rate n p)^2)
      (populationPrice κ U L M₆ η^2*(logSize n p^3/n)):=
    ⟨measurable_const,fun _=>sq_nonneg _,integrable_const _,by
      rw [integral_const,measureReal_univ_eq_one,one_smul,mul_pow,rate_squared]⟩
  have h:=projection_charge (n:=n) data wt up ep mn zero_lt_one κ A fac cent L
  have z:0≤deprojectPrice κ U η 1 L M B:=by
    unfold deprojectPrice deprojectScale sumBudget jointGramCost;positivity
  have b:Charge ((sample P n).prod (sample ν n)) (fun z=>responseEnergy P A r κ U L η z.1 z.2)
      (deprojectPrice κ U η 1 L M B*(logSize n p^3/n)):=
    ⟨h.meas,h.nn,h.int,h.est.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (logSize_ge_one _ _) (by decide)) (Nat.cast_nonneg _)) z)⟩
  rw [rankPrice,add_mul,add_mul]
  exact (a.add b).add (rankWidth_charge data wt up ep mn A fac cent L)

theorem pair_energy [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (tu:|t|≤L*√(logSize n p)) (rt:r≤t)
    (qu:|q|≤L*√(logSize n p)) (rq:r≤q) (x:Rows n p) (w:Vec n):
    (gramResponse n P A t (gramDiff P x))^2 +
    (gramResponse n P A q (gramDiff P x+gramNoise id x w))^2 ≤
    responseEnergy P A r κ U L η x w:=by
  have rn:=radius_nonneg A ep cent
  unfold responseEnergy deprojectScale
  rw [div_one,one_mul,mul_add]
  exact add_le_add (gram_squared data kp up ep A fac _ tu rn rt cent)
    (gram_squared data kp up ep A fac _ qu rn rq cent)

end OrdinaryWildThreeHalves.EvenFit.One
