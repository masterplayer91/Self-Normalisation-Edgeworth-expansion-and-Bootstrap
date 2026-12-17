import SelfNormalized.Section819RefitTotal
import SelfNormalized.Section819RefitGram
import SelfNormalized.Section819RefitMeans
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

namespace One
open Section811.Bridge
variable {C C₁ C₂ V z s:ℝ} {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}


/-- Expected size of the complete analytic width from screened_expansion
under the joint law of the original and the centered resampled rows. -/
theorem refit_envelope {w T:ℝ} (wt:weightClass ν B) (mn:0≤M) (up:0<U) (ep:0<η)
    (zn:0≤z) (wn:0≤w) (tn:0≤T) (V:ℝ):
    ∃K:ℝ,0<K ∧
    ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    Charge ((sample P n).prod (sample ν n)) (fun v=>
      envelopeCost n P A s z w V T (resample v.1 v.2)) (K*(logSize n p^3/n)):=by
  obtain ⟨C₁,h₁,e₁⟩:=refit_means (κ:=κ) (U:=U) wt mn
  obtain ⟨C₂,h₂,e₂⟩:=refit_gram (κ:=κ) (U:=U) wt mn
  let C:=C₁+C₂
  let G:=sumBudget U η z*cost 1 1 (M+1) C 0+2*(sumBudget U η w*cost 1 V (M+1) C 0)+T
  refine ⟨1+|G|,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  have bd(k:ℕ)(J:Fin k→Fin p)(v:ℝ):resampledCost (n:=n) ν P (width v (pop J P) J)
      (price n k v (M+1) C 0):=by
    obtain ⟨a,b⟩:=e₁ n p P data k J
    exact refit_price mn (add_nonneg h₁.le h₂.le) (le_add_of_nonneg_right h₂.le)
      (le_add_of_nonneg_left h₁.le) v a b (e₂ n p P data k J)
  have a:=refit_all data fac up ep zn central mn bd 1
  have b:=refit_all data fac up ep wn central mn bd V
  unfold resampledCost at a b
  have e:=(a.add (b.mul (by norm_num:(0:ℝ)≤2))).shift (mul_nonneg tn (sq_nonneg (rate n p)))
  refine ⟨e.meas,e.nn,e.int,e.est.trans ?_⟩
  rw [←rate_squared,←mul_assoc (2:ℝ),←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self G).trans
    (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _)

end One

end OrdinaryWildThreeHalves.EvenFit
