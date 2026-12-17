import SelfNormalized.Section819RefitWidth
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


theorem refit_all [NeZero n] [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:curve A s∈Icc η (1-η)) (mn:0≤M)
    (bd:∀ (k:ℕ) (J:Fin k→Fin p) (T:ℝ),resampledCost (n:=n) ν P (width T (pop J P) J)
      (price n k T (M+1) C 0)) (V:ℝ):
    resampledCost (n:=n) ν P (allWidth n P A s z V)
      (sumBudget U η z*cost 1 V (M+1) C 0*rate n p^2):=by
  let μ:=(sample P n).prod (sample ν n)
  let y:=fun z:Rows n p×Vec n=>resample z.1 z.2
  let F:=fun (J:Finset (Fin p)) x=>weight A s z J *
    width (V*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) (y x)
  have ms:0≤M+1:=by positivity
  have cap:|(0:ℝ)|≤0*√(logSize n p)/√n:=by simp
  have h(J:Finset (Fin p)):Charge μ (F J)
      (weight A s z J*(cost J.card (V*(1+J.card)) (M+1) C 0*rate n p^2)):=by
    have q:=bd J.card (coreIndex J) (V*(1+J.card)*√(logSize n p))
    have f:=(Charge.mul q (weight_nn zn A s J))
    exact ⟨f.meas,f.nn,f.int,f.est.trans (mul_le_mul_of_nonneg_left
      (price_le (show n≤3*n by omega) ms cap _) (weight_nn zn A s J))⟩
  change Charge μ (fun x=>∑J,F J x) _
  refine ⟨Finset.measurable_sum _ (fun j _=>(h j).meas),fun x=>sum_nonneg
    (fun j _=>(h j).nn x),integrable_finset_sum _ (fun j _=>(h j).int),?_⟩
  rw [integral_finset_sum _ (f:=F) (fun j _=>(h j).int)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weight_bound data fac up ep zn central)
      (cost_non 1 V C 0 ms)) (sq_nonneg (rate n p)))
  rw [sum_mul,sum_mul];apply sum_le_sum;intro J _
  exact (h J).est.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (cost_poly J.card V C 0 ms) (sq_nonneg _)) (weight_nn zn A s J)).trans_eq (by ring))

end One

end OrdinaryWildThreeHalves.EvenFit
