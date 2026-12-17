import SelfNormalized.Section819FixedGlobal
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

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)

theorem sum_weight_square {ι:Type} [Fintype ι] (w y:ι→ℝ)
    (wn:∀j,0≤w j) (yn:∀j,0≤y j):
    (∑j,w j * √(y j))^2 ≤ (∑j,w j)*(∑j,w j*y j):=by
  have g:=sum_mul_sq_le_sq_mul_sq Finset.univ (fun j=>√(w j)) (fun j=>√(w j)*√(y j))
  simpa only [←mul_assoc,←sq,mul_pow,sq_sqrt (wn _),sq_sqrt (yn _)] using g

theorem fixed_square [NeZero n] [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) {V s:ℝ} (tu:|t|≤V*√(logSize n p))
    (st:|min s t-s| * (1+|s|) ≤ 1)
    (ep:0<η) (cent:curve A s∈Icc η (1-η)):
    (fixedRank P A x t-curve A t)^2 ≤
      (maskFactor κ U V^2*sumBudget U η (maskZ κ U))*allWidth n P A s (maskZ κ U) 1 x:=by
  let w:=weight A s (maskZ κ U)
  let y:=fun J:Finset (Fin p)=>width (1*(1+J.card)*√(logSize n p))
      (pop (coreIndex J) P) (coreIndex J) x
  have wn(J):0≤w J:=weight_nn (maskZ_nn κ U) ..
  have yn(J):0≤y J:=width_nn ..
  have pn:=mask_factor_nn kp U V
  have e:|fixedRank P A x t-curve A t|≤maskFactor κ U V*∑J,w J*√(y J):=by
    rw [abs_sub_comm,←gram_empty (n:=n) P A x t,gramRank,fixedRank,add_sub_add_left_eq_sub,
      priceTable,priceTable,←apply_table,←apply_table,mul_sum]
    apply (mask_response ..).trans
    apply sum_le_sum;intro J _
    refine (mask_layer_sqrt data kp up A fac x tu st (-1) J).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (wn J)) pn)
    exact mul_le_of_le_one_left (sqrt_nonneg _) (by split <;>simp)
  have b:∑J,w J ≤sumBudget U η (maskZ κ U):=by
    apply le_trans _ (weight_bound data fac up ep (maskZ_nn κ U) cent)
    exact sum_le_sum fun J _=>le_mul_of_one_le_right (wn J)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have r:=pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow] at r
  rw [mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_left ((sum_weight_square w y wn yn).trans
    (mul_le_mul_of_nonneg_right b (sum_nonneg fun j _=>mul_nonneg (wn j) (yn j)))) (sq_nonneg _))

end OrdinaryWildThreeHalves.EvenFit
