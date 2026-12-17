import SelfNormalized.Section818ScatterPrice
import SelfNormalized.Section818ScatterDesign
import SelfNormalized.Section818ScatterCompare
import SelfNormalized.Section818SingletonResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildCube (wildCDF)
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}

theorem nonlinear_bound [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {F:Matrix (Fin p) (Fin p) ℝ} {K s a N:ℝ}
    (data:dataClass P M κ K)
    (fac:∀i j,(∑ b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (wt:weightClass ν B) (gap:ScalarGap ν a) (ap:0<a)
    (bn:0≤B) (cp:0<c) (cu:c≤1) (qp:0<Q) (ln:0≤L) (nn:0≤N)
    {x:Rows n p} (g:GoodMid P c Q x) (ru:rate n p≤1) (sn:0≤s) (tn:0≤t)
    (near:|min s t-s| *(1+|s|)≤1) (tu:t≤L*√(logSize n p)) :
    N * |wildCDF ν t (screen c x)-tangentCDF ν c x t| ≤
    allWidth n P F s ((1+scalarPrice Q L)*(N*(2*pen (colBound Q c) B L a))) 1 x :=by
  let S:=keepColumns c x
  let H:=2*pen (colBound Q c) B L a
  let z:=(1+scalarPrice Q L)*(N*H)
  have hn:0≤H:=mul_nonneg (by norm_num) (pen_nonneg _ _ _ ap)
  have snn:=scalarPrice_nn Q L
  have zn:0≤z:=by unfold z; positivity
  have step:=bill_sum data fac x S (fun j h=>g.2.2 j ((mem_keep c x j).mp h)) ru sn tn near tu zn
  let W:=allWidth n P F s z 1 x
  have wn:0≤W:=sum_nonneg (fun _ _=>mul_nonneg (weight_nn zn _ _ _) (width_nn ..))
  have cmp: |wildCDF ν t (screen c x)-tangentCDF ν c x t| ≤
      H*(∑j∈S,exp (-t^2/2)*(1+t)*bill (logSize n p) (coeff x j)):=by
    refine (compare_screen ν c x tn).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj=>both_signs wt gap ap (coeff x j) (colBound_pos qp cp).le
      (logSize_ge_one n p) ln bn tn tu
      (retained_design data g cp cu qp ru j ((mem_keep c x j).mp hj))
  apply le_of_mul_le_mul_left _ (by positivity:0<1+scalarPrice Q L)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cmp nn)
    (by positivity:0≤1+scalarPrice Q L)).trans ?_
  rw [←mul_assoc N,←mul_assoc]
  exact step.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) wn)

end Scatter

end OrdinaryWildThreeHalves.EvenFit
