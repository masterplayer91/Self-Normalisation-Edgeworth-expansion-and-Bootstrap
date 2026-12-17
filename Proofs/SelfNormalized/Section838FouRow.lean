import SelfNormalized.Section838FouMarks
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
open Section811

open Trilinear (cubicResponse centeredCDF)
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

def rowTilt (θ:Vec k) (i:Fin n) (w:ℝ) :=
  w * project (centeredDesign J x)
    (fun j=>θ j*(1-t/2*w*centeredDesign J x i j)) i +
  (∑j,θ j)*α*((gramResponse n P F r (outer (x i))/n)*(w^2-1)+
       cubicResponse P F x r i*(w^3-1))

theorem rowTilt_cont (θ:Vec k) (i:Fin n) : Continuous (rowTilt P F J x t r α θ i):=by
  unfold rowTilt project
  fun_prop

theorem rowTilt_cap {H T:ℝ} (bn:0≤B) (hp:1≤H)
    (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (he:energy θ≤k*H^2)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16)
    (i:Fin n) (w:ℝ) (hw:|w|≤B) :
    |rowTilt P F J x t r α θ i w|≤3:=by
  refine (abs_add_le ..).trans ?_
  exact (add_le_add (base_cap g tp ts θ th i w hw)
    (marked_cap P F J x r α bn hp θ he rs i w hw)).trans (by norm_num)

theorem rowTilt_sum (θ:Vec k) (w:Vec n) :
    (∑j,refitTrial P F J x t r α w j*θ j)=
      t/2*(∑j,θ j) + ∑i,rowTilt P F J x t r α θ i (w i):=by
  have h (j:Fin k) :
      refitTrial P F J x t r α w j=t/2+∑i,(w i*centeredDesign J x i j*
        (1-t/2*w i*centeredDesign J x i j)+
        α*((gramResponse n P F r (outer (x i))/n)*(w i^2-1)+
          cubicResponse P F x r i*(w i^3-1))):=by
    rw [fitted_phase,shift,sub_add_eq_add_sub,add_sub_assoc,←sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    have e:(x i (J j)-(∑h,x h (J j))/n)^2/n=(centeredDesign J x i j)^2:=by
      unfold centeredDesign
      rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
    unfold cubicPhase qRow cRow
    rw [e]
    ring
  simp only [h,add_mul,Finset.sum_mul]
  rw [sum_add_distrib]
  rw [mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold rowTilt project
  rw [mul_sum,Finset.sum_mul,Finset.sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
