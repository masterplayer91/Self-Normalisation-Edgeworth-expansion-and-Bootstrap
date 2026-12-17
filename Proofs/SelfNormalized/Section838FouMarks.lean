import SelfNormalized.Section838FouCap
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

theorem price_large : 1≤3*price:=by
  unfold price
  have e:1≤exp 1:=one_le_exp_iff.mpr zero_le_one
  nlinarith [sq_nonneg (exp 1)]

theorem mark_fee {V:ℝ}
    (rs:frequencyFee (B:=B) P F x r α J V≤1/16) (i:Fin n) :
    (V*polyCost B ((α:ℂ)*((gramResponse n P F r (outer (x i))/(n:ℝ):ℝ):ℂ))
      ((α:ℂ)*(cubicResponse P F x r i:ℂ)))^2 ≤ 1:=by
  have b:0≤blockFourth J x:=by unfold blockFourth;positivity
  have f:0≤marksFee P F x r α B:=by unfold marksFee;positivity
  have q:1≤3*price+18*(V^2*(2*k)):=price_large.trans (le_add_of_nonneg_right (by positivity))
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (single_le_sum
    (f:=fun i=>polyCost B ((α:ℂ)*((gramResponse n P F r (outer (x i))/(n:ℝ):ℝ):ℂ))
      ((α:ℂ)*(cubicResponse P F x r i:ℂ))^2)
    (fun _ _=>sq_nonneg _) (mem_univ i)) (sq_nonneg V)).trans ?_
  change V^2*marksFee P F x r α B≤1
  have h0:0≤V^2*marksFee P F x r α B:=by positivity
  have h1:0≤V^4*(16*k*blockFourth J x/n):=by positivity
  unfold frequencyFee at rs
  have h2:=mul_le_mul_of_nonneg_right q (show 0≤8*(V^4*(16*k*blockFourth J x/n)+V^2*marksFee P F x r α B) by positivity)
  linarith only [h1,h2,rs]

theorem marked_cap {H:ℝ}
    (bn:0≤B) (hp:1≤H) (θ:Vec k) (he:energy θ≤k*H^2)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16)
    (i:Fin n) (w:ℝ) (hw:|w|≤B) :
    |(∑j,θ j)*α*((gramResponse n P F r (outer (x i))/n)*(w^2-1)+
       cubicResponse P F x r i*(w^3-1))| ≤ 1:=by
  let a:=α*(gramResponse n P F r (outer (x i))/n)
  let b:=α*cubicResponse P F x r i
  have e:=mark_fee P F J x r α rs i
  simp only [polyCost,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at e
  have d:fitV k B H*(|a| *(B^2+1)+|b| *(B^3+1))≤1:=by
    exact le_of_sq_le_sq (by rw [one_pow];exact e) zero_le_one
  have a₁(m:ℕ):|w^m-1|≤B^m+1:=by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_pow]
    exact add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) hw _) _
  have a₂:|a*(w^2-1)+b*(w^3-1)|≤|a| *(B^2+1)+|b| *(B^3+1):=by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul a,abs_mul b]
    exact add_le_add (mul_le_mul_of_nonneg_left (a₁ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (a₁ _) (abs_nonneg _))
  have V:0≤fitV k B H:=by have h₀:=zero_le_one.trans hp;unfold fitV;positivity
  rw [mul_assoc,mul_add,←mul_assoc α,←mul_assoc α,abs_mul]
  exact (mul_le_mul (sum_tilt bn hp θ he) a₂ (abs_nonneg _) V).trans d
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
