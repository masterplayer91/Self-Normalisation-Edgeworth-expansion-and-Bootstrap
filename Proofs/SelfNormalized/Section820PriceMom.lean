import SelfNormalized.Section820Price
import SelfNormalized.Section820GramTilt
import SelfNormalized.Section820Motion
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



variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}

theorem price_sq [NeZero p] (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) (tc:curve A t∈Icc (η/2) (1-η/2)) (n:ℕ):
    (∑i,∑j,|priceTable n P A Finset.univ t i j|)^2≤
      (priceConst κ U η)^2 * (logSize 1 p)^2:=by
  rw [←mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _)
    (price_norm data kp up A fac ep eu tc n) _

theorem fixed_variance [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (mn:0≤M)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) (tc:curve A t∈Icc (η/2) (1-η/2)):
    Charge (sample P n) (fun x=>(fixedRank P A x t-curve A t)^2)
      (M*priceConst κ U η ^ 2 * (logSize 1 p)^2/n):=by
  simp only [fixedRank,add_sub_cancel_left]
  have e:=gram_diff_charge (n:=n) data (priceTable n P A Finset.univ t)
  refine ⟨e.meas,e.nn,e.int,e.est.trans ?_⟩
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (price_sq data kp up fac ep eu tc n) mn) (Nat.cast_nonneg _)

theorem log_restrict [NeZero n] (p:ℕ):logSize 1 p ≤ logSize n p:=by
  have h:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  simpa [logSize] using Real.log_nonneg h

theorem price_score [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (mn:0≤M)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) (tc:curve A t∈Icc (η/2) (1-η/2))
    {a G:ℝ} (ag:a^2 * logSize 1 p ≤ G):
    Motion.Score P (fun y=>a * gramScore (priceTable n P A Finset.univ t) P y / √(logSize n p))
      (M*priceConst κ U η ^ 2 * G):=by
  let H:=priceTable n P A Finset.univ t
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have pp:=zero_lt_one.trans_le (logSize_ge_one 1 p)
  have f:=gram_score_charge data H
  have m:=gram_score_meas P H
  obtain ⟨i,z⟩:=centered_score data H
  refine ⟨(measurable_const.mul m).div_const _,(i.const_mul a).div_const _,?_,?_⟩
  · rw [integral_div,integral_const_mul,z,mul_zero,zero_div]
  · have v:0≤a^2/logSize n p:=by positivity
    have j:=f.mul v
    have eq(y:Vec p): (a * gramScore H P y / √(logSize n p))^2=
        (a^2/logSize n p)*(gramScore H P y)^2:=by
      rw [div_pow,mul_pow,sq_sqrt dp.le];ring
    change Charge _ (fun y=>(a * gramScore H P y / √(logSize n p))^2) _
    simp_rw [eq]
    refine ⟨j.meas,j.nn,j.int,j.est.trans ?_⟩
    have h₁:=mul_le_mul_of_nonneg_left (price_sq data kp up fac ep eu tc n) mn
    have h₂:a^2*(logSize 1 p)^2≤G*logSize n p:=by
      nlinarith only [mul_le_mul_of_nonneg_right ag pp.le,
        mul_le_mul_of_nonneg_left (log_restrict (n:=n) p)
          ((mul_nonneg (sq_nonneg a) pp.le).trans ag)]
    refine (mul_le_mul_of_nonneg_left h₁ v).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ dp]
    linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg mn (sq_nonneg (priceConst κ U η)))]

end OrdinaryWildThreeHalves.EvenFit
