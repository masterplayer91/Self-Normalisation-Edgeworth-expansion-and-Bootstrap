import SelfNormalized.Section820PriceMom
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



open SelfNormalized.Specification (projectedGap)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ} {b ρ W G:ℝ}

theorem price_motion_eq [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (a t:ℝ):
    Motion.motion (n:=n) (fun y=>a*gramScore (priceTable n P A Finset.univ t) P y/√(logSize n p))
      =fun x=>a*(fixedRank P A x t-curve A t):=by
  have dp:√(logSize n p)≠0:=(sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p))).ne'
  funext x
  rw [Motion.motion,Motion.offset,fixed_rank_eq,add_sub_cancel_left,←sum_div,←mul_sum]
  rw [div_right_comm,mul_div_cancel₀ _ dp,mul_div_assoc]

/-- Signed cancellation for any fixed projected block, with the actual
full-dimensional Gram coefficients. The constants are uniform in the
ambient dimension. The box and its projection dimension are fixed here. -/
theorem price_box [NeZero k] (kp:0<κ) (up:0<U) (mn:0≤M)
    (ep:0<η) (eu:η<1/2) (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (wo:1≤W) (gn:0≤G) (l v:Vec k):
    ∃C:ℝ,0<C ∧ ∀ (n p m:ℕ) [NeZero n] [NeZero p]
      (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
      dataClass P M κ U → projectedGap P m b ρ →
      (∀i j,(∑z,A i z*A j z)=WildCountSupport.Specification.correl P i j) →
      ∀(J:Fin k ↪ Fin p), k≤m → ∀(a s t:ℝ), a^2*logSize 1 p≤G →
      |s|≤W*√(logSize n p) → curve A t∈Icc (η/2) (1-η/2) →
      |Motion.rawBox n P J s (fun x=>a*(fixedRank P A x t-curve A t)) l v -
        Motion.rawBox n P J s (fun _=>0) l v| ≤ C*(logSize n p^3/n):=by
  obtain ⟨C,cp,main⟩:=Motion.uniform_score_box (κ:=κ) (U:=U) bp rn ru wo
    (show 0≤M*priceConst κ U η ^ 2 * G by positivity) mn l v
  refine ⟨C,cp,?_⟩
  intro n p m _ _ P A data cr fac J km a s t ag sh tc
  rw [←price_motion_eq]
  exact main n p m P data cr J km _ s (price_score data kp up mn fac ep eu tc ag) sh

end OrdinaryWildThreeHalves.EvenFit
