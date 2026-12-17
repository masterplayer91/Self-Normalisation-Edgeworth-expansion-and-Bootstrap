import SelfNormalized.Section822Explicit
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

variable {K E v S:ℝ} [NeZero n] [NeZero p]
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)
variable {Y:ℝ}

def width (k:ℕ) (L ρ:ℝ) :=
  √(208*(k:ℝ)^2*(1+L)^2*((k:ℝ)+1)/cushion (slack ρ)^2)

theorem width_bound (n p k:ℕ) [NeZero n] [NeZero p] (L ρ:ℝ) :
    step n p k L ρ ≤ width k L ρ * logSize n p^2/n := by
  let D:=logSize n p
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  unfold step width
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity),div_pow,mul_pow,sq_sqrt (by positivity)]
  simp only [jitterV,NNReal.coe_mk,Motion.jitter]
  let C:=208*(k:ℝ)^2*(1+L)^2*((k:ℝ)+1)/cushion (slack ρ)^2
  have g:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ du (by decide:3≤4))
      (show 0≤C by unfold C;positivity)) (sq_nonneg (n:ℝ))
  unfold C D at g
  convert g using 1 <;> ring

def motionFee (k:ℕ) (κ U W L ρ:ℝ) :=
  4*k*(2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ)*width k L ρ*(1+W)

theorem motion_bound (k:ℕ) (kp:0<κ) (U L ρ:ℝ) (wn:0≤W) (sz:|s|≤W*√(logSize n p)) :
    2*movement k κ U s (step n p k L ρ) ≤ motionFee k κ U W L ρ * rate n p^2 := by
  have d:=logSize_ge_one n p
  have dn:=zero_le_one.trans d
  have z:1+|s|≤(1+W)*logSize n p:=by
    have j:√(logSize n p)≤ logSize n p:=by
      nlinarith only [d,Real.one_le_sqrt.mpr d,sq_sqrt dn]
    linarith only [d,sz,mul_le_mul_of_nonneg_left j wn]
  have e:=mul_le_mul (width_bound n p k L ρ) z (by positivity) (by unfold width;positivity)
  let A:=4*(k:ℝ)*(2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ)
  have q:=mul_le_mul_of_nonneg_left e (show 0≤A by unfold A;positivity)
  unfold A at q
  rw [rate_squared]
  unfold motionFee movement
  convert q using 1 <;> ring

end OrdinaryWildThreeHalves.EvenFit.Signed
