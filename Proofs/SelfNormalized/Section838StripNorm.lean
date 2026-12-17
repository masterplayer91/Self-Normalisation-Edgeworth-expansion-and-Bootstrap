import SelfNormalized.Section838StripScales
import SelfNormalized.Section838StripZero
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 780000
variable [NeZero n] [NeZero p]

/-- The residual distributional inputs after normalization. For high_level,
put F j = R j k + R j m, W = fee times exp(-s²/2), T = rateConstant
and V = markCost. Neither normalized scalar quantity has been assumed
bounded. -/
theorem grouped_rate {F : Fin p → ℝ} {W V T β : ℝ}
    (P : ProbabilityMeasure (Vec p)) (rp : 0 < r) (ln : 0 ≤ L₀)
    (sl : |s| ≤ L₀*√(logSize n p))
    (cap : densityScale p*(2*β)+(rate n p)^2 ≤ T*(logSize n p^3/n))
    (wn : 0 ≤ W) (fn : ∀ j,0 ≤ F j) :
    let D := logSize n p
    let q := densityScale p
    let Z := 5*β+2*(|s|+1/q+1)*(V*(D/n))+D^2/n
    let A := 5/2*T+6*(L₀+2)*|V| + 3
    M/(r*√n/√D)^4 * tailSum P n s + W*(∑ j,F j*Z) ≤
      (M/r^4 * (tailSum P n s / ((n:ℝ)*D)) + (W*(∑ j,F j)/q)*A)*(D^3/n) := by
  intro D q Z A'
  have qp : 0 < q := by unfold q densityScale; positivity
  have sn := sum_nonneg (s:=Finset.univ) (fun j _ => fn j)
  have scale : q*Z ≤ A'*(D^3/n) := scalar_rate (V:=V) ln sl cap
  have pos := div_nonneg (mul_nonneg wn sn) qp.le
  have raw := mul_le_mul_of_nonneg_left scale pos
  have eq : W*(∑ j,F j*Z) = W*(∑ j,F j)/q*(q*Z) := by
    rw [←Finset.sum_mul,←mul_assoc W,←mul_assoc (W*(∑ j,F j)/q),div_mul_cancel₀ _ qp.ne']
  rw [eq,add_mul (M/r^4 * (tailSum P n s / ((n:ℝ)*D))),mul_assoc (W*(∑ j,F j)/q)]
  exact add_le_add (tail_rate (M:=M) (n:=n) P rp s).le raw

#print axioms grouped_rate
#print axioms high_level
#print axioms unweighted_band
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
