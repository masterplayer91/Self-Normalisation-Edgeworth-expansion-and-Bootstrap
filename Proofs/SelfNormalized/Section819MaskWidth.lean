import SelfNormalized.Section819MaskLog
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

theorem mask_width_sqrt (x:Rows n p) (j:Fin k→Fin p) (R:Table k) (dn:0≤D):
    D*√(total (raw j x-R))≤√(width (1*(1+k)*√D) R j x):=by
  let a:=1*(1+(k:ℝ))*√D
  let y:=total (raw j x-R)
  have yn:0≤y:=total_nn _
  have r:√D≤a:=le_mul_of_one_le_left (sqrt_nonneg _)
    (by rw [one_mul];exact le_add_of_nonneg_right (Nat.cast_nonneg _))
  have f:D^2≤a^4:=by
    simpa only [show (4:ℕ)=2*2 from rfl,pow_mul,sq_sqrt dn] using
      pow_le_pow_left₀ (sqrt_nonneg _) r 4
  have e:(D*√y)^2≤a^4*y:=by
    rw [mul_pow,sq_sqrt yn]
    exact mul_le_mul_of_nonneg_right f yn
  have v:=mul_nonneg (div_nonneg (fourth_nn k a) (Nat.cast_nonneg n)) (block_nn j x)
  have u:0≤16*a^2*energy (av j x):=mul_nonneg (by positivity) (sum_nonneg fun _ _=>sq_nonneg _)
  change D*√y≤√(width a R j x)
  refine le_sqrt_of_sq_le ?_
  unfold width
  have g:=mul_le_mul_of_nonneg_right (show a^4≤2+16*a^4 by nlinarith [sq_nonneg (a^2)]) yn
  exact e.trans (g.trans ((le_add_of_nonneg_left v).trans (le_add_of_nonneg_right u)))

end OrdinaryWildThreeHalves.EvenFit
