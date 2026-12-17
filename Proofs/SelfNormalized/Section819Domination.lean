import SelfNormalized.Section819Switch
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

/-- The shift needs to be large either at the observation itself or at
one of the two ends of the fixed Gaussian probability band. -/
def dominatesRank [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (c a d:ℝ):Set (Rows n p):=
  {x|let m:=maximum .absolute x
     (∃t:ℝ,0<t ∧ |curve A t-a|≤d ∧ d/2 ≤ |gramRank P A c x t-curve A t|) ∨
     (0<m ∧ |curve A m-a|≤d ∧ |curve A m-a| < 2* |gramRank P A c x m-curve A m|)}

theorem radius_comparison (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃N:ℝ,1≤N ∧ ∀(p:ℕ)[NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ) {M κ:ℝ},
    dataClass P M κ U →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s,curve A s∈Icc η (1-η) → ∀t,|curve A t-curve A s|≤η/2 →
    rootDim p * |t-s| ≤ N * |curve A t-curve A s|:=by
  obtain ⟨C,cp,inv⟩:=TwoSided.inverse up (half_pos ep) (by linarith)
  refine ⟨C+1,by linarith,?_⟩
  intro p _ P A M κ data fac s sc t tc
  have sl:curve A s∈Icc (η/2) (1-η/2):=by
    constructor <;> linarith only [sc.1,sc.2,ep]
  have tl:curve A t∈Icc (η/2) (1-η/2):=by
    constructor <;> linarith only [sc.1,sc.2,ep,(abs_le.mp tc).1,(abs_le.mp tc).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (curve_mono A h))]
    exact inv p P A data fac h sl tl
  · rw [abs_sub_comm,abs_sub_comm (curve A t),abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (curve_mono A h))]
    exact inv p P A data fac h tl sl

/-- The crossing is impossible if the correction is below half of the
Gaussian rank distance and the approximation error uses the other half. -/
theorem correction_needed [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {A:Matrix (Fin p) (Fin p) ℝ} {a s N:ℝ} (np:0<N) (x:Rows n p)
    (below:|curve A t-a|≤|wildCDF ν t x-curve A t|)
    (dist:rootDim p * |t-s|≤N* |curve A t-a|)
    (err:2*N* |wildCDF ν t x-gramRank P A c x t|<rootDim p* |t-s|):
    |curve A t-a| < 2* |gramRank P A c x t-curve A t|:=by
  have small:2* |wildCDF ν t x-gramRank P A c x t|< |curve A t-a|:=by
    apply lt_of_mul_lt_mul_left _ np.le
    rw [←mul_assoc,mul_comm N]
    exact err.trans_le dist
  have u:=below.trans (abs_sub_le _ (gramRank P A c x t) _)
  linarith only [small,u]

end OrdinaryWildThreeHalves.EvenFit
