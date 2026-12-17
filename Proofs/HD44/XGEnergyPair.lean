import HD44.XGSigmaDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Tiles.Gauss (cov_energy)
def variance (F : Mat p) (I : Finset (Fin p)) (s θ : Vec p) (v : I → ℝ) : ℂ :=
  ∑ l, amp I s θ v (rowsOf F l)^2

theorem amp_repr (F : Mat p) (I : Finset (Fin p)) (s θ : Vec p) (v : I → ℝ) (l : Fin p) :
    amp I s θ v (rowsOf F l) =
      Uniform.Cubic.pair ((signedMap F I s)ᵀ.mulVec (fun j : I => θ j) l) ((signedMap F I s)ᵀ.mulVec v l) := by
  simp only [amp,Uniform.Cubic.pair,mulVec,dotProduct,transpose_apply,signedMap,of_apply,rowsOf,
    Complex.ofReal_sum,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by push_cast; ring

theorem covariance_pair (fac : Factor P F) (ht : On θ I)
    (th : Through P I s θ (extendI I x)) (v : I → ℝ) :
    ((signedMap F I s)ᵀ *ᵥ v) ⬝ᵥ ((signedMap F I s)ᵀ *ᵥ fun j : I => θ j) = v ⬝ᵥ x := by
  rw [mulVec_transpose,←dotProduct_mulVec,mulVec_mulVec,cov_through fac ht th]

theorem variance_eq (fac : Factor P F) (ht : On θ I)
    (th : Through P I s θ (extendI I x)) (v : I → ℝ) :
    Pop.variance F I s θ v = Uniform.Cubic.pair
      ((∑ i,θ i * extendI I x i) - quadratic P (signDir s (extendI I v)))
      (2 * ∑ j : I,v j*x j) := by
  rw [cov_energy ht,←covariance_pair fac ht th, freq_quad fac]
  have vx := covariance_pair fac ht th v
  unfold dotProduct at vx
  rw [←vx]
  simp only [dotProduct,Pop.variance,amp_repr,Uniform.Cubic.pair,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_ofNat,mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [mulVec,transpose_apply,dotProduct,add_sq,mul_pow,Complex.I_sq,Complex.ofReal_pow]
  ring

theorem quad_scale (fac : Factor P F) (s : Vec p) (v : I → ℝ) (r : ℝ) :
    quadratic P (signDir s (extendI I (r • v))) = r^2*quadratic P (signDir s (extendI I v)) := by
  rw [freq_quad fac,freq_quad fac,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [←mul_pow,mul_sum]
  exact congrArg (· ^ 2) (sum_congr rfl fun j _ => by simp only [Pi.smul_apply,smul_eq_mul];ring)

theorem energy_scale (L : (I → ℝ) →L[ℝ] Vec p) (x : I → ℝ) (r : ℝ) :
    (∑ i,L (r • x) i * extendI I (r • x) i) = r^2 * (∑ i,L x i * extendI I x i) := by
  rw [map_smul,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ I <;> simp [extendI,hj]; ring

end HD44.Six.Counts.SparseRank.Pop
