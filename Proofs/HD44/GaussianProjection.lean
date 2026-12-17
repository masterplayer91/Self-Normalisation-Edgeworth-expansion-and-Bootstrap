import HD44.SelectedBlocks
import HD44.LocalCore
import Mathlib.Analysis.InnerProductSpace.PiL2
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

section
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
open scoped RealInnerProductSpace

def project (A : ι → Fin n → ℝ) (z : Vec n) : E :=
  (EuclideanSpace.equiv ι ℝ).symm (fun i => ∑ k, A i k * z k)

omit [NeZero n] in
theorem project_meas (A : ι → Fin n → ℝ) : Measurable (project A) := by
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
    (measurable_pi_lambda _ fun i => Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (measurable_pi_apply k))

omit [NeZero n] in
theorem project_cf (A : ι → Fin n → ℝ) (t : E) :
    charFun ((stdPi (Fin n)).map (project A)) t =
      Complex.exp (-((∑ i, ∑ j, t i * t j * (∑ k, A i k * A j k) : ℝ) : ℂ) / 2) := by
  rw [charFun_apply, integral_map (project_meas A).aemeasurable
    (show Continuous (fun x : E => Complex.exp (↑⟪x,t⟫ * Complex.I)) by fun_prop).aestronglyMeasurable]
  let c := fun k => ∑ i, t i * A i k
  have e (z : Vec n) : ⟪project A z,t⟫ = ∑ k, c k * z k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [project, RCLike.star_def, star_trivial, ContinuousLinearEquiv.apply_symm_apply,
      dotProduct, Pi.star_apply, c, sum_mul]
    rw [sum_comm (γ:=Fin n)]
    exact sum_congr rfl fun i _ => by simp [mul_sum, mul_assoc]
  have sqe : (∑ k, c k ^ 2) = ∑ i, ∑ j, t i * t j * (∑ k, A i k * A j k) := by
    simp only [c, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [pi_gauss_cf, sqe]

omit [NeZero p] [NeZero n] in
theorem same_block_law (A : ι → Fin n → ℝ) (B : ι → Fin p → ℝ)
    (cov : ∀ i j, ∑ k, A i k * A j k = ∑ k, B i k * B j k) :
    (stdPi (Fin n)).map (project A) = (stdPi (Fin p)).map (project B) := by
  haveI := isProbabilityMeasure_map (μ:=stdPi (Fin n)) (project_meas A).aemeasurable
  haveI := isProbabilityMeasure_map (μ:=stdPi (Fin p)) (project_meas B).aemeasurable
  apply Measure.ext_of_charFun
  funext t
  simp only [project_cf, cov]

end

end SparseRank
end Counts
end HD44.Six
