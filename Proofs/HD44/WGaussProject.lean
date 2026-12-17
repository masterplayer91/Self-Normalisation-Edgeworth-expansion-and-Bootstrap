import HD44.WGaussBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}

open Matrix
open Uniform.Cubic (On extendI)
open scoped Matrix
open Winner (freq)
variable [NeZero n] [NeZero p] {s t θ : Vec p} {ι ν : Type} [Fintype ι] [Fintype ν]

namespace Gauss

local notation "E" => EuclideanSpace ℝ ι
open scoped RealInnerProductSpace

def project (A : ι → ν → ℝ) (z : (ν → ℝ)) : E :=
  (EuclideanSpace.equiv ι ℝ).symm (fun i => ∑ k, A i k * z k)


theorem project_meas (A : ι → ν → ℝ) : Measurable (project A) := by
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
    (measurable_pi_lambda _ fun i => Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (measurable_pi_apply k))


theorem project_cf (A : ι → ν → ℝ) (t : E) :
    charFun ((stdPi (ν)).map (project A)) t =
      Complex.exp (-((∑ i, ∑ j, t i * t j * (∑ k, A i k * A j k) : ℝ) : ℂ) / 2) := by
  rw [charFun_apply, integral_map (project_meas A).aemeasurable
    (show Continuous (fun x : E => Complex.exp (↑⟪x,t⟫ * Complex.I)) by fun_prop).aestronglyMeasurable]
  let c := fun k => ∑ i, t i * A i k
  have e (z : (ν → ℝ)) : ⟪project A z,t⟫ = ∑ k, c k * z k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [project, RCLike.star_def, star_trivial, ContinuousLinearEquiv.apply_symm_apply,
      dotProduct, Pi.star_apply, c, sum_mul]
    rw [sum_comm (γ:=ν)]
    exact sum_congr rfl fun i _ => by simp [mul_sum, mul_assoc]
  have sqe : (∑ k, c k ^ 2) = ∑ i, ∑ j, t i * t j * (∑ k, A i k * A j k) := by
    simp only [c, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [pi_gauss_cf, sqe]

theorem law {μ : Type} [Fintype μ] (A : Matrix ι ν ℝ) (B : Matrix ι μ ℝ)
    (e : A * Aᵀ = B * Bᵀ) :
    (stdPi ν).map A.mulVec = (stdPi μ).map B.mulVec := by
  have cov (i j : ι) : ∑ k, A i k * A j k = ∑ k, B i k * B j k :=
    congrArg (fun M => M i j) e
  have h : (stdPi ν).map (project A) = (stdPi μ).map (project B) := by
    haveI := isProbabilityMeasure_map (μ:=stdPi ν) (project_meas A).aemeasurable
    haveI := isProbabilityMeasure_map (μ:=stdPi μ) (project_meas B).aemeasurable
    apply Measure.ext_of_charFun
    funext t
    simp only [project_cf, cov]
  let f := EuclideanSpace.equiv ι ℝ
  have r := congrArg (fun a => Measure.map f a) h
  dsimp only at r
  rw [Measure.map_map f.continuous.measurable (project_meas A),
    Measure.map_map f.continuous.measurable (project_meas B)] at r
  exact r

theorem law_mass {μ : Type} [Fintype μ] (A : Matrix ι ν ℝ) (B : Matrix ι μ ℝ)
    (e : A * Aᵀ = B * Bᵀ) {S : Set (ι → ℝ)} (ms : MeasurableSet S) :
    (stdPi ν).real {z | A *ᵥ z ∈ S} = (stdPi μ).real {z | B *ᵥ z ∈ S} := by
  have a : Measurable A.mulVec :=
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have b : Measurable B.mulVec :=
    (Matrix.toLin' B).continuous_of_finiteDimensional.measurable
  rw [measureReal_def,measureReal_def]
  change ((stdPi ν) (A.mulVec ⁻¹' S)).toReal = ((stdPi μ) (B.mulVec ⁻¹' S)).toReal
  rw [← Measure.map_apply a ms,←Measure.map_apply b ms,law A B e]

end Gauss
end HD44.Six.Counts.SparseRank.Tiles
