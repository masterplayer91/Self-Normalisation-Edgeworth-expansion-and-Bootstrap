import HD44.RScorePoint
import HD44.RInterMass
import HD44.RMomentSum
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Winner (dot freq likelihood translated_mass)
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)}
variable {l t q η T α M κ K c b B C A H : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V}
variable {θ : V → Directions m} {z : Space m} {S : Set (Vec m)}

variable [NeZero m]

theorem mass_control (ms : MeasurableSet S) (sm : ContDiffAt ℝ ∞ θ x) (hz : θ x=0)
    (cp : 0 < c) (cq : c ≤ q) (kp : 1 ≤ k) (bn : 0 ≤ B) (ln : 0 ≤ l)
    (base : exp (-(l*k)*(1+q^2)) ≤ (freq m).real S)
    (len : vs.length≤6) (cost : rowsSmall θ x vs (B*k/q^2)) :
    |jet vs (fun y => mass S (θ y)) x| ≤ (ctrl c B * majorPrice c B l)^k * (freq m).real S := by
  rw [mass_jet ms sm hz vs,←Real.norm_eq_abs]
  obtain ⟨hi,mg⟩ := major_bound ms cp cq kp bn ln base len cost
  have am : 0 ≤ B*k/q^2 := by positivity
  have bm := zero_le_one.trans (ctrl_one c bn)
  refine (norm_integral_le_of_norm_le (hi.const_mul (ctrl c B ^ k)) ?_).trans ?_
  · filter_upwards with z
    have mn : 0 ≤ mask S z := by by_cases h : z.2.2 ∈ S <;> simp [mask,h]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg mn,mul_left_comm (ctrl c B ^ k)]
    exact mul_le_mul_of_nonneg_left ((exp_bound sm hz cost len am z).trans
      (mul_le_mul_of_nonneg_right (absorb cp cq kp bn) (zero_le_one.trans (unit_major θ x vs z)))) mn
  · rw [integral_const_mul,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left mg (pow_nonneg bm _)

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
