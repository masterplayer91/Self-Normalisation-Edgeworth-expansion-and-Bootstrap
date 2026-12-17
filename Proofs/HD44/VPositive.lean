import HD44.UTensors
import HD44.VCommon
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {η M κ K b ρ : ℝ}

open TrialPoly (levelFloor level_pos location_lower chart_lower)

theorem observed_positive {A R : ℝ} (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ)
    (ku : 0 < K) :
    let T := locationCost η K
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ k : ℕ, k ≤ order n p → ∀ j : Fin p,
          A*R^3 / √(Dsize n p) + 2*blurWidth n p k q ≤ movingFace P n q a j 0 := by
  let T := locationCost η K
  let D := Tilt.Jet.Score.price η T κ
  let Z := relativeWindow η M K T κ D (stepSize η)
  have zp : 0 < Z := relativeWindow_pos mn ep kp K T D (stepSize η)
  have lp := level_pos (one_location ep K)
  obtain ⟨τ,tp,width⟩ := Uniform.Cubic.width_small_uniform
    (show 0 < levelFloor T/8 by exact div_pos lp (by norm_num)) T
  refine ⟨min Z (min τ (exp ((A*R^3/(levelFloor T/4))^2)^2)⁻¹),
    lt_min zp (lt_min tp (by positivity)),?_⟩
  intro n p hn hp rate rs P law a ac q loc _ pos k ko j
  obtain ⟨rr,rw',rt⟩ := (by simpa only [lt_min_iff] using rate :
    goalRate n p < Z ∧ goalRate n p < τ ∧ goalRate n p < (exp ((A*R^3/(levelFloor T/4))^2)^2)⁻¹)
  obtain ⟨_,tiny,room⟩ := window_bills mn ep (step_pos ep) rr
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have rel := chart_derivatives mn ep kp ku law loc pos tiny rs pa le_rfl
  have cost := cost_of_relative mn ep kp ku law loc pos tiny rs ac
    (Tilt.Jet.Score.price_one kp η T) rel
  obtain ⟨D₀,e,_,h⟩ := origin_chart mn ep kp ku law loc pos tiny rs ac cost room
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have cl : withinChart P n M (gram D₀) := by rw [←e];exact close_zero mn law.mom reg.small
  have half : 1/2 ≤ √(gram D₀ j j) / √(n:ℝ) := by
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    apply (le_div_iff₀ (by positivity)).mpr
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt np.le]
    linarith only [chart_lower law.std reg cl j,np]
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have dec : A*R^3 / √(Dsize n p) ≤ levelFloor T/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm (levelFloor T/4)]
    exact (div_le_iff₀ (div_pos (level_pos loc.Ap) (by norm_num))).mp
      (Real.le_sqrt_of_sq_le (Osc.size_of_rate rt))
  rw [movingFace,e,level_gram]
  refine le_trans ?_ (mul_le_mul half h.interior.le loc.sp.le (by positivity))
  linarith only [dec,width n p rw' q loc k ko,location_lower loc]

end HD44.Six.Counts.SparseRank
