import HD44.PopRetBand
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

theorem retained_gap (law : Laws P M κ K b ρ) (mn : 0 ≤ M) (an : 0 ≤ A) (hn : 0 ≤ H)
    (bp : 0 < b) (ru : ρ < 1) (rs : goalRate n p < budget M A H b ρ)
    (ac : mass n α ≤ A) (en : signal n α)
    (lo : 1 ≤ |t|) (hi : |t| * (√(Dsize n p))^9 ≤ H*(n:ℝ)^2)
    (me : MeasurableSet E)
    (rare : (P:Measure (Vec p)).real Eᶜ ≤ gapConstant b ρ/16)
    (ig : Integrable (fun x => exp (g x)) (P:Measure (Vec p)))
    (gm : Measurable g) (cap : ∀ x ∈ E, |g x| ≤ L) (ln : 0 ≤ L) :
    ((P:Measure (Vec p)).tilted g) E ≠ 0 ∧
    ‖phi (ProbabilityTheory.cond ((P:Measure (Vec p)).tilted g) E) (testPhase n α t)‖ ≤
      exp (-(lossRate b ρ L/8 * min 1 (t^2/n))) := by
  have gp : gapConstant b ρ ≤ 1 := by
    rw [gapConstant,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (max ρ 0)]
  have hp : (P:Measure (Vec p)) E ≠ 0 := by
    rw [measureReal_compl me,measureReal_univ_eq_one] at rare
    intro z
    rw [Measure.real,z,ENNReal.toReal_zero] at rare
    linarith
  refine ⟨fun h => hp (absolutelyContinuous_tilted ig h),?_⟩
  have l := conditioned_loss law mn bp ac en lo (band_payment mn an hn bp ru rs hi)
    me hp rare ig gm cap ln
  have d (x y : ℝ) (h : x/4 * min 1 (t^2/n) ≤ 1-y^2) :
      y ≤ exp (-(x/8 * min 1 (t^2/n))) := by
    linarith only [h,sq_nonneg (y-1),add_one_le_exp (-(x/8 * min 1 (t^2/n)))]
  exact d _ _ l

end Osc.Retain
end HD44.Six
