import HD44.PopRetTilt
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

/-- Integer dilation is applied to the conditioned tilted law. Consequently
only a fixed upper bound on the probability of excluding a row is necessary. -/
theorem conditioned_loss (law : Laws P M κ K b ρ) (mn : 0 ≤ M) (bp : 0 < b)
    (ac : mass n α ≤ H) (en : signal n α)
    (lo : 1 ≤ |t|)
    (payment : ∀ y, (|y| ≤ |t| ∨ |y| ≤ 2*√(n:ℝ)) →
      16*M*H*|y| * widthScale n p ≤ gapConstant b ρ/2)
    (me : MeasurableSet E) (hp : (P:Measure (Vec p)) E ≠ 0)
    (rare : (P:Measure (Vec p)).real Eᶜ ≤ gapConstant b ρ/16)
    (ig : Integrable (fun x => exp (g x)) (P:Measure (Vec p)))
    (gm : Measurable g) (cap : ∀ x ∈ E, |g x| ≤ L) (ln : 0 ≤ L) :
    lossRate b ρ L/4 * min 1 (t^2/n) ≤
      1 - ‖phi (ProbabilityTheory.cond ((P:Measure (Vec p)).tilted g) E)
        (testPhase n α t)‖^2 := by
  let Q := (P:Measure (Vec p))
  let R := ProbabilityTheory.cond (Q.tilted g) E
  haveI : IsProbabilityMeasure (Q.tilted g) := isProbabilityMeasure_tilted ig
  haveI : IsProbabilityMeasure R :=
    cond_isProbabilityMeasure (fun h => hp (absolutelyContinuous_tilted ig h))
  obtain ⟨m,low,up,bill⟩ := choose_multiple lo n
  let y := (m:ℝ)*t
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have high : 1 ≤ y^2/n := by
    have e := pow_le_pow_left₀ (sqrt_nonneg _) low 2
    rw [Real.sq_sqrt np.le,sq_abs] at e
    exact (one_le_div np).mpr e
  have a := gap_trimmed law.mom mn law.gap bp ac en y
  rw [min_eq_left high,mul_one] at a
  have mf (z : ℝ) : Measurable (testPhase n α z) :=
    measurable_const.mul ((poly_meas α).comp clip_meas)
  have k := cut_cost me hp (mf y)
  have tr := tilt_keep_loss me hp ig gm cap ln (mf y)
  have v : gapConstant b ρ/4 ≤ exp (2*L)^2 * (1-‖phi R (testPhase n α y)‖^2) := by
    unfold R Q testPhase at *
    linarith only [a,k,tr,rare,payment y up]
  have l : lossRate b ρ L ≤ 1-‖phi R (testPhase n α y)‖^2 := by
    rw [lossRate,div_le_iff₀ (by positivity)]
    linarith only [v]
  have h := characteristic_deficit_dilation R _ (mf t) m
  rw [show (fun x => (m:ℝ)*testPhase n α t x) = testPhase n α y by
    funext x;unfold testPhase y;ring] at h
  have nn : 0 ≤ 1 - ‖phi R (testPhase n α t)‖^2 := by
    nlinarith [char_le R (testPhase n α t),norm_nonneg (phi R (testPhase n α t))]
  have z := mul_le_mul_of_nonneg_right (l.trans h)
    (show 0 ≤ min 1 (t^2/n) by positivity)
  change _ ≤ 1-‖phi R (testPhase n α t)‖^2
  linarith only [z,mul_le_mul_of_nonneg_right bill nn]

end Osc.Retain
end HD44.Six
