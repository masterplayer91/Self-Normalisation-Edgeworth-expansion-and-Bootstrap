import HD44.WThreshold
import HD44.WPoint
import HD44.WGauss
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Uniform.Cubic (selectSigns select_abs extendI)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T t M κ K b ρ S C sign r δ : ℝ}
variable {W : Weights p C}

theorem envelope_price (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (ok : good P M 1 δ W Y) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (sn : 0 ≤ S) (hs : |sign| ≤ 1) (rq : |r| * q ≤ 1)
    (u : I → Bool) :
    Integrable (gaussEnvelope Y I κ u) ∧
    (∫ x in Uniform.Cubic.orthant I (fun i => TrialPoly.center Y W q t S M sign i + r),
      gaussEnvelope Y I κ u x) ≤
        (gaussCost * thresholdPrice η M T κ)^I.card * joint (table F q) I := by
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small ok.1 mn (show (1:ℝ) ≤ 4 by norm_num)
  have su : ∀ i ∈ I, |selectSigns I u i| = 1 := fun i _ => select_abs I u i
  let y := fun i => TrialPoly.center Y W q t S M sign i + r
  let f := canonicalTilt Y I (selectSigns I u) κ
  obtain ⟨_,h,g⟩ := gauss_weight law.std cl rg.cap su
    (fun x => ∑ i,f x i * extendI I x i) (fun x => by
      obtain ⟨a,c,_⟩ := canonicalTilt_spec mn kp law rg cl io su x
      exact ⟨f x,a,c,rfl⟩) y
  have top := threshold_minor mn ep kp ku law fac loc lo rs pa ok.1 ne io su
    (y := y) (fun i _ => threshold_lower Y W loc.sp sn hs rq M t i)
  refine ⟨h,g.trans ?_⟩
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left top (pow_nonneg gaussCost_pos.le _)

end HD44.Six.Counts.SparseRank.Tiles
