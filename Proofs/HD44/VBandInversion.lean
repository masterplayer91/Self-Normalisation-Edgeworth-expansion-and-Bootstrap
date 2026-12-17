import HD44.VBand
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (popLinear)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C M K A t : ℝ}
variable {P Q : RowLaw p} {s d z a θ : Vec p} {I : Finset (Fin p)} {D : Set (Rows n p)}
variable {Y : Correction.Faces n p} {F : Fin p → Cubic p}

open Counts.SparseRank (order)
open Uniform.Cubic (On band len prefactor pre_norm pre_meas)
variable {c H L G G' : ℝ}

variable {σ : ℝ} {x : Vec p}

theorem pop_band_weighted (up : UpperBand P n Y a D c H L G') (cp : 0 < c) (hn : 0 ≤ H)
    (gp : L+G+(2*H+2) ≤ G') (my : ∀ j, Measurable (Y j))
    (ine : I.Nonempty) (io : I.card ≤ order n p)
    (ss : ∀ j, |s j| = 1) (ht : On θ I) (til : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (sp : 0 < σ) (su : σ ≤ 1) (tx : 0 ≤ ∑ j,θ j*x j)
    (w : (I → ℝ) → ℂ) (wm : Measurable w) (wb : ∀ v, ‖w v‖ ≤ 1) :
    let f := fun v => w v * inversion P Y a D s θ x I σ v
    IntegrableOn f (band n I c H) ∧
    ‖∫ v in band n I c H, f v‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  have fee (v : I → ℝ) (_ : v ∈ band n I c H) :
      ‖w v * prefactor I θ x σ v‖ ≤ exp (L*((I.card:ℝ)*Dsize n p)) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (wb v)).trans ?_
    exact (pre_norm sp su tx til v).trans (exp_le_exp.mpr (sub_le_self _ (by positivity)))
  simpa only [mul_assoc,inversion] using pop_band_integral up cp hn gp my ine io ss ht til
    _ (wm.mul (pre_meas ..)) fee

theorem pop_band_inversion (up : UpperBand P n Y a D c H L G') (cp : 0 < c) (hn : 0 ≤ H)
    (gp : L+G+(2*H+2) ≤ G') (my : ∀ j, Measurable (Y j))
    (ine : I.Nonempty) (io : I.card ≤ order n p)
    (ss : ∀ j, |s j| = 1) (ht : On θ I) (til : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (sp : 0 < σ) (su : σ ≤ 1) (tx : 0 ≤ ∑ j,θ j*x j) :
    let f := inversion P Y a D s θ x I σ
    IntegrableOn f (band n I c H) ∧
    ‖∫ v in band n I c H, f v‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  simpa only [one_mul] using pop_band_weighted up cp hn gp my ine io ss ht til sp su tx
    (fun _ => 1) measurable_const (fun _ => by simp)


end HD44.Six.Osc.Retain
