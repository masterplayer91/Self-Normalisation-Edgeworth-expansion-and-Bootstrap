import HD44.DiagonalGuard
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
variable {n p : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {l l₀ a b c x y : Vec p}

open Steps
variable [NeZero p] [NeZero n] {q η T α : ℝ} {Y : Rows n p}

def d22 (Y : Rows n p) (q α : ℝ) (i : Fin n) (I : Finset (Fin p)) : ℝ :=
  let v : Params p := (Y i,0)
  let w : Params p := (0,Y i)
  jet [v,v,w,w] (liftDiag Y q α I) 0 / 8

theorem Central.log_tendsto (h : Central n Y q η T α) (i : Fin n) (hi : I.card ≤ order n p) :
    Tendsto (fun k => diagDelta Y q α i k I) atTop (𝓝 (d22 Y q α i I)) := by
  let v : Params p := (Y i,0)
  let w : Params p := (0,Y i)
  let g := fun t => diagNode Y q α i t I
  have eq (s t : ℝ) : liftDiag Y q α I (s • v + t • w) = g (s^2 + t^2) := by
    have e : s • v + t • w = (s • Y i, t • Y i) := by ext <;> simp [v,w]
    rw [e]
    exact congrFun (diagonal_row Y q α i s t) I
  refine (radial_limit (h.diag_smooth hi) v w g eq).congr' ?_
  filter_upwards [h.guard i] with k hk
  simp only [diagDelta,if_pos hk,g]

theorem Central.log_eq (h : Central n Y q η T α) (i : Fin n) :
    logTerm Y q α i = truncateAt n (d22 Y q α i) :=
  activeLimit_spec fun _ hi => h.log_tendsto i hi

def fittedDeriv (Y : Rows n p) (q α r : ℝ) (I : Finset (Fin p)) :=
  let X := trim Y
  r * (∑ i, d4 n q α X (X i) I) +
    (1/2:ℝ) * (∑ i, ∑ j, d33 n q α X (X i) (X j) I) -
    ∑ i, d22 X q α i I

theorem fitted_derivatives (h : Central n (trim Y) q η T α) (r : ℝ)
    (hi : I.card ≤ order n p) : fitJet Y q α r I = fittedDeriv Y q α r I := by
  simp only [fitJet,fitFourth,fitThird,fitLog,h.fourth_eq,h.paired_eq,h.log_eq,truncateAt,
    if_pos hi,fittedDeriv]

theorem log_cancellation (h : Central n Y q η T α) (i : Fin n) :
    tally n (truncateAt n (d22 Y q α i)) = 0 := by
  rw [← h.log_eq]
  exact logTerm_sum Y q α i

end Tilt

end HD44.Six.Counts.SparseRank
