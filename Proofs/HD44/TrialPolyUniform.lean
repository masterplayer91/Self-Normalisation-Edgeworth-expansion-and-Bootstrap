import HD44.TrialPolyMonitor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

/-- Unmarked fixed-level inputs at the fitted center. Every derivative
in each horizontal aggregate contains at least one covariance derivative. -/
def CenterPrices (Y : Rows n p) (q t C H : ℝ) :=
  let d := frame (ι:=Coord p) q 0 (fun _ => le_rfl)
  let y := ((0 : Arr p),level Y q t 0)
  ∀ j : Fin p, ∀ k : ℕ, k ≤ 2 →
    d.cost y (k+1) true (rawRank Y) ≤ C ∧
    Dsize n p * horizontal d y k (rawRank Y) ≤ C*q^2 ∧
    q * d.cost y (k+1) true (output Y q t j 0) ≤ H ∧
    Dsize n p * horizontal d y k (output Y q t j 0) ≤ H*q

def maxAllowance (A C H T : ℝ) :=
  max (allowance A C H T 0) (max (allowance A C H T 1) (allowance A C H T 2))

theorem center_uniform (loc : Location n p q T) (ep : 0 < η)
    (cn : 0 ≤ C) (hn : 0 ≤ H) (bd : CenterPrices Y q t C H)
    (j : Fin p) (k : ℕ) (hk : 1 ≤ k) (ku : k ≤ 3) :
    √(Dsize n p) * horizontalBudget Y q t η T j 0 k ≤
      maxAllowance (Winner.inverseCost η T) C H T := by
  obtain _|k := k
  · omega
  let d := frame (ι:=Coord p) q 0 (fun _ => le_rfl)
  let y := ((0:Arr p),level Y q t 0)
  let R := rawRank Y
  let g := output Y q t j 0
  let A := Winner.inverseCost η T
  have an : 0 ≤ A := (Winner.inv_pos ep (zero_lt_one.trans_le loc.Ap)).le
  have hs : k ≤ 2 := by omega
  obtain ⟨c,hr,hg,ha⟩ := bd j k hs
  have dp : 0 < Dsize n p := zero_lt_one.trans_le size_lb
  have h := first_mono d y k R g an (d.pos y (k+1) true R) c
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans ?_
  refine (scalar_budget an cn hn loc.sp dp loc.up k (horizontal_pos d y k R)
    hg ha hr).trans ?_
  unfold maxAllowance
  interval_cases k
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

theorem center_coefficient (ctrl : Tilt.Central n (trim Y) q η T t)
    (loc : Location n p q T) (ep : 0 < η)
    (cn : 0 ≤ C) (hn : 0 ≤ H) (bd : CenterPrices Y q t C H) :
    CoefBound n (chart Y q t) (maxAllowance (Winner.inverseCost η T) C H T) :=
  horizontal_coef ctrl (center_uniform loc ep cn hn bd)

/-- The marked fourth derivative uses its own scale q and therefore
permits the full derivative aggregates, including vertical derivatives. -/
theorem fourth_uniform (qp : 0 < q) (ep : 0 < η) (tp : 0 < T)
    (k : ℕ) (j : Fin p) (J : Coord p → ℝ) (nn : ∀ i,0 ≤ J i)
    (cr : (frame q J nn).cost (x₀,level Y q t x₀) k true (rawRank Y) ≤ C)
    (cg : q * (frame q J nn).cost (x₀,level Y q t x₀) k true (output Y q t j x₀) ≤ H) :
    q * budgetAt Y q t η T j x₀ k J nn ≤ Frame.loss (Winner.inverseCost η T) C k * H := by
  let d := frame q J nn
  let y := (x₀,level Y q t x₀)
  have ip := (Winner.inv_pos ep tp).le
  have rr := d.pos y k true (rawRank Y)
  have gg := d.pos y k true (output Y q t j x₀)
  have inc := loss_mono ip rr cr k
  have ln := Frame.loss_nn ip (rr.trans cr) k
  unfold budgetAt
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul inc cg (mul_nonneg qp.le gg) ln

end HD44.Six.Counts.SparseRank.TrialPoly
