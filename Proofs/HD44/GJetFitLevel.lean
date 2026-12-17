import HD44.GJetDual
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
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
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}
variable {W : Weights p C} {H r : ℝ} {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}

/-- The only derivative estimates needed for the fitted size estimate.
These involve Gaussian functions before solving for the quantile. -/
def FixedFit (Y : Rows n p) (q α r η T : ℝ) (W : Weights p C) (F : Mat p) (A : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ J : Fin p → ℝ, ∀ hJ : ∀ j,0 ≤ J j, Dual W I J →
      |r| * (atLevel n (trim Y) q α η T (mu n p) J hJ (lane4 p) (direct (trim Y) I)/24) +
        atLevel n (trim Y) q α η T (mu n p) J hJ (lane22 p) (directDiag (trim Y) I)/8 ≤
        cover (table F q) A I ∧
      (atLevel n (trim Y) q α η T (mu n p) J hJ (lane6 p) (direct (trim Y) I)/144)/2 ≤
        cover (table F q) A I

theorem fixed_fit_mass (h : Central n (trim Y) q η T α) (hc : FixedFit Y q α r η T W F A) :
    FitMass Y q α r W F A := by
  intro I ne hi
  constructor
  · apply controlled_of_dual dual_single
    intro J hj hu
    refine le_trans ?_ (hc I ne hi J hj hu).1
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (bound4 h hi (mu n p) hj) (abs_nonneg r))
      (bound22 h hi (mu n p) hj))
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [fit4,sub_div,mul_div_assoc]
    have pp : 0 ≤ price J t := add_nonneg zero_le_one (sum_nonneg fun _ _ => hj _)
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) pp).trans_eq ?_
    rw [abs_mul]
    ring
  · apply controlled_of_dual dual_paired
    intro J hj hu
    refine le_trans ?_ (hc I ne hi J hj hu).2
    refine le_trans ?_ (div_le_div_of_nonneg_right (bound33 h hi (mu n p) hj) (by norm_num))
    rw [Finset.sum_div]
    apply sum_le_sum
    intro t _
    simp [fit6,abs_div,abs_mul]
    exact le_of_eq (by ring)

theorem fit_fixed_bound (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η α) (an : 0 ≤ A)
    (room : 2*amplitude M * A ≤ B/2) (ma : FixedFit Y q α r η T W F A) :
    JetBound n F q B (budget n 0 W Y) (columnCost Y) (fitJet Y q α r) :=
  fit_jet_bound mn ep kp ku law loc lo rs design pa an room
    (fixed_fit_mass (fitted_central mn ep kp ku law loc lo rs design pa) ma)

end HD44.Six.Counts.SparseRank.Tilt.Jet
