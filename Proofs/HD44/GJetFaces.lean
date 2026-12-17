import HD44.GJetFaceFit
import HD44.GJetPopLevel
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

open OrdinaryWildThreeHalves.AdaptiveSieve (toll all_tolls)

def PopFaces (n : ℕ) [NeZero n] (F : Mat p) (q α A : ℝ) :=
  Faces n (rowsOf F) q α (√(Dsize n p)) (fun _ => 0) (fun _ => le_rfl) (lane4 p) F A ∧
  Faces n (rowsOf F) q α (√(Dsize n p)) (fun _ => 0) (fun _ => le_rfl) (lane6 p) F A

theorem pop_faces_bound (mn : 0 ≤ M) (h : Central n (rowsOf F) q η T α)
    (mom : Sixth (P:Measure (Vec p)) M) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (an : 0 ≤ A) (hc : PopFaces n F q α A) (h1 : 1 ≤ H)
    (hh : (1+M) * (4*(factor η T K A 4/24) + 6*(factor η T K A 6/144)) ≤ H)
    (room : H*A ≤ B/2) :
    JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q α) := by
  apply pop_fixed_bound mn h mom loc.small
  intro I ne hi
  have hj : ∀ _ : Fin p, (0:ℝ) ≤ 0 := fun _ => le_rfl
  have hd : ∑ j,incidenceCost F q A j * 0 ≤ 1 := by simp
  have a := (uniform_bound h ku law fac loc an hj hd hc.1 hi).2
  have b := (uniform_bound h ku law fac loc an hj hd hc.2 hi).2
  simp only [face,sum_const_zero,add_zero,one_mul] at a b
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hh (cover_nn (table_nn F q) an I)).trans
    (cover_scale an ne h1 room))
  unfold fixedPopulation
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a
      (by norm_num : (0:ℝ) ≤ 24)) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b
      (by norm_num : (0:ℝ) ≤ 144)) (by norm_num : (0:ℝ) ≤ 6)))
    (add_nonneg zero_le_one mn)).trans_eq (by ring)

theorem fit_faces_bound (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η α)
    (an : 0 ≤ A) (hw : ∀ j,incidenceCost F q A j ≤ W.w j)
    (hc : FitFaces Y q α W F A) (h1 : 1 ≤ H)
    (h4 : |r| * (factor η T K A 4 * 2 / 24) + factor η T K A 4 * 2 / 8 ≤ H)
    (h6 : factor η T K A 6 * 2 / 144 / 2 ≤ H)
    (room : 2*amplitude M * (H*A) ≤ B/2) :
    JetBound n F q B (budget n 0 W Y) (columnCost Y) (fitJet Y q α r) :=
  fit_fixed_bound mn ep kp ku law loc lo rs design pa (mul_nonneg (zero_le_one.trans h1) an) room
    (fixed_fit_faces (fitted_central mn ep kp ku law loc lo rs design pa)
      ep ku law fac loc an hw hc h1 h4 h6)

end HD44.Six.Counts.SparseRank.Tilt.Jet
