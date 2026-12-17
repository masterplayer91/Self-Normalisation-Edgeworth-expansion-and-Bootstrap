import HD44.GJetIncidence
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


variable {W : Weights p C} {H r : ℝ}
variable {ι : Type} [Fintype ι] {c : ι → ℝ} {τ : ι → Term p}

theorem capped_tensor (ct : ControlledTensor W I H c τ)
    (mn : 0 ≤ M) (reg : Regime n p M κ)
    (design : Mill.design P M Y) (en : Energy Y) :
    |∑ t,c t * value Y (τ t)| ≤ min 1 (rad W Y I) * (amplitude M * H) := by
  have an : 3 ≤ amplitude M := by unfold amplitude;linarith
  have hn : 0 ≤ H := (sum_nonneg fun t _ => abs_nonneg _).trans ct.1
  rw [min_mul_of_nonneg _ _ (show 0 ≤ amplitude M * H from
    mul_nonneg (by linarith) hn),one_mul]
  apply le_min
  · refine (abs_sum_le_sum_abs ..).trans ?_
    rw [mul_comm (amplitude M)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ct.1 (show 0 ≤ amplitude M by linarith))
    rw [sum_mul]
    apply sum_le_sum
    intro t _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (amplitude_bound mn reg design en _) (abs_nonneg _)
  · refine (sharp_tensor ct en).trans ?_
    have a := mul_le_mul_of_nonneg_right an (mul_nonneg hn (rad_nn W Y I))
    linarith only [a]

def FitMass (Y : Rows n p) (q α r : ℝ) (W : Weights p C) (F : Mat p) (A : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ControlledTensor W I (cover (table F q) A I) (fit4 Y q α r I) single4 ∧
    ControlledTensor W I (cover (table F q) A I) (fit6 Y q α I) paired6

theorem fit_local (mn : 0 ≤ M) (reg : Regime n p M κ)
    (design : Mill.design P M Y) (en : Energy Y) (h : Central n (trim Y) q η T α)
    (hi : I.card ≤ order n p)
    (u : ControlledTensor W I H (fit4 Y q α r I) single4)
    (v : ControlledTensor W I H (fit6 Y q α I) paired6) :
    |fitJet Y q α r I| ≤ min 1 (rad W Y I) * (2*amplitude M*H) := by
  rw [fit_tensor h hi r]
  refine (abs_add_le ..).trans ((add_le_add (capped_tensor u mn reg design en)
    (capped_tensor v mn reg design en)).trans_eq ?_)
  ring

theorem fit_jet_bound (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η α) (an : 0 ≤ A)
    (room : 2*amplitude M * A ≤ B/2) (ma : FitMass Y q α r W F A) :
    JetBound n F q B (budget n 0 W Y) (columnCost Y) (fitJet Y q α r) := by
  intro I ne hi
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have en := from_design law.std mn design reg.small (reg.cap.trans (by norm_num))
  have h := fitted_central mn ep kp ku law loc lo rs design pa
  obtain ⟨a,b⟩ := ma I ne hi
  refine (fit_local mn reg design en h hi a b).trans
    (mul_le_mul_of_nonneg_left ?_ (le_min zero_le_one (rad_nn _ _ _)))
  have ap : 1 ≤ 2*amplitude M := by unfold amplitude;linarith
  unfold cover
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (joint_nn (table_nn _ _) _)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ap) an) room I.card)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ ap ne.card_pos.ne') (pow_nonneg an _)

end HD44.Six.Counts.SparseRank.Tilt.Jet
