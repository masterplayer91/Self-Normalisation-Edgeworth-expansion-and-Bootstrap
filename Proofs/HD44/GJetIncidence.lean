import HD44.GJetFitted
import HD44.GJetPopulation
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


variable {W : Weights p C} {H : ℝ}
variable {ι : Type} [Fintype ι] {c : ι → ℝ} {τ : ι → Term p}

/-- Incidence counts only the labels charged by the empirical square estimate.
Purely local directions may charge all the labels in I. -/
def influence (W : Weights p C) (I : Finset (Fin p)) (j : Fin p) :=
  W.w j + if j ∈ I then 1 else 0

def ControlledTensor (W : Weights p C) (I : Finset (Fin p)) (H : ℝ)
    (c : ι → ℝ) (τ : ι → Term p) :=
  (∑ t,|c t|) ≤ H ∧ ∀ j, ∑ t,|c t| * allocate (τ t) j ≤ H * influence W I j

def rad (W : Weights p C) (Y : Rows n p) (I : Finset (Fin p)) :=
  √(budget n 0 W Y) + ∑ j ∈ I,√(columnCost Y j)

theorem rad_nn (W : Weights p C) (Y : Rows n p) (I : Finset (Fin p)) :
    0 ≤ rad W Y I :=
  add_nonneg (sqrt_nonneg _) (sum_nonneg fun _ _ => sqrt_nonneg _)

theorem influence_le (W : Weights p C) (Y : Rows n p) (I : Finset (Fin p)) :
    (∑ j,influence W I j * columnCost Y j) ≤ rad W Y I ^ 2 := by
  have g : ∑ j,(if j ∈ I then (1:ℝ) else 0)*columnCost Y j = ∑ j ∈ I,columnCost Y j := by
    simp [ite_mul,←Finset.sum_filter]
  have s := sum_nonneg (s:=I) fun j _ => sqrt_nonneg (columnCost Y j)
  have q : ∑ j ∈ I,columnCost Y j ≤ (∑ j ∈ I,√(columnCost Y j)) ^ 2 := by
    rw [sq,mul_sum]
    apply sum_le_sum
    intro j hj
    have b := single_le_sum (f:=fun j => √(columnCost Y j)) (fun _ _ => sqrt_nonneg _) hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b (sqrt_nonneg _))
    rw [←sq,Real.sq_sqrt (cc_nn _ _)]
  simp only [influence,add_mul,sum_add_distrib,g,rad,add_sq,
    Real.sq_sqrt (budget_pos (n:=n) (K:=0) le_rfl W Y).le]
  have e := price_id W Y
  linarith only [e,q,goal_pos (n:=n) (p:=p),mul_nonneg (Real.sqrt_nonneg (budget n 0 W Y)) s]

theorem weighted_mixed (ct : ControlledTensor W I H c τ) (en : Energy Y) :
    ∑ t, |c t| * value Y (τ t)^2 ≤ 8*H*rad W Y I^2 := by
  have hn : 0 ≤ H := (sum_nonneg fun t _ => abs_nonneg _).trans ct.1
  calc
    _ ≤ ∑ t,|c t| * (8*∑ j,allocate (τ t) j * columnCost Y j) := by
      apply sum_le_sum
      intro t _
      rw [allocate_sum]
      exact mul_le_mul_of_nonneg_left (mixed_sq en (τ t)) (abs_nonneg _)
    _ = 8*∑ j,(∑ t,|c t| * allocate (τ t) j)*columnCost Y j := by
      simp only [mul_sum,sum_mul,←mul_assoc,mul_comm (|c _|) (8:ℝ)]
      rw [sum_comm]
    _ ≤ 8*∑ j,(H*influence W I j)*columnCost Y j :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (ct.2 j) (cc_nn _ _)) (by norm_num)
    _ ≤ _ := by
      simp only [mul_assoc,←mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (influence_le W Y I) hn) (by norm_num)

theorem sharp_tensor (ct : ControlledTensor W I H c τ) (en : Energy Y) :
    |∑ t,c t * value Y (τ t)| ≤ 3*H*rad W Y I := by
  have hn : 0 ≤ H := (sum_nonneg fun t _ => abs_nonneg _).trans ct.1
  have u := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r:=fun t => c t * value Y (τ t))
    (f:=fun t => |c t|) (g:=fun t => |c t| * value Y (τ t)^2)
    (fun t _ => abs_nonneg _) (fun t _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun t _ => by rw [mul_pow,←mul_assoc,←sq,sq_abs])
  have b := u.trans (mul_le_mul ct.1 (weighted_mixed ct en)
     (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) hn)
  have rp := rad_nn W Y I
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [b,sq_nonneg (H*rad W Y I)]

end HD44.Six.Counts.SparseRank.Tilt.Jet
