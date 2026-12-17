import HD44.RLevelFaceLabels
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

theorem influence_nn (ω : Weights p C) (I : Finset (Fin p)) (r : Fin p) :
    0 ≤ influence ω I r := by
  unfold influence
  exact add_nonneg (ω.nn _) (by split <;> norm_num)

theorem charged_columns (ω : Weights p C) (Y : Rows n p) (I : Finset (Fin p)) :
    ∑ r,columnCost Y r * influence ω I r =
      (∑ r,ω.w r * columnCost Y r) + ∑ j ∈ I,columnCost Y j := by
  simp [influence,add_mul,sum_add_distrib,ite_mul,←Finset.sum_filter,
    mul_comm (columnCost Y _)]

/-- Only the active faces incur a local column cost. The remaining charge is the
original deterministic weighted budget, which includes the baseline rate. -/
theorem face_budget (ω : Weights p C) (Y : Rows n p) (ne : I.Nonempty) (M : ℝ) :
    MarkLF.budget Y I (influence ω I) M ≤
      (1+(4+2*M)^2)*(I.card:ℝ)^4 * (HD44.budget n 0 ω Y + ∑ j ∈ I,columnCost Y j) := by
  have c : (1:ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
  have b : (1:ℝ) ≤ (I.card:ℝ)^4 := one_le_pow₀ c
  let X := (∑ r,ω.w r * columnCost Y r) + ∑ j ∈ I,columnCost Y j
  have xn : 0 ≤ X := add_nonneg (sum_nonneg fun r _ => mul_nonneg (ω.nn r) (cc_nn _ _))
    (sum_nonneg fun _ _ => cc_nn _ _)
  have h := mul_le_mul_of_nonneg_right b (mul_nonneg (sq_nonneg (4+2*M)) xn)
  have gn := goal_pos (n:=n) (p:=p)
  rw [MarkLF.budget,charged_columns,price_id,add_assoc (goalRate n p)]
  change _ + _ * X ≤ _ * (goalRate n p + X)
  linarith only [h,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) 4) xn,
    mul_nonneg (mul_nonneg (sq_nonneg (4+2*M))
      (pow_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) 4)) gn.le]

/-- Truncation occurs only in the proof of a local estimate. -/
def activeCoef (I : Finset (Fin p)) (a : Fin p → Term p → ℝ) (j : Fin p) :=
  if j ∈ I then a j else 0

theorem activeCoef_mass (hb : FaceBounds n f I ω B) (bn : 0 ≤ B) (j : Fin p) :
    ∑ i,|activeCoef I (coefficients n f) j i| ≤ B := by
  by_cases hj : j ∈ I
  · simpa only [activeCoef,if_pos hj] using (hb j hj).1
  · simpa [activeCoef,hj] using bn

theorem activeCoef_incidence (hb : FaceBounds n f I ω B) (bn : 0 ≤ B)
    (r j : Fin p) :
    ∑ i,|activeCoef I (coefficients n f) j i| * MarkLF.multiplicity (faceLabels i) r ≤
      B * influence ω I r := by
  by_cases hj : j ∈ I
  · simp only [activeCoef,if_pos hj]
    refine ((hb j hj).2 r).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) bn)
    by_cases eq : r = j
    · simp [eq,hj]
    · simp only [if_neg eq];split <;> norm_num
  · simpa [activeCoef,hj] using mul_nonneg bn (influence_nn ω I r)

theorem activeCoef_contract (a : Fin p → Term p → ℝ) (h : On d I) (u v : ℝ) :
    contract (activeCoef I a) d u v = contract a d u v := by
  funext i
  unfold contract
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ I
  · rw [activeCoef,if_pos hj]
  · simp [h j hj]

theorem activeCoef_faceCoef (a : Fin p → Term p → ℝ) (ht : On θ I) (hd : On d I)
    (n : ℕ) (y : ℝ) :
    MarkLF.faceCoef n (activeCoef I a) θ d y = MarkLF.faceCoef n a θ d y := by
  funext i
  rw [MarkLF.faceCoef,activeCoef_contract a ht,activeCoef_contract a hd]
  rfl

theorem activeCoef_faceWave (Y : Rows n p) (a : Fin p → Term p → ℝ)
    (ht : On θ I) (hd : On d I) (s : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ) :
    faceWave Y (labels p) (activeCoef I a) s θ d y ν = faceWave Y (labels p) a s θ d y ν := by
  rw [←pad_labels,MarkLF.face_chart _ _ _ _ _ _ _ _ faceDegree_le,
    MarkLF.face_chart _ _ _ _ _ _ _ _ faceDegree_le,activeCoef_faceCoef a ht hd]

end HD44.Six.Counts.SparseRank.TrialPoly
