import HD44.RLevelFaceCost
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

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A}

/-- The covariance-slot convention uses four labels [j,l,j,l].
The actual two-endpoint multiplicity costs no more than this convention. -/
theorem multiplicity_toll {a : ℝ} (ha : 0 ≤ a) (r : Fin p) (u : Fin k → Coord p) :
    a * MarkLF.multiplicity u r ≤ toll (marking covar r a) u := by
  unfold toll MarkLF.multiplicity
  rw [mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  apply sum_le_sum
  intro i _
  unfold marking
  apply mul_le_mul_of_nonneg_left _ ha
  simp only [covar,Slot.lab,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
  split_ifs <;> norm_num

/-- One marked derivative estimate supplies both total mass and the
incidence constraints, including when a deterministic weight is zero. -/
theorem marked_coef_bound
    (h : ∀ j r : Fin p,∀ a : ℝ,0 ≤ a → a * (wt.w r + if r = j then 1 else 0) ≤ 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        √(Dsize n p) * (∑ u : Fin k → Coord p,
          toll (marking covar r a) u * |entryD (f j) 0 k u|) ≤ B) :
    CoefBound n f B ∧ IncidenceBound n f wt B := by
  have h0 : CoefBound n f B := by
    intro j k hk hu
    simpa [toll,marking] using h j j 0 le_rfl (by simp) k hk hu
  refine ⟨h0,?_⟩
  intro j r k hk hu
  have bn : 0 ≤ B := (show 0 ≤ √(Dsize n p) *
    (∑ u : Fin k → Coord p,|entryD (f j) 0 k u|) by positivity).trans (h0 j k hk hu)
  refine dual_scalar (add_nonneg (wt.nn r) (by split <;> norm_num)) bn ?_
  intro a ha ar
  refine le_trans ?_ (h j r a ha ar k hk hu)
  rw [mul_left_comm,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply sum_le_sum
  intro u _
  rw [mul_left_comm,mul_comm (|_|)]
  exact mul_le_mul_of_nonneg_right (multiplicity_toll ha r u) (abs_nonneg _)

theorem marked_center_coef (ctrl : Tilt.Central n (trim Y) q η T t)
    (loc : Location n p q T) (cn : 0 ≤ C) (hn : 0 ≤ H)
    (bd : MarkedCenterPrices Y q t wt C H) :
    CoefBound n (chart Y q t) (maxAllowance (Winner.inverseCost η T) C H T) ∧
    IncidenceBound n (chart Y q t) wt (maxAllowance (Winner.inverseCost η T) C H T) := by
  have eq : scatterAt Y 0 = gram (trim Y) := by funext i l; simp [scatterAt]
  apply marked_coef_bound
  intro j r a ha ar k hk hu
  obtain _|k := k
  · omega
  have hs : k ≤ 2 := by omega
  refine (marked_cost (marking_nn covar r ha) eq ctrl loc cn hn j k
    (bd j r a ha ar k hs)).trans ?_
  unfold maxAllowance
  interval_cases k
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

theorem marked_center_faces (ctrl : Tilt.Central n (trim Y) q η T t)
    (loc : Location n p q T) (cn : 0 ≤ C) (hn : 0 ≤ H)
    (bd : MarkedCenterPrices Y q t wt C H) (I : Finset (Fin p)) :
    FaceBounds n (chart Y q t) I wt (maxAllowance (Winner.inverseCost η T) C H T) := by
  obtain ⟨m,i⟩ := marked_center_coef ctrl loc cn hn bd
  exact face_bounds m i I

end HD44.Six.Counts.SparseRank.TrialPoly
