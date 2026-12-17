import HD44.TrialPolyBound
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

/-- The center only requires unmarked fixed-level derivatives through degree three. -/
theorem budget_coef (ctrl : Tilt.Central n (trim Y) q η T t)
    (bd : ∀ j, ∀ k : ℕ,1 ≤ k → k ≤ 3 →
      √(Dsize n p) * budgetAt Y q t η T j 0 k 0 (fun _ => le_rfl) ≤ B) :
    CoefBound n (chart Y q t) B := by
  intro j k hk hu
  have eq : scatterAt Y 0 = gram (trim Y) := by funext i l; simp [scatterAt]
  have h := budget_bound eq ctrl j hk 0 (fun _ => le_rfl)
  exact (mul_le_mul_of_nonneg_left (by simpa [toll] using h) (sqrt_nonneg _)).trans
    (bd j k hk hu)

/-- A marked, fixed-level derivative bound through degree four suffices
for the genuine fitted trial polynomial. No derivative of the inverse
appears among the quantitative input estimates. -/
theorem budget_trial (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (reg : Correction.Regular P M Y)
    (bd : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∀ v ∈ unitSeg, ∀ l : Fin p,∀ a : ℝ,∀ ha : 0 ≤ a,
      a * (wt.w l + if l=j then 1 else 0) ≤ 1 →
      q * budgetAt Y q t η T j (v • direction Y ξ) 4 (marking covar l a)
        (marking_nn covar l ha) ≤ S) :
    TrialSmooth Y wt q t M S (polynomial Y q t) := by
  apply trial_smooth_pointwise mn ep kp ku law loc lo rs pa reg
  intro ξ hw hz j v hv
  have ctrl := curve_central mn ep kp ku law loc lo rs pa reg hw hz hv
  have eq : scatterAt Y (v • direction Y ξ) = gram (interpolate Y ξ v) := by
    funext i l
    rw [scatter_direction,interpolate_gram Y ξ hv]
  apply entry_cost loc.sp
  intro l a ha hu
  have h := budget_bound eq ctrl j (k:=4) (by decide) _ (marking_nn covar l ha)
  exact (mul_le_mul_of_nonneg_left h loc.sp.le).trans (bd ξ hw hz j v hv l a ha hu)

end HD44.Six.Counts.SparseRank.TrialPoly
