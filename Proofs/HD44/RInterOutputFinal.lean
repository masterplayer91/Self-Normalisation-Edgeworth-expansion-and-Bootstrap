import HD44.RInterOutputGeometry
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

variable {y : Spec p} {J : Coord p → ℝ} {nn : ∀ i, 0 ≤ J i}

theorem output_center_prices (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ wt Y)
    (raw : RawCenterPrices Y q t B) :
    CenterPrices Y q t B (fittedOutputPrice η T) := by
  let d := frame (ι:=Coord p) q 0 (fun _ => le_rfl)
  let y := ((0 : Arr p),level Y q t 0)
  intro j k hk
  obtain ⟨hr,hl,hu⟩ := fitted_center_window mn ep kp ku law loc lo rs pa ok j
  have co := output_cost (J:=0) (nn:=fun _ => le_rfl) loc
    (show (0:ℝ) ≤ 4 by norm_num) hr hl hu k (by omega)
  have dp : 0 ≤ Dsize n p := zero_le_one.trans size_lb
  have mono : horizontal d y k (rawRank Y) ≤ horizontal d y 2 (rawRank Y) :=
    sum_le_sum fun u _ => d.increase y hk true (along (d.axis (some u)) (rawRank Y))
  exact ⟨(d.increase y (Nat.succ_le_succ hk) true _).trans raw.1,
    (mul_le_mul_of_nonneg_left mono dp).trans raw.2,co⟩

theorem output_center_budget (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ wt Y)
    (bn : 0 ≤ B) (raw : RawCenterPrices Y q t B) :
    ∀ j, ∀ k : ℕ,1 ≤ k → k ≤ 3 →
      √(Dsize n p) * horizontalBudget Y q t η T j 0 k ≤ fittedCenterPrice η T B :=
  center_uniform loc ep bn (fittedOutputPrice_nn η loc.Ap)
    (output_center_prices mn ep kp ku law loc lo rs pa ok raw)

theorem output_fourth_budget (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K) (pa : padded η t)
    (ok : good P M 1 δ wt Y) (raw : RawFourthPrices Y q t M wt B) :
    ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∀ v ∈ unitSeg, ∀ l : Fin p,∀ a : ℝ,∀ ha : 0 ≤ a,
      a * (wt.w l + if l=j then 1 else 0) ≤ 1 →
      q * budgetAt Y q t η T j (v • direction Y ξ) 4 (marking covar l a)
        (marking_nn covar l ha) ≤ fittedFourthPrice η T B := by
  intro ξ hw hz j v hv l a ha ha'
  have cr := raw ξ hw hz j v hv l a ha ha'
  obtain ⟨hr,hl,hu⟩ := fitted_curve_window mn ep kp ku law loc lo rs rl pa ok hw hz hv j
  have co := (output_cost (nn:=marking_nn covar l ha) loc (marking_diagonal ha ha')
    hr hl hu 3 le_rfl).1
  exact fourth_uniform loc.sp ep (zero_lt_one.trans_le loc.Ap) 4 j _ _ cr co

end HD44.Six.Counts.SparseRank.TrialPoly
