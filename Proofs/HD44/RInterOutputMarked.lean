import HD44.RInterOutput
import HD44.RLevelFaceHorizontal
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

theorem marked_output_cost (loc : Location n p q T) (hJ : J (j,j) ≤ 4)
    (hr : |level Y q t x₀| ≤ C*q)
    (hl : 1/2 ≤ scatterAt Y x₀ j j / (n:ℝ)) (hu : scatterAt Y x₀ j j / (n:ℝ) ≤ 2)
    (k : ℕ) (hk : k ≤ 3) :
    let d := frame q J nn
    let y := (x₀,level Y q t x₀)
    Dsize n p * markedHorizontal d y k (output Y q t j x₀) ≤ (5 * outputPrice C T) * q := by
  let d := frame q J nn
  let y := (x₀,level Y q t x₀)
  let F := output Y q t j x₀
  have hp : 0 < gram (trim Y) j j / (n:ℝ) + 34 / Dsize n p * y.1 (j,j) := by
    rw [←fitted_affine]
    exact (by norm_num : (0:ℝ) < 1/2).trans_le hl
  have hz (i : Coord p) (h : i ≠ (j,j)) :
      along (d.axis (some i)) F =ᶠ[𝓝 y] fun _ => 0 := by
    unfold F
    rw [output_eq_difference]
    simpa [d,frame,basisVec,h] using output_near hp (d.axis (some i))
  have bound : markedHorizontal d y k F ≤ 5 * horizontal d y k F := by
    rw [markedHorizontal,horizontal,mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h : i = (j,j)
    · subst i
      have m := mul_le_mul hJ (d.off y k true (along (d.axis (some (j,j))) F))
        (d.pos y _ _ _) (by norm_num)
      rw [show d.fee true (some (j,j)) = J (j,j) from rfl]
      linarith only [m]
    · rw [d.congr y _ _ (hz _ h),d.congr y _ _ (hz _ h),d.zero_cost,d.zero_cost]
      simp
  have dp : 0 ≤ Dsize n p := zero_le_one.trans size_lb
  refine (mul_le_mul_of_nonneg_left bound dp).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (output_cost (nn:=nn) loc hJ hr hl hu k hk).2 (by norm_num)

end HD44.Six.Counts.SparseRank.TrialPoly
