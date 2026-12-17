import HD44.RInterOutputRoot
import HD44.RInterOutputAxis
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

variable {i : ι} {y : (ι → ℝ) × ℝ} {J : ι → ℝ} {nn : ∀ u, 0 ≤ J u} {a c L : ℝ}

def scalePrice : ℕ → ℝ
  | 0 => 2
  | k+1 => 2 + 5 * (17 * Frame.invMajor 2 (scalePrice k) k)

theorem scalePrice_nn (k : ℕ) : 0 ≤ scalePrice k := by
  induction k with
  | zero => norm_num [scalePrice]
  | succ k ih =>
    have p := Frame.inv_nn (by norm_num : (0:ℝ) ≤ 2) ih k
    rw [scalePrice]; positivity

theorem fitted_half (hl : 1/2 ≤ c + a / L * y.1 i) :
    1/2 ≤ fittedScale i c a L y :=
  Real.le_sqrt_of_sq_le ((by norm_num : ((1:ℝ)/2)^2 ≤ 1/2).trans hl)

theorem fitted_inv (hl : 1/2 ≤ c + a / L * y.1 i) :
    |(fittedScale i c a L y)⁻¹| ≤ 2 := by
  have hp := (by norm_num : (0:ℝ) < 1/2).trans_le (fitted_half hl)
  rw [abs_of_pos (inv_pos.mpr hp), inv_le_iff_one_le_mul₀ hp]
  linarith [fitted_half hl]

theorem fitted_cost (hJ : J i ≤ 4) (q : ℝ) (nn : ∀ u, 0 ≤ J u)
    (hL : 1 ≤ L) (ha : 0 ≤ a) (au : a ≤ 34)
    (hl : 1/2 ≤ c + a / L * y.1 i) (hu : c + a / L * y.1 i ≤ 2) (k : ℕ) :
    (frame q J nn).cost y k true (fittedScale i c a L) ≤ scalePrice k := by
  let d := frame q J nn
  have pos := (by norm_num : (0:ℝ) < 1/2).trans_le hl
  have fp := (by norm_num : (0:ℝ) < 1/2).trans_le (fitted_half hl)
  have f2 : |fittedScale i c a L y| ≤ 2 := by
    rw [abs_of_pos fp,fittedScale]
    exact (sqrt_le_iff.mpr ⟨by norm_num,hu.trans (by norm_num)⟩)
  induction k with
  | zero => exact f2
  | succ k ih =>
    let g := fittedScale i c a L
    let U := fun z => a / L / 2 * (g z)⁻¹
    have step := diagonal_cost (y:=y) (F:=g) (U:=U) (V:=fun _ => 0) hJ q nn
      (by simpa [frame,d,g] using fitted_near pos (d.axis none))
      (by simpa [frame,basisVec,d,U,g] using fitted_near pos (d.axis (some i)))
      (by intro u h; simpa [frame,basisVec,d,g,h] using fitted_near pos (d.axis (some u))) k
    have hp := zero_lt_one.trans_le hL
    have al : |a / L / 2| ≤ 17 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((div_le_iff₀ hp).mpr (by linarith))
    have hg := fitted_smooth pos
    have inv := d.cost_inv y hg fp.ne' (fitted_inv hl) k true ih
    refine step.2.trans ?_
    rw [d.zero_cost,zero_add,scalePrice]
    refine add_le_add f2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    change d.cost y k true (fun z => a / L / 2 * g⁻¹ z) ≤ _
    rw [scale_cost d y _ _ _ (show ContDiffAt ℝ ∞ g⁻¹ y from hg.inv fp.ne')]
    exact mul_le_mul al inv (d.pos y k true _) (by norm_num)

end HD44.Six.Counts.SparseRank.TrialPoly
