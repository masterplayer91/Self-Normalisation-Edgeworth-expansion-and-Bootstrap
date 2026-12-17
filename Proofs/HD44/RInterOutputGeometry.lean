import HD44.RInterOutputDefs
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

theorem fitted_output_window (std : standardRows P) (loc : Location n p q T)
    (eq : scatterAt Y x₀ = gram D) (cl : closeGram P M 4 D)
    (small : widthGram n p M 4 ≤ 1/2) (ctrl : Tilt.Central n D q η T t)
    (j : Fin p) :
    |level Y q t x₀| ≤ Tilt.Jet.scaleFactor η T * q ∧
    1/2 ≤ scatterAt Y x₀ j j / (n:ℝ) ∧ scatterAt Y x₀ j j / (n:ℝ) ≤ 2 := by
  rw [level_eq eq,eq,abs_of_pos (loc.sp.trans ctrl.interior)]
  have b := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (cl j j)).trans small
  rw [(std j).2,abs_le] at b
  exact ⟨Tilt.Jet.cut_scale ctrl loc,by linarith only [b.1],by linarith only [b.2]⟩

theorem fitted_center_window (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ wt Y)
    (j : Fin p) :
    |level Y q t 0| ≤ Tilt.Jet.scaleFactor η T * q ∧
    1/2 ≤ scatterAt Y 0 j j / (n:ℝ) ∧ scatterAt Y 0 j j / (n:ℝ) ≤ 2 := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed r.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  have ctrl := Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa
  have eq : scatterAt Y 0 = gram (trim Y) := by funext i l; simp [scatterAt]
  exact fitted_output_window law.std loc eq cl r.cap ctrl j

theorem fitted_curve_window (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K) (pa : padded η t)
    (ok : good P M 1 δ wt Y) (hw : ∀ i, |ξ i| ≤ 4) (hz : calm Y M 4 ξ)
    {v : ℝ} (hv : v ∈ unitSeg) (j : Fin p) :
    let x := v • direction Y ξ
    |level Y q t x| ≤ Tilt.Jet.scaleFactor η T * q ∧
    1/2 ≤ scatterAt Y x j j / (n:ℝ) ∧ scatterAt Y x j j / (n:ℝ) ≤ 2 := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have reg := reg_of_limit mn ep law.std rl ok.1
  have cl := close_curve reg hw hz hv
  have ctrl := curve_central mn ep kp ku law loc lo rs pa reg hw hz hv
  have eq : scatterAt Y (v • direction Y ξ) = gram (interpolate Y ξ v) := by
    funext i l
    rw [scatter_direction,interpolate_gram Y ξ hv]
  exact fitted_output_window law.std loc eq cl r.cap ctrl j

end HD44.Six.Counts.SparseRank.TrialPoly
