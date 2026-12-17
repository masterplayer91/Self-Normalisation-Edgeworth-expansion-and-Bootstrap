import HD44.TrialPolyInverse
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

theorem scatter_smooth (Y : Rows n p) (j k : Fin p) :
    ContDiff ℝ ∞ (fun x => scatterAt Y x j k) := by
  unfold scatterAt
  exact contDiff_const.add ((contDiff_const.mul ((contDiff_apply ℝ ℝ (j,k)).add
    (contDiff_apply ℝ ℝ (k,j)))).div_const _)

theorem diag_pos (eq : scatterAt Y x₀ = gram D) (safeD : safe D) (j : Fin p) :
    0 < scatterAt Y x₀ j j := by
  rw [eq, ← Real.sqrt_pos,← norm_gram]
  exact lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (safeD j))

def block (Y : Rows n p) (x₀ : Arr p) (I : Finset (Fin p)) (z : Arr p × ℝ) :=
  hits (repr Y (x₀+z.1) I) z.2 I

theorem smooth_sum (sm : ∀ I : Finset (Fin p), I.card ≤ order n p →
      ContDiffAt ℝ ∞ (block Y x₀ I) (0,r)) :
    ContDiffAt ℝ ∞ (centeredRank Y x₀) (0,r) := by
  unfold centeredRank rank partialSum layer
  apply ContDiffAt.sum
  intro k hk
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro I hi
  exact sm I ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem smooth_chart (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t)
    (sm : ∀ r,0 < r → ∀ I : Finset (Fin p), I.card ≤ order n p →
      ContDiffAt ℝ ∞ (block Y x₀ I) (0,r)) (j : Fin p) :
    ContDiffAt ℝ ∞ (chart Y q t j) x₀ :=
  ((smooth_cross eq ctrl (fun r rp => smooth_sum (sm r rp))).mul
    ((scatter_smooth Y j j).contDiffAt.sqrt (diag_pos eq ctrl.gate.safeX j).ne')).div_const _

theorem trial_smooth_of_blocks (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (reg : Correction.Regular P M Y)
    (sm : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ v ∈ unitSeg,
      ∀ r,0 < r → ∀ I : Finset (Fin p), I.card ≤ order n p →
        ContDiffAt ℝ ∞ (block Y (v • direction Y ξ) I) (0,r))
    (bnd : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∃ W : Cost covar wt j S, ∀ v ∈ unitSeg,∀ u,
        q*|entryD (chart Y q t j) (v • direction Y ξ) 4 u| ≤ W.w u) :
    TrialSmooth Y wt q t M S (polynomial Y q t) := by
  apply trial_smooth loc.sp _ bnd
  intro ξ hw hz j v hv
  have ctrl := curve_central mn ep kp ku law loc lo rs pa reg hw hz hv
  have eq : scatterAt Y (v • direction Y ξ) = gram (interpolate Y ξ v) := by
    funext i l
    rw [scatter_direction, interpolate_gram Y ξ hv]
  exact (smooth_chart eq ctrl (sm ξ hw hz v hv) j).of_le (by change ((4:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)

end HD44.Six.Counts.SparseRank.TrialPoly
