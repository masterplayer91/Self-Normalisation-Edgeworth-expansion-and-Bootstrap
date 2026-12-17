import HD44.TrialPolyActual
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

theorem fourth_peak {f : ℝ → ℝ} (hc : ContDiffOn ℝ 4 f unitSeg) :
    ∃ v ∈ unitSeg, ∀ u ∈ unitSeg, |iteratedDerivWithin 4 f unitSeg u| ≤
      |iteratedDerivWithin 4 f unitSeg v| := by
  have h := hc.continuousOn_iteratedDerivWithin (m:=4) (by norm_num)
    (uniqueDiffOn_Icc zero_lt_one)
  obtain ⟨v,hv,he⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) h.abs
  exact ⟨v,hv,fun _ hu => he hu⟩

theorem along_smooth (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (reg : Correction.Regular P M Y) (hw : ∀ i,|ξ i| ≤ 4) (hz : calm Y M 4 ξ)
    (j : Fin p) (v : ℝ) (hv : v ∈ unitSeg) :
    ContDiffAt ℝ 4 (chart Y q t j) (v • direction Y ξ) := by
  have ctrl := curve_central mn ep kp ku law loc lo rs pa reg hw hz hv
  have eq : scatterAt Y (v • direction Y ξ) = gram (interpolate Y ξ v) := by
    funext i l
    rw [scatter_direction,interpolate_gram Y ξ hv]
  exact (chart_smooth eq ctrl j).of_le (by
    change ((4:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)

/-- A pointwise incidence budget suffices. Choose the invoice at the
maximum of the scalar directional derivative on the compact segment. -/
theorem trial_smooth_pointwise (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (reg : Correction.Regular P M Y)
    (bnd : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∀ v ∈ unitSeg, ∃ W : Cost covar wt j S, ∀ u,
        q*|entryD (chart Y q t j) (v • direction Y ξ) 4 u| ≤ W.w u) :
    TrialSmooth Y wt q t M S (polynomial Y q t) := by
  intro ξ hw hz j
  have sm := along_smooth mn ep kp ku law loc lo rs pa reg hw hz j
  have c := line_smooth _ _ sm
  obtain ⟨v,hv,h⟩ := fourth_peak c
  obtain ⟨W,b⟩ := bnd ξ hw hz j v hv
  have m := fourth loc.sp W hv (sm v hv) b
  have h0 := sm 0 ⟨le_rfl,zero_le_one⟩
  rw [zero_smul] at h0
  refine ⟨W.bill,⟨⟨_, ?_, face_cubic h0 Y ξ,c, fun u hu =>
    (mul_le_mul_of_nonneg_left (h u hu) loc.sp.le).trans m⟩⟩⟩
  simp only [one_smul,chart_end]

end HD44.Six.Counts.SparseRank.TrialPoly
