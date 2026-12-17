import HD44.STransEnergy
import HD44.STransGauss
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Counts.SparseRank
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly (Coord Arr Square Pair backward forward feature energy liftRow fixed)
open TrialPoly.Resolvent (precision)
open Winner (dot freq)
open Tilt.Jet (Controlled)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t b r s : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {I : Finset (Fin p)} {D : Rows p p}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {x₀ : Slot p → ℝ} {diag : Bool}

/-- Local Gaussian change of variables for the full observed block.
A single tilted density covers both choices of numerator covariance.
Its derivatives can be estimated on the selected principal minor using
only the displayed finite sums and the projected inverse recurrence. -/
theorem block_transform (eq : scatter P n x₀ = gram D) (sd : safe D) (rp : 0 < r)
    (qp : 0 < q) (L : Controlled D I b) (diag : Bool) :
    ∃ E : Full p → Feat p → ℝ, ContDiffAt ℝ ∞ E ((x₀,0),r) ∧ E ((x₀,0),r) = 0 ∧
      (gauss P n diag I =ᶠ[𝓝 ((x₀,0),r)] fun u =>
        mixPot (fixed D I r) (E u) / mixPot Set.univ (E u)) ∧
      ∀ z : Vec p, ∃ v : Full p → Vec p,
        ContDiffAt ℝ ∞ v ((x₀,0),r) ∧
        (∀ i ∈ I, ∀ᶠ u in 𝓝 ((x₀,0),r),
          v u i = dot (liftRow L q i) z - ∑ j ∈ I, ∑ k ∈ I,
            dot (liftRow L q i) (liftRow L q j) * Hentry P n D r q diag u j k * v u k) ∧
        ∀ᶠ u in 𝓝 ((x₀,0),r),
          Laplace.lin mixFeature z (E u) =
            (1/2) * (∑ i ∈ I, ∑ j ∈ I, dot (liftRow L q i) z *
              Hentry P n D r q diag u i j * v u j) +
            ∑ i ∈ I, mentry P n D r q diag u i * v u i := by
  obtain ⟨a,ha,az,he⟩ := TrialPoly.Affine.solve (H:=affineBump P n D r diag) L.lift
    (affineBump_smooth eq sd rp diag) (affineBump_zero eq sd rp diag)
    (affineBump_symm P n D r diag)
  let c := affineShift P n L.lift r diag
  have hc := affineShift_smooth eq sd rp L.lift diag
  refine ⟨fun u => mixCoeff (a u) (c u), mixCoeff_smooth ha hc, ?_, ?_, ?_⟩
  · change mixCoeff (a ((x₀,0),r)) (c ((x₀,0),r)) = 0
    rw [az,show c ((x₀,0),r) = 0 from affineShift_zero .., mixCoeff_zero]
  · have sp : ∀ᶠ u : Full p in 𝓝 ((x₀,0),r), 0 < u.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds rp)
    filter_upwards [he,affine_nearby eq sd rp,sp] with u h hu us
    exact (affine_gauss L.lift u us hu h.2).trans
      (mixPot_ratio (TrialPoly.fixed_meas D I r) h.1 (c u))
  · intro z
    refine ⟨fun u i => dot (liftRow L q i) (precision (a u) z),
      (TrialPoly.Resolvent.projected_smooth L q z).comp_contDiffAt _ ha,?_,?_⟩
    · intro i _
      filter_upwards [he] with u h
      simpa only [affineH_eq] using TrialPoly.Affine.projected sd qp L h.1 h.2 z i
    · filter_upwards [he] with u h
      rw [mixCoeff_lin,TrialPoly.Resolvent.log_eq h.1 h.2,TrialPoly.Affine.reduced sd qp L]
      unfold c affineShift
      rw [TrialPoly.Affine.reduce_mean sd qp L]
      simp only [affineH_eq,affineM_eq]

end HD44.Six.Osc.Cubic.Observed.Canon
