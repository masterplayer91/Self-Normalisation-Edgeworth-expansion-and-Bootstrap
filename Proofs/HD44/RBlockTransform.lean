import HD44.RBlockTransformRows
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

open scoped ContDiff Matrix
open Winner (dot freq V spatial)

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

variable {x₀ : Arr p} {r : ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

open Tilt.Jet (Controlled)


/-- Transfer the covariance perturbation to a smooth exponential density.
The log density and projected inverse satisfy identities indexed only by
the active minor, with the row and entry rescalings cancelling exactly. -/
theorem block_transform (eq : scatterAt Y x₀ = gram D) (sd : safe D) (rp : 0 < r)
    (qp : 0 < q) (L : Controlled D I b) :
    ∃ E : Spec p → Arr n, ContDiffAt ℝ ∞ E (0,r) ∧ E (0,r) = 0 ∧
      (block Y x₀ I =ᶠ[𝓝 ((0:Arr p),r)] fun u =>
        pot (fixed D I r) (E u) / pot Set.univ (E u)) ∧
      ∀ z : Vec n, ∃ v : Spec p → Vec p,
        ContDiffAt ℝ ∞ v (0,r) ∧
        (∀ i ∈ I, ∀ᶠ u in 𝓝 ((0:Arr p),r),
          v u i = dot (liftRow L q i) z - ∑ j ∈ I, ∑ k ∈ I,
            dot (liftRow L q i) (liftRow L q j) * bumpEntry Y D x₀ r q u j k * v u k) ∧
        ∀ᶠ u in 𝓝 ((0:Arr p),r),
          Laplace.lin feature z (E u) = (1/2) * ∑ i ∈ I, ∑ j ∈ I,
            dot (liftRow L q i) z * bumpEntry Y D x₀ r q u i j * v u j := by
  obtain ⟨a,ha,az,he⟩ := solve_block eq sd rp L.lift
  refine ⟨fun u => energy (backward (a u)),(energy_smooth n).comp_contDiffAt _ ha,
    by simp only [az,energy_zero],he.mono (fun _ h => h.2.2),?_⟩
  intro z
  refine ⟨fun u i => dot (liftRow L q i) (Resolvent.precision (a u) z),
    (Resolvent.projected_smooth L q z).comp_contDiffAt _ ha,?_,?_⟩
  · intro i _
    filter_upwards [he] with u h
    exact Resolvent.projected sd qp L u h.1 h.2.1 z i
  · filter_upwards [he] with u h
    rw [Resolvent.log_eq h.1 h.2.1,Resolvent.reduced sd qp L]

end HD44.Six.Counts.SparseRank.TrialPoly
