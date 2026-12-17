import HD44.TrialPolyPullback
import HD44.TrialPolyRescale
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

variable {wt : Weights p C}

theorem repr_hits {x : Arr p} (h : realizes Y x I E) (s : ℝ) :
    hits (repr Y x I) s I = hits E s I := by
  apply hits_minor
  have ex : ∃ D, realizes Y x I D := ⟨E,h⟩
  rw [repr,dif_pos ex]
  exact fun i hi j hj => (ex.choose_spec i hi j hj).trans (h i hi j hj).symm

theorem block_smooth (eq : scatterAt Y x₀ = gram D) (sd : safe D) (rp : 0 < r)
    (L : Tilt.Lift D I) : ContDiffAt ℝ ∞ (block Y x₀ I) (0,r) := by
  refine transfer L (bump_smooth eq sd rp) (bump_zero eq sd rp)
    (bump_symm Y D x₀ r) (fixed_meas D I r) ?_
  have sp : ∀ᶠ u : Spec p in 𝓝 (0,r), 0 < u.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds rp)
  filter_upwards [nearby eq sd rp,sp] with u hu us
  intro R he
  let a := scale Y D x₀ r u
  have realz : realizes Y (x₀+u.1) I (pullback D R a) := by
    intro i hi j hj
    rw [pullback_cov L he hi hj,bump,Matrix.of_apply,add_sub_cancel, mul_div_cancel_right₀ _
      (mul_ne_zero (hu i).2.ne' (hu j).2.ne')]
    rfl
  rw [block,repr_hits realz]
  apply pullback_hits
  intro j hj
  rw [norm_gram,realz j hj j hj]
  have pos := sqrt_pos.mpr (hu j).1
  refine ⟨pos,(hu j).2,?_⟩
  exact mul_div_cancel₀ _ (mul_ne_zero us.ne' pos.ne')

theorem chart_smooth (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t)
    (j : Fin p) : ContDiffAt ℝ ∞ (chart Y q t j) x₀ :=
  smooth_chart eq ctrl (fun _ rp _ hi =>
    block_smooth eq ctrl.gate.safeX rp (ctrl.reg _ hi).some) j

theorem trial_smooth_of_bounds (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (reg : Correction.Regular P M Y)
    (bnd : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∃ W : Cost covar wt j S, ∀ v ∈ unitSeg,∀ u,
        q*|entryD (chart Y q t j) (v • direction Y ξ) 4 u| ≤ W.w u) :
    TrialSmooth Y wt q t M S (polynomial Y q t) := by
  apply trial_smooth_of_blocks mn ep kp ku law loc lo rs pa reg _ bnd
  intro ξ hw hz v hv r rp I hi
  have ctrl := curve_central mn ep kp ku law loc lo rs pa reg hw hz hv
  have eq : scatterAt Y (v • direction Y ξ) = gram (interpolate Y ξ v) := by
    funext i j
    rw [scatter_direction,interpolate_gram Y ξ hv]
  exact block_smooth eq ctrl.gate.safeX rp (ctrl.reg _ hi).some

end HD44.Six.Counts.SparseRank.TrialPoly
