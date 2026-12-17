import HD44.TrialPolyActual
import HD44.RLiftDef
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


/-- Keep the smooth local matrix factor and its inverse, in addition to the
transported probability. The resolvent needs the identity for the covariance. -/
theorem solve_block (eq : scatterAt Y x₀ = gram D) (sd : safe D) (rp : 0 < r)
    (L : Tilt.Lift D I) :
    ∃ a : Spec p → Pair n, ContDiffAt ℝ ∞ a (0,r) ∧ a (0,r) = 0 ∧
      ∀ᶠ u in 𝓝 ((0:Arr p),r), backward (a u) * forward (a u) = 1 ∧
        forward (a u) * (forward (a u))ᵀ = 1 + extend L (bump Y D x₀ r u) ∧
        block Y x₀ I u = relative (fixed D I r) (a u) := by
  obtain ⟨g,hg,sg,eg⟩ := solutions n
  let F : Spec p → Pair n := fun u => (target L (bump Y D x₀ r u),0)
  have z : F (0,r) = 0 := by ext <;> simp [F,target,extend,bump_zero eq sd rp]
  have c : ContDiffAt ℝ ∞ F (0,r) :=
    (target_smooth L (bump_smooth eq sd rp)).prodMk contDiffAt_const
  have d : ContDiffAt ℝ ∞ (g ∘ F) (0,r) := ContDiffAt.comp _ (by rw [z];exact sg) c
  have tf : Tendsto F (𝓝 (0,r)) (𝓝 0) := by rw [← z];exact c.continuousAt
  refine ⟨g ∘ F,d,by rw [Function.comp_apply,z,hg],?_⟩
  have sp : ∀ᶠ u : Spec p in 𝓝 (0,r), 0 < u.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds rp)
  filter_upwards [tf.eventually eg,nearby eq sd rp,sp] with u he hu us
  let B := bump Y D x₀ r u
  change sys (g (F u)) = (target L B,0) at he
  have m (i j) : target L B (i,j) = target L B (j,i) := by
    have w := congrArg (fun A : Square n => A j i)
      (extend_symm L (bump_symm Y D x₀ r u))
    exact congrArg (fun a : ℝ => a / 4) w
  have cov := solves_cov he m
  have a : 4 • mat (target L B) = extend L B := by
    ext i j
    simp only [Matrix.smul_apply,mat,Matrix.of_apply,target,nsmul_eq_mul]
    norm_num
    ring
  rw [a] at cov
  refine ⟨solves_inverse he,cov,?_⟩
  refine Eq.trans ?_ (ratio (fixed_meas D I r) (solves_inverse he))
  let R := forward (g (F u))
  let σ := scale Y D x₀ r u
  have realz : realizes Y (x₀+u.1) I (pullback D R σ) := by
    intro i hi j hj
    rw [pullback_cov L cov hi hj,show B = bump Y D x₀ r u from rfl,bump,Matrix.of_apply,add_sub_cancel,
      mul_div_cancel_right₀ _ (mul_ne_zero (hu i).2.ne' (hu j).2.ne')]
    rfl
  rw [block,repr_hits realz]
  apply pullback_hits
  intro j hj
  rw [norm_gram,realz j hj j hj]
  have pos := sqrt_pos.mpr (hu j).1
  refine ⟨pos,(hu j).2,?_⟩
  exact mul_div_cancel₀ _ (mul_ne_zero us.ne' pos.ne')

end HD44.Six.Counts.SparseRank.TrialPoly
