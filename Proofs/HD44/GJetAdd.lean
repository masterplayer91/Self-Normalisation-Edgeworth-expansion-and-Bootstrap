import HD44.GJetNorm
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
namespace Frame
variable (d : Frame ι E) (z : E) {f g : E → ℝ}

theorem cost_add (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (k : ℕ) (b : Bool) :
    d.cost z k b (f + g) ≤ d.cost z k b f + d.cost z k b g := by
  induction k generalizing f g b with
  | zero => exact abs_add_le _ _
  | succ k ih =>
    rw [cost,cost,cost,add_add_add_comm]
    refine add_le_add (abs_add_le _ _) ?_
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have a : along (d.axis i) (f + g) =ᶠ[𝓝 z] along (d.axis i) f + along (d.axis i) g := by
      filter_upwards [diff_near hf,diff_near hg] with x h k
      change fderiv ℝ (fun y => f y + g y) x (d.axis i) = _
      rw [fderiv_add h k]
      rfl
    rw [d.congr z _ _ a,d.congr z _ _ a,add_add_add_comm _ (_ * _) _ (_ * _),←mul_add]
    exact add_le_add (ih (smooth_along hf _) (smooth_along hg _) _)
      (mul_le_mul_of_nonneg_left (ih (smooth_along hf _) (smooth_along hg _) _) (d.fee_nn _ _))

theorem cost_sub (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (k : ℕ) (b : Bool) :
    d.cost z k b (f - g) ≤ d.cost z k b f + d.cost z k b g := by
  induction k generalizing f g b with
  | zero => exact abs_sub _ _
  | succ k ih =>
    rw [cost,cost,cost,add_add_add_comm]
    refine add_le_add (abs_sub _ _) ?_
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have a : along (d.axis i) (f - g) =ᶠ[𝓝 z] along (d.axis i) f - along (d.axis i) g := by
      filter_upwards [diff_near hf,diff_near hg] with x h k
      change fderiv ℝ (fun y => f y - g y) x (d.axis i) = _
      rw [fderiv_sub h k]
      rfl
    rw [d.congr z _ _ a,d.congr z _ _ a,add_add_add_comm _ (_ * _) _ (_ * _),←mul_add]
    exact add_le_add (ih (smooth_along hf _) (smooth_along hg _) _)
      (mul_le_mul_of_nonneg_left (ih (smooth_along hf _) (smooth_along hg _) _) (d.fee_nn _ _))

theorem along_prod (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (v : E) :
    along v (f * g) =ᶠ[𝓝 z] (along v f * g) + (f * along v g) := by
  filter_upwards [diff_near hf,diff_near hg] with x h k
  change fderiv ℝ (fun y => f y * g y) x v = _
  rw [(h.hasFDerivAt.mul k.hasFDerivAt).fderiv]
  simp [along]
  ring

end Frame

end HD44.Six.Counts.SparseRank.Tilt.Jet
