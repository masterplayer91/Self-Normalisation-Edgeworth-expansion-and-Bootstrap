import HD44.RBlockTransform
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly.Affine
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open scoped ContDiff Matrix
open Winner (dot freq spatial)
open Tilt.Jet (Controlled)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t b r s : ℝ} {P : RowLaw p}
variable [NeZero m] [NeZero p] [NeZero n] {I : Finset (Fin p)} {D : Rows m p}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- Simultaneously vary the active diagonal scale and numerator covariance.
Only the base matrix needs an ambient factor. -/
theorem solve (L : Tilt.Lift D I) {H : X → Square p}
    (smooth : ∀ i j, ContDiffAt ℝ ∞ (fun u => H u i j) x)
    (zero : H x = 0) (sym : ∀ u,(H u)ᵀ = H u) :
    ∃ a : X → Pair m, ContDiffAt ℝ ∞ a x ∧ a x = 0 ∧
      ∀ᶠ u in 𝓝 x, backward (a u) * forward (a u) = 1 ∧
        forward (a u) * (forward (a u))ᵀ = 1 + extend L (H u) := by
  obtain ⟨g,hg,sg,eg⟩ := solutions m
  let F : X → Pair m := fun u => (target L (H u),0)
  have z : F x = 0 := by ext <;> simp [F,target,extend,zero]
  have c : ContDiffAt ℝ ∞ F x := (target_smooth L smooth).prodMk contDiffAt_const
  have d : ContDiffAt ℝ ∞ (g ∘ F) x := ContDiffAt.comp x (by rw [z];exact sg) c
  have tf : Tendsto F (𝓝 x) (𝓝 0) := by rw [← z];exact c.continuousAt
  refine ⟨g ∘ F,d,by rw [Function.comp_apply,z,hg],?_⟩
  filter_upwards [tf.eventually eg] with u he
  change sys (g (F u)) = (target L (H u),0) at he
  have ms (i j) : target L (H u) (i,j) = target L (H u) (j,i) := by
    have w := congrArg (fun A : Square m => A j i) (extend_symm L (sym u))
    exact congrArg (fun a : ℝ => a / 4) w
  have cov := solves_cov he ms
  have a : 4 • mat (target L (H u)) = extend L (H u) := by
    ext i j
    simp only [Matrix.smul_apply,mat,Matrix.of_apply,target,nsmul_eq_mul]
    norm_num
    ring
  rw [a] at cov
  exact ⟨solves_inverse he,cov⟩

theorem col_right (L : Tilt.Lift D I) (v : Vec p) {j : Fin p} (hj : j ∈ I) :
    Tilt.col D j (right L *ᵥ v) = v j := by
  have e (i : Fin p) : ((data D)ᵀ * right L) j i = if j=i then 1 else 0 := by
    have h := L.right (fun a => if a=i then 1 else 0) j hj
    simp only [Matrix.mul_apply,data,Matrix.transpose_apply,right,Matrix.of_apply,mul_comm]
    simpa only [Tilt.col,mul_comm] using h
  have a : Tilt.col D j (right L *ᵥ v) = ((data D)ᵀ *ᵥ (right L *ᵥ v)) j := by
    simp only [Tilt.col,data,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.of_apply,mul_comm]
  rw [a, Matrix.mulVec_mulVec]
  simp [Matrix.mulVec,dotProduct,e]

end HD44.Six.Counts.SparseRank.TrialPoly.Affine
