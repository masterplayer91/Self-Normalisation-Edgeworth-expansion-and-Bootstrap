import HD44.TrialPolyGaussian
import HD44.TrialPolySolve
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

def data (D : Rows n p) : Matrix (Fin n) (Fin p) ℝ := Matrix.of D

def right (L : Tilt.Lift D I) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j => L.map (fun k => if k=j then 1 else 0) i

def extend (L : Tilt.Lift D I) (H : Square p) := right L * H * (right L)ᵀ

theorem extend_symm (L : Tilt.Lift D I) {H : Square p} (sym : Hᵀ = H) :
    (extend L H)ᵀ = extend L H := by
  simp only [extend,Matrix.transpose_mul,Matrix.transpose_transpose,sym,Matrix.mul_assoc]

theorem selected (L : Tilt.Lift D I) (H : Square p) {i j : Fin p}
    (hi : i ∈ I) (hj : j ∈ I) :
    ((data D)ᵀ * extend L H * data D) i j = H i j := by
  let R := (data D)ᵀ * right L
  have e (k) (hk : k ∈ I) (l) : R k l = if k=l then 1 else 0 := by
    have h := L.right (fun a => if a=l then 1 else 0) k hk
    simp only [R,Matrix.mul_apply,data,Matrix.transpose_apply,right,Matrix.of_apply,mul_comm]
    simpa only [Tilt.col,mul_comm] using h
  have mat_eq : (data D)ᵀ * extend L H * data D = R * H * Rᵀ := by
    simp only [R,extend,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [mat_eq,Matrix.mul_apply]
  simp [Matrix.transpose_apply,e j hj,Matrix.mul_apply,e i hi]

def target (L : Tilt.Lift D I) (H : Square p) : Arr n :=
  fun k => extend L H k.1 k.2 / 4

theorem target_smooth (L : Tilt.Lift D I) {H : X → Square p}
    (smooth : ∀ i j, ContDiffAt ℝ ∞ (fun u => H u i j) x) :
    ContDiffAt ℝ ∞ (fun u => target L (H u)) x := by
  rw [contDiffAt_pi]
  intro a
  simp only [target,extend,Matrix.mul_apply]
  exact (ContDiffAt.sum fun i _ => (ContDiffAt.sum fun j _ =>
    contDiffAt_const.mul (smooth j i)).mul contDiffAt_const).div_const _

theorem transfer (L : Tilt.Lift D I) {H : X → Square p} {f : X → ℝ}
    (smooth : ∀ i j, ContDiffAt ℝ ∞ (fun u => H u i j) x)
    (zero : H x = 0) (sym : ∀ u,(H u)ᵀ = H u)
    {U : Set (Vec n)} (hs : MeasurableSet U)
    (eq : ∀ᶠ u in 𝓝 x, ∀ A : Square n, A * Aᵀ = 1 + extend L (H u) →
      f u = transformed U A) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨g,hg,sg,eg⟩ := solutions n
  let F : X → Pair n := fun u => (target L (H u),0)
  have z : F x = 0 := by ext <;> simp [F,target,extend,zero]
  have c : ContDiffAt ℝ ∞ F x := (target_smooth L smooth).prodMk contDiffAt_const
  have d : ContDiffAt ℝ ∞ (g ∘ F) x := ContDiffAt.comp x (by rw [z];exact sg) c
  have e : (g ∘ F) x = 0 := by rw [Function.comp_apply,z,hg]
  have h : ContDiffAt ℝ ∞ (relative U ∘ g ∘ F) x :=
    ContDiffAt.comp x (by rw [e]; exact relative_smooth hs) d
  refine h.congr_of_eventuallyEq ?_
  have tf : Tendsto F (𝓝 x) (𝓝 0) := by rw [← z];exact c.continuousAt
  filter_upwards [eq,tf.eventually eg] with u hu he
  change sys (g (F u)) = (target L (H u),0) at he
  have m (i j) : target L (H u) (i,j) = target L (H u) (j,i) := by
    have w := congrArg (fun A : Square n => A j i) (extend_symm L (sym u))
    exact congrArg (fun a : ℝ => a / 4) w
  have b := solves_cov he m
  have a : 4 • mat (target L (H u)) = extend L (H u) := by
    ext i j
    simp only [Matrix.smul_apply,mat,Matrix.of_apply,target,nsmul_eq_mul]
    norm_num
    ring
  rw [a] at b
  exact (hu _ b).trans (ratio hs (solves_inverse he))

end HD44.Six.Counts.SparseRank.TrialPoly
