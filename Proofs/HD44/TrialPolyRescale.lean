import HD44.TrialPolyTransfer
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

abbrev Spec (p : ℕ) := Arr p × ℝ

def localGram (Y : Rows n p) (x₀ : Arr p) (u : Spec p) (i j : Fin p) :=
  scatterAt Y (x₀+u.1) i j

def scale (Y D : Rows n p) (x₀ : Arr p) (r : ℝ) (u : Spec p) (i : Fin p) :=
  r * columnNorm D i / (u.2 * √(localGram Y x₀ u i i))

def bump (Y D : Rows n p) (x₀ : Arr p) (r : ℝ) (u : Spec p) : Square p :=
  Matrix.of fun i j => localGram Y x₀ u i j * (scale Y D x₀ r u i * scale Y D x₀ r u j)
    - gram D i j

theorem localGram_smooth (Y : Rows n p) (x₀ : Arr p) (i j : Fin p) :
    ContDiff ℝ ∞ (fun u => localGram Y x₀ u i j) :=
  (scatter_smooth Y i j).comp (contDiff_const.add contDiff_fst)

theorem localGram_symm (Y : Rows n p) (x₀ : Arr p) (u : Spec p) (i j : Fin p) :
    localGram Y x₀ u i j = localGram Y x₀ u j i := by
  simp only [localGram,scatterAt,gram,mul_comm (trim Y _ i),add_comm]

theorem localGram_diag (eq : scatterAt Y x₀ = gram D) (sd : safe D) (i : Fin p) :
    0 < localGram Y x₀ (0,r) i i := by
  simpa only [localGram,add_zero] using diag_pos eq sd i

theorem scale_smooth (eq : scatterAt Y x₀ = gram D) (sd : safe D) (rp : 0 < r) (i : Fin p) :
    ContDiffAt ℝ ∞ (fun u => scale Y D x₀ r u i) (0,r) := by
  have gp := localGram_diag (r:=r) eq sd i
  exact contDiffAt_const.div (contDiffAt_snd.mul
    ((localGram_smooth Y x₀ i i).contDiffAt.sqrt gp.ne'))
    (mul_ne_zero rp.ne' (sqrt_pos.mpr gp).ne')

theorem scale_one (eq : scatterAt Y x₀ = gram D) (sd : safe D) (rp : 0 < r) (i : Fin p) :
    scale Y D x₀ r (0,r) i = 1 := by
  simp only [scale,localGram,add_zero,eq,←norm_gram]
  exact div_self (mul_ne_zero rp.ne' (sd i))

theorem bump_smooth (eq : scatterAt Y x₀ = gram D) (sd : safe D) (rp : 0 < r) (i j : Fin p) :
    ContDiffAt ℝ ∞ (fun u => bump Y D x₀ r u i j) (0,r) :=
  ((localGram_smooth Y x₀ i j).contDiffAt.mul
    ((scale_smooth eq sd rp i).mul (scale_smooth eq sd rp j))).sub contDiffAt_const

theorem bump_zero (eq : scatterAt Y x₀ = gram D) (sd : safe D) (rp : 0 < r) :
    bump Y D x₀ r (0,r) = 0 := by
  ext i j
  simp [bump,scale_one eq sd rp,localGram,eq]

theorem bump_symm (Y D : Rows n p) (x₀ : Arr p) (r : ℝ) (u : Spec p) :
    (bump Y D x₀ r u)ᵀ = bump Y D x₀ r u := by
  ext i j
  simp only [Matrix.transpose_apply,bump,Matrix.of_apply,localGram_symm Y x₀ u j i,gram,
    mul_comm (D _ j),mul_comm (scale _ _ _ _ _ j)]

theorem nearby (eq : scatterAt Y x₀ = gram D) (sd : safe D) (rp : 0 < r) :
    ∀ᶠ u : Spec p in 𝓝 (0,r), ∀ i, 0 < localGram Y x₀ u i i ∧ 0 < scale Y D x₀ r u i := by
  rw [Filter.eventually_all]
  intro i
  exact (((localGram_smooth Y x₀ i i).continuous.continuousAt).eventually
    (lt_mem_nhds (localGram_diag (r:=r) eq sd i))).and
    ((scale_smooth eq sd rp i).continuousAt.eventually
      (lt_mem_nhds (by dsimp only;rw [scale_one eq sd rp]; exact one_pos)))

end HD44.Six.Counts.SparseRank.TrialPoly
