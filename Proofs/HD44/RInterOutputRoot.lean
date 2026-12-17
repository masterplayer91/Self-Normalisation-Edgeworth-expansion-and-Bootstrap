import HD44.TrialPolyUniform
import HD44.TrialPolyFloor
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

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {i : ι} {y : (ι → ℝ) × ℝ} {J : ι → ℝ} {nn : ∀ u, 0 ≤ J u} {a c L : ℝ}

/-- A single normalized diagonal after a linear perturbation. -/
def fittedScale (i : ι) (c a L : ℝ) (z : (ι → ℝ) × ℝ) :=
  √(c + a / L * z.1 i)

def fittedDifference (i : ι) (c a L : ℝ) (y z : (ι → ℝ) × ℝ) :=
  z.2 * fittedScale i c a L z - y.2 * fittedScale i c a L y

theorem fitted_smooth (h : 0 < c + a / L * y.1 i) :
    ContDiffAt ℝ ∞ (fittedScale i c a L) y := by
  have he : ContDiffAt ℝ ∞ (fun z : (ι → ℝ) × ℝ => z.1 i) y :=
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffAt
  exact (contDiffAt_const.add (contDiffAt_const.mul he)).sqrt h.ne'

theorem fitted_derivative (h : 0 < c + a / L * y.1 i) (v : (ι → ℝ) × ℝ) :
    along v (fittedScale i c a L) y =
      (a / L / 2) * v.1 i * (fittedScale i c a L y)⁻¹ := by
  have he := (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : ι => ℝ) i y.1).comp
    y hasFDerivAt_fst
  have hf := ((he.const_mul (a / L)).const_add c).sqrt h.ne'
  unfold fittedScale along
  simp only [Function.comp_apply] at hf
  rw [hf.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    show ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ v = v.1 from rfl]
  ring_nf
  rfl

theorem fitted_near (h : 0 < c + a / L * y.1 i) (v : (ι → ℝ) × ℝ) :
    along v (fittedScale i c a L) =ᶠ[𝓝 y]
      fun z => (a / L / 2) * v.1 i * (fittedScale i c a L z)⁻¹ := by
  have ct : ContinuousAt (fun z : (ι → ℝ) × ℝ => c + a / L * z.1 i) y := by fun_prop
  filter_upwards [ct.eventually (lt_mem_nhds h)] with z hz
  exact fitted_derivative hz v

theorem output_near (h : 0 < c + a / L * y.1 i) (v : (ι → ℝ) × ℝ) :
    along v (fittedDifference i c a L y) =ᶠ[𝓝 y]
      fun z => v.2 * fittedScale i c a L z +
        (a / L / 2) * v.1 i * (z.2 * (fittedScale i c a L z)⁻¹) := by
  filter_upwards [diff_near (fitted_smooth h),fitted_near h v] with z hz hv
  have hd := (hasFDerivAt_snd.mul hz.hasFDerivAt).sub_const (y.2 * fittedScale i c a L y)
  unfold along fittedDifference
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    show ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ v = v.2 from rfl]
  rw [along] at hv
  rw [hv]
  ring

end HD44.Six.Counts.SparseRank.TrialPoly
