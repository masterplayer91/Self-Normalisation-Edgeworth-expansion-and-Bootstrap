import HD44.XGScaleSmall
import HD44.XGLimits
import HD44.XGScaleMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Tiles (GoodMass fullMass stencil22)
theorem scaleWave_cont (P : RowLaw p) (F : Mat p) (I : Finset (Fin p)) (κ c r : ℝ)
    (u : I → Bool) : Continuous (Function.uncurry (scaleWave P F I κ c r u)) := by
  unfold Function.uncurry scaleWave
  apply Continuous.mul (gaussianWave_cont ..)
  unfold scaleArg Pop.variance amp boundary Uniform.Cubic.pair
  fun_prop

theorem scale_good (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (ne : I.Nonempty) (n : ℕ) [NeZero n] (F : Mat p) (c w : ℝ) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), GoodMass n (scaleWave P F I κ c (rootScale (w*h))) ∧
      0 < rootScale (w*h) := by
  obtain ⟨ε,ep,ha⟩ := gaussian_slack n kp law ne
  obtain ⟨A,ba⟩ := ha 1
  have small (u : I → Bool) := (scale_small P kp F c I u w).exponential ep
  have rc : Continuous (fun h : ℝ => rootScale (w*h)) := by unfold rootScale;fun_prop
  have rp := (rc.continuousWithinAt (s:={(0:ℝ)}ᶜ) (x:=0)).eventually
    (lt_mem_nhds (by norm_num [rootScale] : 0 < rootScale (w*0)))
  filter_upwards [eventually_all.mpr small,rp] with h hh hr
  refine ⟨⟨fun u => (scaleWave_cont ..).measurable,A,?_⟩,hr⟩
  intro u x v
  exact ba u (fun x v => Complex.exp (scaleArg P F I κ c (rootScale (w*h)) u (x,v)))
    (fun x v => hh u (x,v)) x v

def quot22 (P : RowLaw p) (F : Mat p) (I : Finset (Fin p)) (κ c h : ℝ)
    (u : I → Bool) (x v : I → ℝ) : ℂ :=
  stencil22 (fun s => scaleWave P F I κ c (rootScale s) u x v) h

theorem quot22_cont (P : RowLaw p) (F : Mat p) (I : Finset (Fin p)) (κ c h : ℝ)
    (u : I → Bool) : Continuous (Function.uncurry (quot22 P F I κ c h u)) := by
  unfold Function.uncurry quot22
  simp_rw [Tiles.StencilMass.two]
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (scaleWave_cont ..))

theorem transfer22 (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (ne : I.Nonempty) (n : ℕ) [NeZero n] (c : ℝ) :
    (fun j => fullMass I (fun _ => c) (quot22 P F I κ c (mesh j))) =ᶠ[atTop]
      fun _ => 0 := by
  filter_upwards [Tiles.StencilMass.all22
    (P:=fun h => GoodMass n (scaleWave P F I κ c (rootScale h)) ∧ 0 < rootScale h)
    (scale_good kp law ne n F c)] with k hk
  unfold quot22
  rw [Tiles.mass22 n (fun s => scaleWave P F I κ c (rootScale s)) _ _ (fun s hs => (hk s hs).1),
    scale_mass kp law fac (hk (2*mesh k) (by simp)).2,
    scale_mass kp law fac (hk (mesh k) (by simp)).2,
    scale_mass kp law fac (hk 0 (by simp)).2]
  ring

end HD44.Six.Counts.SparseRank.Pop
