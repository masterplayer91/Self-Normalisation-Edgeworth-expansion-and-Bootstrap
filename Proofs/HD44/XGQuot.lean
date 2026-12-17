import HD44.XGWave
import HD44.WZQuotLimit
import HD44.WZQuotFactors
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

open Tiles (rad GoodMass fullMass mass_limit stencil4 stencil33 st4_mul st33_mul)
open Tiles
theorem probeWave_cont (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Vec p) (h k : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (probeWave n P F q t I κ i l h k u)) := by
  have ct := (canonicalTilt P I (selectSigns I u) κ).continuous
  unfold Function.uncurry probeWave
  apply Continuous.mul (gaussianWave_cont ..)
  apply Complex.continuous_exp.comp
  unfold Uniform.Cubic.pair
  fun_prop

theorem quot4_cont (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Vec p) (h : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (quot4 n P F q t I κ i h u)) := by
  unfold Function.uncurry quot4
  simp_rw [StencilMass.four]
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (probeWave_cont ..))

theorem quot33_cont (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Vec p) (h : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (quot33 n P F q t I κ i l h u)) := by
  unfold Function.uncurry quot33
  simp_rw [StencilMass.paired]
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (probeWave_cont ..))


theorem probeWave_exp (n : ℕ) [NeZero n] (std : standardRows P) (fac : Factor P F)
    (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i l : Vec p) (h k : ℝ) (u : I → Bool) (x v : I → ℝ) :
    Pop.probeWave n P F q t I κ i l h k u x v =
      Pop.gaussianWave P I κ u x v * Complex.exp (Pop.probeArg n P F q t I κ i l h k u (x,v)) := by
  unfold Pop.probeWave Pop.probeArg
  simp only [Pop.probeShift,Pop.amp,Pop.chartExp,chart_center n std fac,
    Uniform.Cubic.pair,Complex.ofReal_sum,sum_mul,mul_sum,←sum_neg_distrib,←sum_add_distrib]
  apply congrArg (fun z : ℂ => Pop.gaussianWave P I κ u x v * z)
  apply congrArg Complex.exp
  apply sum_congr rfl
  intro j _
  push_cast
  ring
theorem quot_limit (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (ne : I.Nonempty)
    (f : ℝ → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (g : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (F : (I → Bool) → ℝ → (I → ℝ) × (I → ℝ) → ℂ)
    (G : (I → Bool) → (I → ℝ) × (I → ℝ) → ℂ)
    (cf : ∀ h u, Continuous (Function.uncurry (f h u)))
    (ef : ∀ h u x v, f h u x v = gaussianWave P I κ u x v * F u h (x,v))
    (eg : ∀ u x v, g u x v = gaussianWave P I κ u x v * G u (x,v))
    (tm : ∀ u, Tiles.Envelope.Tame (rad I) (F u))
    (pt : ∀ u y, Tendsto (fun h => F u h y) (𝓝[≠] (0:ℝ)) (𝓝 (G u y)))
    (z : Vec p) :
    Tendsto (fun j => fullMass I z (f (mesh j))) atTop (𝓝 (fullMass I z g)) := by
  have lim := StencilMass.mesh_tends
  refine mass_limit n (fun j => f (mesh j)) g
    (Eventually.of_forall fun _ u => (cf _ u).measurable) ?_ ?_ z
  · obtain ⟨ε,ep,slack⟩ := gaussian_slack n kp law ne
    choose C cn bd using fun u => (tm u).major (pt u) ep
    obtain ⟨A,ba⟩ := slack (∑ u, C u)
    refine ⟨A,?_⟩
    filter_upwards [lim.eventually (eventually_all.mpr bd)] with h bh
    intro u
    rw [show f (mesh h) u = (fun x v => gaussianWave P I κ u x v * F u (mesh h) (x,v)) from
      funext fun x => funext (ef (mesh h) u x)]
    refine ba u (fun x v => F u (mesh h) (x,v)) ?_
    intro x v
    exact (bh u (x,v)).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (fun i _ => cn i) (mem_univ u)) (exp_pos _).le)
  · intro u x v
    simp only [ef,eg]
    exact ((pt u (x,v)).comp lim).const_mul _


end HD44.Six.Counts.SparseRank.Pop
