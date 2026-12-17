import HD44.WXPolarRow
import HD44.WXDef
import HD44.WXDiffStep
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
variable {a v : Fin n → ℂ} {u : Fin n → ℝ} {r : ℝ}

theorem generating_average (hv : ν = W₁ ∨ ν = W₂) (a v : Fin n → ℂ) :
    generating ν a v =
      (average (ν:Measure ℝ) (fun i => fittedX (a i)) (fun i => fittedY (v i)) 0 0 +
       average (ν:Measure ℝ) (-(fun i => fittedX (a i))) (fun i => fittedY (v i)) (-0) 0)/2 := by
  let f := fun w : Vec n => Complex.exp
    ((∑ i,a i * (w i:ℂ)) + ∑ i,v i * ((w i:ℂ)^2-1))
  let g := fun w : Vec n => Complex.exp
    (-(∑ i,a i * (w i:ℂ)) + ∑ i,v i * ((w i:ℂ)^2-1))
  have fi : Integrable f (sample ν n) := SlotDiff.continuous_int hv (by unfold f; fun_prop)
  have gi : Integrable g (sample ν n) := SlotDiff.continuous_int hv (by unfold g; fun_prop)
  simp only [Uniform.Cubic.Weighted.average,Pi.zero_apply,Pi.neg_apply,neg_zero,add_zero,
    sum_add_distrib,sum_neg_distrib,fittedX,fittedY]
  change generating ν a v = ((∫ w,f w ∂sample ν n)+(∫ w,g w ∂sample ν n))/2
  rw [generating,←integral_add fi gi,←integral_div]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [f,g]
  rw [Complex.cosh, Complex.exp_add, Complex.exp_add]
  ring

theorem fitted_polarized (hv : ν = W₁ ∨ ν = W₂)
    (up : ∀ i,0 < u i) (ax : ∀ i,4*‖a i‖ ≤ u i) (vy : ∀ i,17*‖v i‖ ≤ u i^2)
    (rp : 0 < r) (ru : r ≤ 1) (h3 : 128*(∑ i,u i^3) ≤ r)
    (h6 : 128*(∑ i,u i^6) ≤ r^4) (hu : unitCost 1 * (∑ i,u i^6) ≤ 1) :
    ‖generating ν a v - fittedCumulant (Wild45.raw ν 4) a v‖ ≤
      exp (∑ i,a i^2/2).re * ((exp 4+keepCost)*(unitCost 1 * (∑ i,u i^6) + r^4)) := by
  have row := fun i => fitted_row_graded hv (up i) (fitted_scale_half up ru h3 i) (ax i) (vy i)
  have h := polarized (ν:Measure ℝ) (X:=fun i => fittedX (a i)) (Y:=fun i => fittedY (v i))
    (Z:=0) (W:=0) (t:=fun i _ => u i) (u:=u) (e:=1)
    (fun i => (row i).1) (fun i => (row i).2) rp ru h3 h6 hu
  dsimp only [Pi.zero_apply] at h
  rw [← generating_average hv,fitted_even_array hv] at h
  simpa only [fun i => (fitted_row_coeff hv (a i) (v i)).1] using h

end HD44.Six.Counts.SparseRank.Tiles
