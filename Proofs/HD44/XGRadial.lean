import HD44.XGScale
import HD44.XCRadialSecond
import HD44.WZScatter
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

open TrialPoly (Arr)
theorem restrictComplex (I : Finset (Fin p)) (f : Fin p → ℂ) (hf : ∀ i, i ∉ I → f i = 0) :
    (∑ i,f i) = ∑ i : I,f i := by
  rw [show (∑ i,f i) = ∑ i ∈ I,f i from
    (sum_subset (subset_univ I) (fun i _ hi => hf i hi)).symm,
    ←Finset.sum_attach I f,Finset.attach_eq_univ]

theorem radial_shift (n : ℕ) (F : Mat p) :
    ∑ l, shiftArr n (rowsOf F l) = radial n F := by
  funext j
  simp [Finset.sum_apply,shiftArr,radial,gram,mul_sum]

theorem radial_hess (n : ℕ) (F : Mat p) (f : Arr p → ℝ) :
    ∑ l, ∑ m, iteratedFDeriv ℝ 2 f 0 ![shiftArr n (rowsOf F l),shiftArr n (rowsOf F m)] =
    iteratedFDeriv ℝ 2 f 0 ![radial n F,radial n F] := by
  simp only [Tiles.mixed_expand,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [←radial_shift n F,Finset.sum_apply,sum_mul]
  simp only [mul_sum]
  conv_lhs =>
    arg 2; ext l; rw [sum_comm]
  rw [sum_comm]

theorem radial_P (std : standardRows P) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T t) (ht : On θ I) (v : I → ℝ) :
    (∑ l, shiftP n F q t I θ v (rowsOf F l)) =
       -(boundary I θ v (cut n (rowsOf F) q t))/2 := by
  simp only [shiftP,sum_neg_distrib]
  rw [sum_comm]
  simp only [←mul_sum,←Complex.ofReal_sum,←map_sum,radial_shift,radial_first std fac cen]
  rw [restrictComplex I _ (fun j hj => by simp [ht j hj,extendI,hj,Uniform.Cubic.pair])]
  simp only [boundary,extendI,dif_pos (Subtype.property _),neg_div,sum_div,Complex.ofReal_div,Complex.ofReal_ofNat,
    mul_div_assoc]

theorem radial_Q (std : standardRows P) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T t) (ht : On θ I) (v : I → ℝ) :
    (∑ l,∑ m, shiftQ n F q t I θ v (rowsOf F l) (rowsOf F m)) =
       boundary I θ v (cut n (rowsOf F) q t)/8 := by
  simp only [shiftQ,←sum_div,sum_neg_distrib]
  conv_lhs =>
    arg 1; arg 1; arg 2; ext l; rw [sum_comm]
  rw [sum_comm]
  simp only [←mul_sum,←Complex.ofReal_sum,radial_hess,radial_second std fac cen]
  rw [restrictComplex I _ (fun j hj => by simp [ht j hj,extendI,hj,Uniform.Cubic.pair])]
  simp only [boundary,extendI,dif_pos (Subtype.property _),sum_div,←sum_neg_distrib]
  exact sum_congr rfl fun j _ => by push_cast; ring

end HD44.Six.Counts.SparseRank.Pop
