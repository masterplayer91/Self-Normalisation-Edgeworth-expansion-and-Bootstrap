import HD44.XGProbeDef
import HD44.WZChartExpId
import HD44.XCSmooth
import HD44.WZScalarDef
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

open Tiles (QuadraticExp)
open Tiles.ChartTaylor (rem rem_zero quadratic_direction paired_sum)
namespace ChartTaylor
theorem shiftP_id (n : ℕ) [NeZero n] (F : Mat p) (q t : ℝ) (ht : On θ I) (v : I → ℝ) (i : Vec p) :
    shiftP n F q t I θ v i =
      -(∑ j : I, Uniform.Cubic.pair (θ j) (v j) *
        ((fderiv ℝ (chart n F q t j) 0 (shiftArr n i) : ℝ):ℂ)) := by
  rw [shiftP]
  exact congrArg Neg.neg (paired_sum ht v (fun j =>
    fderiv ℝ (chart n F q t j) 0 (shiftArr n i)))

theorem shiftQ_id (n : ℕ) [NeZero n] (F : Mat p) (q t : ℝ) (ht : On θ I) (v : I → ℝ) (i l : Vec p) :
    shiftQ n F q t I θ v i l =
      -(∑ j : I, Uniform.Cubic.pair (θ j) (v j) *
        ((iteratedFDeriv ℝ 2 (chart n F q t j) 0
          ![shiftArr n i,shiftArr n l] : ℝ):ℂ)) / 2 := by
  rw [shiftQ]
  exact congrArg (fun a : ℂ => -a / 2) (paired_sum ht v (fun j =>
    iteratedFDeriv ℝ 2 (chart n F q t j) 0 ![shiftArr n i,shiftArr n l]))

theorem rem_id (n : ℕ) [NeZero n] (F : Mat p) (q t : ℝ) (ht : On θ I) (v : I → ℝ)
    (i l : Vec p) (h k r : ℝ) :
    (chartExp n F q t I θ v (r • (h^2 • shiftArr n i + k^2 • shiftArr n l)) -
      ((r:ℂ) * ((h:ℂ)^2 * shiftP n F q t I θ v i + (k:ℂ)^2 * shiftP n F q t I θ v l) +
      (r:ℂ)^2 * ((h:ℂ)^4 * shiftQ n F q t I θ v i i +
        (h:ℂ)^2 * (k:ℂ)^2 * (shiftQ n F q t I θ v i l + shiftQ n F q t I θ v l i) +
        (k:ℂ)^4 * shiftQ n F q t I θ v l l))) / (r:ℂ)^2 =
      ∑ j : I, -Uniform.Cubic.pair (θ j) (v j) *
        (rem (chart n F q t j) (h^2 • shiftArr n i + k^2 • shiftArr n l) r : ℂ) := by
  simp only [chartExp,shiftP_id n F q t ht,shiftQ_id n F q t ht,←sum_neg_distrib,sum_div,
    mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [rem,quadratic_direction,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

end ChartTaylor

theorem chartExp_zero (n : ℕ) [NeZero n] (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (θ : Vec p) (v : I → ℝ) :
    chartExp n F q t I θ v 0 = 0 := by
  simp [chartExp]

theorem chart_expansion (ctrl : Tilt.Central n (rowsOf F) q η T t) (ht : On θ I) (v : I → ℝ)
    (i l : Vec p) (h k : ℝ) :
    QuadraticExp (fun r => chartExp n F q t I θ v (r • (h^2 • shiftArr n i + k^2 • shiftArr n l)))
      ((h:ℂ)^2 * shiftP n F q t I θ v i + (k:ℂ)^2 * shiftP n F q t I θ v l)
      ((h:ℂ)^4 * shiftQ n F q t I θ v i i +
        (h:ℂ)^2 * (k:ℂ)^2 * (shiftQ n F q t I θ v i l + shiftQ n F q t I θ v l i) +
        (k:ℂ)^4 * shiftQ n F q t I θ v l l) := by
  unfold QuadraticExp
  simp_rw [ChartTaylor.rem_id n F q t ht]
  have pt (j : I) := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
    (rem_zero (chart_smooth ctrl j)
      (h^2 • shiftArr n i + k^2 • shiftArr n l))
  have lim := tendsto_finset_sum (s:=univ) fun j _ =>
    (pt j).const_mul (-Uniform.Cubic.pair (θ j) (v j))
  simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero,sum_const_zero] using
    lim.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))

namespace ChartTaylor

theorem chart_local (ctrl : Tilt.Central n (rowsOf F) q η T t) (d : TrialPoly.Arr p) (j : Fin p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0:ℝ),
      |chart n F q t j (h • d) - chart n F q t j 0| ≤ C * |h| := by
  have dh : DifferentiableAt ℝ (fun h : ℝ => h • d) 0 := by fun_prop
  have dc : DifferentiableAt ℝ (chart n F q t j) ((0:ℝ) • d) := by
    rw [zero_smul]
    exact (chart_smooth ctrl j).differentiableAt (by simp)
  obtain ⟨c,hc⟩ := (dc.comp 0 dh).isBigO_sub.bound
  refine ⟨|c|,abs_nonneg _,?_⟩
  filter_upwards [hc] with h hh
  simp only [Function.comp_apply,zero_smul,sub_zero,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))


end ChartTaylor
end HD44.Six.Counts.SparseRank.Pop
