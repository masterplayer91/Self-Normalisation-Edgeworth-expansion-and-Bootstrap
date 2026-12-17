import HD44.WZChartExpDef
import HD44.TrialPolyActual
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {ι : Type} [Fintype ι]
open Uniform.Cubic (On extendI)
variable {Y : Rows n p} {q t η T : ℝ} {I : Finset (Fin p)} {θ : Vec p}
open scoped ContDiff

namespace ChartTaylor

def rem (f : TrialPoly.Arr p → ℝ) (d : TrialPoly.Arr p) (r : ℝ) :=
  (f (r • d) - f 0 - (r * fderiv ℝ f 0 d +
    r^2 * (iteratedFDeriv ℝ 2 f 0 ![d,d] / 2))) / r^2

theorem rem_zero {f : TrialPoly.Arr p → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (d : TrialPoly.Arr p) : Tendsto (rem f d) (𝓝 0) (𝓝 0) := by
  let g : ℝ →L[ℝ] TrialPoly.Arr p := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  have h : ContDiffAt ℝ ((2:ℕ) : WithTop ℕ∞) f (g 0) := by
    rw [map_zero]
    exact hf.of_le (by change ((2:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)
  have hc := h.comp 0 g.contDiff.contDiffAt
  obtain ⟨U,op,xu,hU⟩ := h.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hU
  have og := op.preimage g.continuous
  obtain ⟨e,ep,he⟩ := Metric.mem_nhds_iff.mp (og.mem_nhds (show (0:ℝ) ∈ g ⁻¹' U from xu))
  have hB : ContDiffOn ℝ ((2:ℕ) : WithTop ℕ∞) (f ∘ g) (Metric.ball 0 e) :=
    hU.comp g.contDiff.contDiffOn he
  have bo := (Metric.isOpen_ball (x:=(0:ℝ)) (ε:=e))
  have mem := Metric.mem_ball_self (x:=(0:ℝ)) ep
  have lim := Real.taylor_tendsto (convex_ball (0:ℝ) e) mem hB
  rw [nhdsWithin_eq_nhds.mpr (bo.mem_nhds mem)] at lim
  have id (k : ℕ) (hk : k ≤ 2) : iteratedDerivWithin k (f ∘ g) (Metric.ball 0 e) 0 =
      iteratedFDeriv ℝ k f 0 (fun _ => d) := by
    have kc : ContDiffAt ℝ (k:ℕ) f (g 0) := h.of_le (by exact_mod_cast hk)
    have kg := kc.comp 0 g.contDiff.contDiffAt
    have h1 := g.iteratedFDerivWithin_comp_right (x:=0) hU op.uniqueDiffOn og.uniqueDiffOn xu
      (i:=k) (by exact_mod_cast hk)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv og.uniqueDiffOn kg xu,
        iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn kc xu] at h1
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv bo.uniqueDiffOn kg mem,h1,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero]
    simp only [show g 1 = d by simp [g]]
  apply lim.congr'
  filter_upwards with r
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,id 1 (by decide),
      id 2 le_rfl,iteratedFDeriv_one_apply]
  have dup : (fun _ : Fin 2 => d) = ![d,d] := by funext i; fin_cases i <;> rfl
  rw [dup,Function.comp_apply,Function.comp_apply,map_zero]
  change (f (r • d) - _) / _ = _
  norm_num [Nat.factorial,smul_eq_mul,rem]
  ring

theorem chart_smooth_zero (ctrl : Tilt.Central n (trim Y) q η T t) (j : Fin p) :
    ContDiffAt ℝ ∞ (TrialPoly.chart Y q t j) 0 :=
  TrialPoly.chart_smooth (by funext i l; simp [scatterAt]) ctrl j

theorem quadratic_direction (f : TrialPoly.Arr p → ℝ) (x y : TrialPoly.Arr p) (h k : ℝ) :
    iteratedFDeriv ℝ 2 f 0 ![h^2 • x + k^2 • y,h^2 • x + k^2 • y] =
    h^4 * iteratedFDeriv ℝ 2 f 0 ![x,x] +
    h^2*k^2 * (iteratedFDeriv ℝ 2 f 0 ![x,y] + iteratedFDeriv ℝ 2 f 0 ![y,x]) +
    k^4 * iteratedFDeriv ℝ 2 f 0 ![y,y] := by
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end ChartTaylor

end HD44.Six.Counts.SparseRank.Tiles
