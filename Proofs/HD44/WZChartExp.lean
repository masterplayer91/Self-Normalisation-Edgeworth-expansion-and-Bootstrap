import HD44.WZChartExpId
import HD44.WZScalarDef
import HD44.WYScale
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

open Uniform.Cubic (selectSigns len len_sq)
variable {κ : ℝ}

theorem chart_zero (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (θ : Vec p) (v : I → ℝ) :
    chartExp Y q t I θ v 0 = 0 := by
  simp [chartExp,TrialPoly.chart_center]

theorem chart_expansion (ctrl : Tilt.Central n (trim Y) q η T t) (ht : On θ I) (v : I → ℝ)
    (i l : Fin n) (h k : ℝ) :
    QuadraticExp (fun r => chartExp Y q t I θ v (r • (h^2 • shiftArr Y i + k^2 • shiftArr Y l)))
      ((h:ℂ)^2 * shiftP Y q t I θ v i + (k:ℂ)^2 * shiftP Y q t I θ v l)
      ((h:ℂ)^4 * shiftQ Y q t I θ v i i +
        (h:ℂ)^2 * (k:ℂ)^2 * (shiftQ Y q t I θ v i l + shiftQ Y q t I θ v l i) +
        (k:ℂ)^4 * shiftQ Y q t I θ v l l) := by
  unfold QuadraticExp
  simp_rw [ChartTaylor.rem_id Y q t ht]
  have pt (j : I) := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
    (ChartTaylor.rem_zero (ChartTaylor.chart_smooth_zero ctrl j)
      (h^2 • shiftArr Y i + k^2 • shiftArr Y l))
  have lim := tendsto_finset_sum (s:=univ) fun j _ =>
    (pt j).const_mul (-Uniform.Cubic.pair (θ j) (v j))
  simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero,sum_const_zero] using
    lim.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))

namespace ChartTaylor

theorem chart_local (ctrl : Tilt.Central n (trim Y) q η T t) (d : TrialPoly.Arr p) (j : Fin p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0:ℝ),
      |TrialPoly.chart Y q t j (h • d) - boundAt (trim Y) q t j| ≤ C * |h| := by
  have dh : DifferentiableAt ℝ (fun h : ℝ => h • d) 0 := by fun_prop
  have dc : DifferentiableAt ℝ (TrialPoly.chart Y q t j) ((0:ℝ) • d) := by
    rw [zero_smul]
    exact (chart_smooth_zero ctrl j).differentiableAt (by simp)
  obtain ⟨c,hc⟩ := (dc.comp 0 dh).isBigO_sub.bound
  refine ⟨|c|,abs_nonneg _,?_⟩
  filter_upwards [hc] with h hh
  simp only [Function.comp_apply,zero_smul,TrialPoly.chart_center,sub_zero,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

theorem pair_bound (kp : 0 < κ) (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p)
    (x v : I → ℝ) (j : I) :
    ‖Uniform.Cubic.pair (canonicalTilt Y I s κ x j) (v j)‖ ≤
      (2/κ+1) * (1 + len I x + len I v) := by
  let θ := canonicalTilt Y I s κ x
  have xp : 0 ≤ len I x := sqrt_nonneg _
  have vp : 0 ≤ len I v := sqrt_nonneg _
  have xb : |θ j| ≤ 2/κ * len I x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,len_sq]
    exact (single_le_sum (f:=fun i => θ i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j.val)).trans
      (canonicalTilt_control Y I s κ x).2
  have vb : |v j| ≤ len I v := by
    apply le_of_sq_le_sq _ vp
    rw [sq_abs,len_sq]
    exact single_le_sum (f:=fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  unfold Uniform.Cubic.pair
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add xb vb).trans ?_
  have bp : 0 ≤ 2/κ := by positivity
  linarith only [xp,vp,bp,mul_nonneg bp vp]

end ChartTaylor

theorem chart_bound (kp : 0 < κ) (ctrl : Tilt.Central n (trim Y) q η T t)
    (I : Finset (Fin p)) (u : I → Bool) (i l : Fin n) (s t' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0:ℝ), ∀ x v : I → ℝ,
      ‖chartExp Y q t I (canonicalTilt Y I (selectSigns I u) κ x) v
        (h • (s^2 • shiftArr Y i + t'^2 • shiftArr Y l))‖ ≤
        C * |h| * (1 + len I x + len I v) := by
  let d := s^2 • shiftArr Y i + t'^2 • shiftArr Y l
  choose C cn hc using ChartTaylor.chart_local ctrl d
  refine ⟨(2/κ+1) * (∑ j : I, C j),mul_nonneg (by positivity) (sum_nonneg fun _ _ => cn _),?_⟩
  filter_upwards [eventually_all.mpr hc] with h hh
  intro x v
  rw [chartExp,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum,sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (ChartTaylor.pair_bound kp Y I (selectSigns I u) x v j)
    (hh j) (abs_nonneg _) ((norm_nonneg _).trans
      (ChartTaylor.pair_bound kp Y I (selectSigns I u) x v j))).trans_eq (by ring)

end HD44.Six.Counts.SparseRank.Tiles
