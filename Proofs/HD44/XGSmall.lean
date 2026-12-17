import HD44.XGWave
import HD44.XGChart
import HD44.WZInputs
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

open Uniform.Cubic (len_sq)
open Tiles (rad rad_one)
namespace ChartTaylor
theorem pair_bound (kp : 0 < κ) (P : RowLaw p) (I : Finset (Fin p)) (s : Vec p)
    (x v : I → ℝ) (j : I) :
    ‖Uniform.Cubic.pair (canonicalTilt P I s κ x j) (v j)‖ ≤
      (2/κ+1) * (1 + len I x + len I v) := by
  let θ := canonicalTilt P I s κ x
  have xp : 0 ≤ len I x := sqrt_nonneg _
  have vp : 0 ≤ len I v := sqrt_nonneg _
  have xb : |θ j| ≤ 2/κ * len I x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,len_sq]
    exact (single_le_sum (f:=fun i => θ i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j.val)).trans
      (canonicalTilt_control P I s κ x).2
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

theorem chart_bound (P : RowLaw p) (kp : 0 < κ) (ctrl : Tilt.Central n (rowsOf F) q η T t)
    (I : Finset (Fin p)) (u : I → Bool) (i l : Vec p) (s t' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0:ℝ), ∀ x v : I → ℝ,
      ‖chartExp n F q t I (canonicalTilt P I (selectSigns I u) κ x) v
        (h • (s^2 • shiftArr n i + t'^2 • shiftArr n l))‖ ≤
        C * |h| * (1 + len I x + len I v) := by
  let d := s^2 • shiftArr n i + t'^2 • shiftArr n l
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
  exact (mul_le_mul (ChartTaylor.pair_bound kp P I (selectSigns I u) x v j)
    (hh j) (abs_nonneg _) ((norm_nonneg _).trans
      (ChartTaylor.pair_bound kp P I (selectSigns I u) x v j))).trans_eq (by ring)



theorem amp_bound (kp : 0 < κ) (P : RowLaw p) (I : Finset (Fin p)) (u : I → Bool) (i : Vec p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : I → ℝ,
      ‖amp I (selectSigns I u) (canonicalTilt P I (selectSigns I u) κ x) v i‖ ≤
        C * (1+len I x+len I v) := by
  refine ⟨(2/κ+1) * ∑ j : I, |i j|,by positivity,?_⟩
  intro x v
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,select_abs,one_mul]
  exact (mul_le_mul_of_nonneg_right (ChartTaylor.pair_bound kp P I (selectSigns I u) x v j)
    (abs_nonneg _)).trans_eq (by ring)
open Tiles.Envelope Tiles.Inputs

theorem chart_sep (kp : 0 < κ) (n : ℕ) [NeZero n] (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p))
    (u : I → Bool) (d : ℝ → TrialPoly.Arr p) :
    Sep (rad I) (fun h y => chartExp n F q t I (canonicalTilt P I (selectSigns I u) κ y.1) y.2 (d h)) := by
  let s := selectSigns I u
  let a (h : ℝ) (j : I) : ℂ := -((chart n F q t j (d h) - chart n F q t j 0 : ℝ):ℂ)
  let b (j : I) (y : (I → ℝ) × (I → ℝ)) := Uniform.Cubic.pair (canonicalTilt P I s κ y.1 j) (y.2 j)
  refine ⟨I, inferInstance, a, b, fun j => slow_linear (rad_one I)
    (by positivity : 0 ≤ 2/κ+1) (fun y => ChartTaylor.pair_bound kp P I s y.1 y.2 j),?_⟩
  intro h y
  simp only [chartExp,←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  simp only [a,b,s,neg_mul]
  rw [mul_comm]

theorem chart_small (P : RowLaw p) (kp : 0 < κ) (ctrl : Tilt.Central n (rowsOf F) q η T t)
    (I : Finset (Fin p)) (u : I → Bool) (i l : Vec p) (s w : ℝ)
    {a : ℝ → ℝ} (ta : Tendsto a (𝓝 (0:ℝ)) (𝓝 0)) {K : ℝ} (kn : 0 ≤ K)
    (ha : ∀ᶠ h in 𝓝 (0:ℝ), |a h| ≤ K * |h|) :
    Small (rad I) (fun h y => chartExp n F q t I (canonicalTilt P I (selectSigns I u) κ y.1) y.2
      (a h • (s^2 • shiftArr n i + w^2 • shiftArr n l))) := by
  obtain ⟨C,cn,hc⟩ := chart_bound P kp ctrl I u i l s w
  refine ⟨chart_sep kp n P F q t I u _, C*K, mul_nonneg cn kn, ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ta.eventually hc,ha] with h hh hb
  intro y
  have rp := rad_one I y
  have r2 : rad I y ≤ rad I y ^ 2 := by nlinarith
  refine (hh y.1 y.2).trans ?_
  rw [mul_assoc C K]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb cn) r2 (zero_le_one.trans rp)
    (mul_nonneg cn (mul_nonneg kn (abs_nonneg _)))

theorem probe_small (P : RowLaw p) (kp : 0 < κ) (cen : Tilt.Central n (rowsOf F) q η T t)
    (I : Finset (Fin p)) (u : I → Bool) (i l : Vec p) (s w : ℝ) :
    Tiles.Envelope.Small (rad I) (fun h y => probeArg n P F q t I κ i l (s*h) (w*h) u y) := by
  obtain ⟨A,an,ha⟩ := amp_bound kp P I u i
  obtain ⟨B,bn,hb⟩ := amp_bound kp P I u l
  have ta : Tendsto (fun h : ℝ => h^2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using
      (show Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  have hc : ∀ᶠ h in 𝓝 (0:ℝ), |h^2| ≤ 1 * |h| := by
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1),lt_mem_nhds (by norm_num : (-1:ℝ)<0)]
      with h hp hn
    have z := (abs_lt.mpr ⟨hn,hp⟩).le
    rw [abs_pow,sq,one_mul]
    exact mul_le_of_le_one_right (abs_nonneg h) z
  have eq (h : ℝ) : (s*h)^2 • shiftArr n i + (w*h)^2 • shiftArr n l =
      h^2 • (s^2 • shiftArr n i + w^2 • shiftArr n l) := by
    rw [smul_add,smul_smul,smul_smul,mul_pow,mul_pow,mul_comm (s^2),mul_comm (w^2)]
  simp only [probeArg,eq]
  exact small_add (small_add (small_linear (rad_one I) s an (fun y => ha y.1 y.2))
    (small_linear (rad_one I) w bn (fun y => hb y.1 y.2)))
    (chart_small P kp cen I u i l s w ta zero_le_one hc)


end HD44.Six.Counts.SparseRank.Pop
