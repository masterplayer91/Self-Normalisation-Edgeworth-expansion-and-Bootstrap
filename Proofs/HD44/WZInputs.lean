import HD44.WZInputsTerms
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
open Uniform.Cubic (selectSigns len)
variable {κ : ℝ}

open Inputs

theorem probe_small (kp : 0 < κ) (cen : Tilt.Central n (trim Y) q η T t)
    (I : Finset (Fin p)) (u : I → Bool) (i l : Fin n) (s w : ℝ) :
    Envelope.Small (rad I) (fun h y => probeArg Y q t I κ i l (s*h) (w*h) u y) := by
  obtain ⟨A,an,ha⟩ := amp_bound kp Y I u i
  obtain ⟨B,bn,hb⟩ := amp_bound kp Y I u l
  have ta : Tendsto (fun h : ℝ => h^2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using
      (show Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  have hc : ∀ᶠ h in 𝓝 (0:ℝ), |h^2| ≤ 1 * |h| := by
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1),lt_mem_nhds (by norm_num : (-1:ℝ)<0)]
      with h hp hn
    have z := (abs_lt.mpr ⟨hn,hp⟩).le
    rw [abs_pow,sq,one_mul]
    exact mul_le_of_le_one_right (abs_nonneg h) z
  have eq (h : ℝ) : (s*h)^2 • shiftArr Y i + (w*h)^2 • shiftArr Y l =
      h^2 • (s^2 • shiftArr Y i + w^2 • shiftArr Y l) := by
    rw [smul_add,smul_smul,smul_smul,mul_pow,mul_pow,mul_comm (s^2),mul_comm (w^2)]
  simp only [probeArg,eq]
  exact small_add (small_add (small_linear (rad_one I) s an (fun y => ha y.1 y.2))
    (small_linear (rad_one I) w bn (fun y => hb y.1 y.2)))
    (chart_small kp cen I u i l s w ta zero_le_one hc)

theorem diag_small (kp : 0 < κ) (cen : Tilt.Central n (trim Y) q η T t)
    (I : Finset (Fin p)) (u : I → Bool) (i : Fin n) (s : ℝ) :
    Envelope.Small (rad I) (fun h y => diagArg Y q t I κ i (s*h) u y) := by
  obtain ⟨A,an,ha⟩ := amp_bound kp Y I u i
  have ta : Tendsto (fun h : ℝ => s*h) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) from tendsto_id).const_mul s
  have hc : ∀ᶠ h in 𝓝 (0:ℝ), |s*h| ≤ |s| * |h| := Eventually.of_forall fun h => (abs_mul _ _).le
  have ch := chart_small kp cen I u i i 1 0 ta (abs_nonneg s) hc
  simp only [one_pow,one_smul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul,add_zero] at ch
  exact small_add (small_quadratic (rad_one I) s an (fun y => ha y.1 y.2)) ch

end HD44.Six.Counts.SparseRank.Tiles
