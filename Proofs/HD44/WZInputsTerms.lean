import HD44.WZInputsDef
import HD44.WZSmall
import HD44.WZChartExp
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

open Envelope

namespace Inputs

variable {E : Type} {r : E → ℝ} {f g : ℝ → E → ℂ} {b : E → ℂ}

theorem small_add (hf : Small r f) (hg : Small r g) : Small r (fun h y => f h y + g h y) := by
  obtain ⟨sf,A,an,ha⟩ := hf
  obtain ⟨sg,B,bn,hb⟩ := hg
  refine ⟨sf.add sg,A+B,add_nonneg an bn,?_⟩
  filter_upwards [ha,hb] with h a c
  intro y
  exact (norm_add_le _ _).trans ((add_le_add (a y) (c y)).trans_eq (by ring))

theorem small_linear (rp : ∀ y, 1 ≤ r y) (s : ℝ) {C : ℝ} (cn : 0 ≤ C)
    (bd : ∀ y, ‖b y‖ ≤ C * r y) :
    Small r (fun h y => ((s*h:ℝ):ℂ) * b y) := by
  refine ⟨Sep.prod _ _ (slow_linear rp cn bd), |s| * C,by positivity,?_⟩
  exact Eventually.of_forall fun h y => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have a : r y ≤ r y ^ 2 := by nlinarith [rp y]
    apply (mul_le_mul_of_nonneg_left ((bd y).trans
      (mul_le_mul_of_nonneg_left a cn)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    ring

theorem small_quadratic (rp : ∀ y, 1 ≤ r y) (s : ℝ) {C : ℝ} (cn : 0 ≤ C)
    (bd : ∀ y, ‖b y‖ ≤ C * r y) :
    Small r (fun h y => ((s*h:ℝ):ℂ) * b y ^ 2 / 2) := by
  have slow := slow_linear rp cn bd
  have sep := (Sep.prod r (fun h => ((s*h:ℝ):ℂ)) slow).mul (Sep.space slow)
  have eq : (fun h y => ((s*h:ℝ):ℂ) * b y ^ 2 / 2) =
      (fun h y => ((s*h:ℝ):ℂ) * b y * b y * (2:ℂ)⁻¹) := by
    funext h y
    ring
  refine ⟨eq.symm ▸ sep.mul (Sep.time r (fun _ => (2:ℂ)⁻¹)), |s| * C^2/2,by positivity,?_⟩
  exact Eventually.of_forall fun h y => by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_mul,Complex.norm_ofNat]
    have p := pow_le_pow_left₀ (norm_nonneg _) (bd y) 2
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p
      (mul_nonneg (abs_nonneg s) (abs_nonneg h))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring

theorem chart_sep (kp : 0 < κ) (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (u : I → Bool) (d : ℝ → TrialPoly.Arr p) :
    Sep (rad I) (fun h y => chartExp Y q t I (canonicalTilt Y I (selectSigns I u) κ y.1) y.2 (d h)) := by
  let s := selectSigns I u
  let a (h : ℝ) (j : I) : ℂ := -((TrialPoly.chart Y q t j (d h) - boundAt (trim Y) q t j : ℝ):ℂ)
  let b (j : I) (y : (I → ℝ) × (I → ℝ)) := Uniform.Cubic.pair (canonicalTilt Y I s κ y.1 j) (y.2 j)
  refine ⟨I, inferInstance, a, b, fun j => slow_linear (rad_one I)
    (by positivity : 0 ≤ 2/κ+1) (fun y => ChartTaylor.pair_bound kp Y I s y.1 y.2 j),?_⟩
  intro h y
  simp only [chartExp,←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  simp only [a,b,s,neg_mul]
  rw [mul_comm]

theorem chart_small (kp : 0 < κ) (ctrl : Tilt.Central n (trim Y) q η T t)
    (I : Finset (Fin p)) (u : I → Bool) (i l : Fin n) (s w : ℝ)
    {a : ℝ → ℝ} (ta : Tendsto a (𝓝 (0:ℝ)) (𝓝 0)) {K : ℝ} (kn : 0 ≤ K)
    (ha : ∀ᶠ h in 𝓝 (0:ℝ), |a h| ≤ K * |h|) :
    Small (rad I) (fun h y => chartExp Y q t I (canonicalTilt Y I (selectSigns I u) κ y.1) y.2
      (a h • (s^2 • shiftArr Y i + w^2 • shiftArr Y l))) := by
  obtain ⟨C,cn,hc⟩ := chart_bound kp ctrl I u i l s w
  refine ⟨chart_sep kp Y q t I u _, C*K, mul_nonneg cn kn, ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ta.eventually hc,ha] with h hh hb
  intro y
  have rp := rad_one I y
  have r2 : rad I y ≤ rad I y ^ 2 := by nlinarith
  refine (hh y.1 y.2).trans ?_
  rw [mul_assoc C K]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb cn) r2 (zero_le_one.trans rp)
    (mul_nonneg cn (mul_nonneg kn (abs_nonneg _)))

end Inputs

end HD44.Six.Counts.SparseRank.Tiles
