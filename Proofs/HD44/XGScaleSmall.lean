import HD44.XGScale
import HD44.XGSmall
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

open Tiles (rad rad_one)
open Tiles.Envelope Tiles.Inputs

/-- A polynomial change of parameter agrees to second order with sqrt(1+h). -/
def rootScale (h : ℝ) := 1+h/2-h^2/8

theorem small_factor {E : Type} {r : E → ℝ} {B : E → ℂ} {C : ℝ}
    (cn : 0 ≤ C) (bd : ∀ y, ‖B y‖ ≤ C*r y^2) {a : ℝ → ℂ} (ca : Continuous a) :
    Small r (fun h y => (h:ℂ) * a h * B y) := by
  have hb : Slow r B := by
    intro ε ep
    refine ⟨C/ε,by positivity,fun y => (bd y).trans ?_⟩
    have h := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (ε*r y^2))
    apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C/ε))
    field_simp; ring
  refine ⟨Sep.prod _ _ hb,(‖a 0‖+1)*C,by positivity,?_⟩
  filter_upwards [(ca.norm.continuousWithinAt (s:={(0:ℝ)}ᶜ) (x:=0)).eventually
    (gt_mem_nhds (lt_add_one (‖a 0‖)))] with h hh
  intro y
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hh.le (abs_nonneg h)) (bd y)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem scale_small (P : RowLaw p) (kp : 0 < κ) (F : Mat p) (c : ℝ) (I : Finset (Fin p))
    (u : I → Bool) (w : ℝ) :
    Small (rad I) (fun h y => scaleArg P F I κ c (rootScale (w*h)) u y) := by
  let s := selectSigns I u
  let L := canonicalTilt P I s κ
  let V (y : (I → ℝ) × (I → ℝ)) := Pop.variance F I s (L y.1) y.2
  let B (y : (I → ℝ) × (I → ℝ)) := boundary I (L y.1) y.2 c
  choose A an ha using fun l => amp_bound kp P I u (rowsOf F l)
  have bv (y : (I → ℝ) × (I → ℝ)) : ‖V y‖ ≤ (∑ l, A l ^ 2)*rad I y^2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro l _
    rw [norm_pow,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha l y.1 y.2) _
  have bb (y : (I → ℝ) × (I → ℝ)) :
      ‖B y‖ ≤ (∑ _j : I, (2/κ+1)*|c|)*rad I y^2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have l : rad I y ≤ rad I y^2 := by nlinarith [rad_one I y]
    have b := (ChartTaylor.pair_bound kp P I s y.1 y.2 j).trans
      (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2/κ+1))
    exact (mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans_eq (by ring)
  let D : ℝ → ℂ := fun h => w/2-(w:ℂ)^2*h/8
  let E : ℝ → ℂ := fun h => D h * ((rootScale (w*h):ℂ)+1)/2
  have eq : (fun h y => scaleArg P F I κ c (rootScale (w*h)) u y) =
      fun (h : ℝ) y => (h:ℂ)*E h*V y + (h:ℂ)*(-D h)*B y := by
    funext h y
    simp only [scaleArg,V,B,E,D,L,s,rootScale]
    push_cast
    ring
  rw [eq]
  exact small_add (small_factor (sum_nonneg fun _ _ => sq_nonneg _) bv
    (by unfold E D rootScale;fun_prop))
      (small_factor (sum_nonneg fun _ _ => by positivity) bb (by unfold D;fun_prop))

end HD44.Six.Counts.SparseRank.Pop
