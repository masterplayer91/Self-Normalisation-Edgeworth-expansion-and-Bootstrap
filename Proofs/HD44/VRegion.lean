import HD44.VRegionPoint
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log small_order)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {F : Fin p → Cubic p}
variable {N A L R : ℝ} {Y : Correction.Faces n p} {a s θ : Vec p} {I : Finset (Fin p)}
open Uniform.Cubic (On dir_l1_general inside pair)
open Counts.SparseRank (popLinear)

theorem region_projection (norm : ∀ j,(F j).Normalized n P A)
    (hf : ∀ j,Y j = (F j).face) (ha : ∀ j,(F j).const = a j) (rn : 0 ≤ R) (ln : 0 ≤ L)
    (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (room : (L+1)*A*R^3 ≤ Dsize n p) {X : Rows n p} (hx : X ∈ region n F R) :
    |∑ j, θ j*(Y j X - a j)| ≤ (I.card:ℝ)*Dsize n p := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have ap := zero_le_one.trans (norm 0).one
  have m := region_faces norm hf ha rn X hx
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ =>
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (m j) (abs_nonneg (θ j)))).trans ?_)
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (Uniform.Cubic.l1_tilt ht tp ln)
    (by positivity : 0 ≤ A*R^3/√(Dsize n p))).trans ?_
  have sp := Real.sqrt_pos.mpr dp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left room (Nat.cast_nonneg I.card))
  exact le_of_eq (by field_simp;ring)

/-- The modulus removes the imaginary frequency. The residual cubic shift
costs at most one logarithmic dimension per active coordinate. -/
theorem region_inside (norm : ∀ j,(F j).Normalized n P A)
    (hf : ∀ j,Y j = (F j).face) (ha : ∀ j,(F j).const = a j) (rn : 0 ≤ R) (ln : 0 ≤ L)
    (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (room : (L+1)*A*R^3 ≤ Dsize n p) {X : Rows n p} (hx : X ∈ region n F R)
    (s : Vec p) (v : I → ℝ) :
    ‖inside I θ (point Y a s X) v‖ ≤
      exp ((I.card:ℝ)*Dsize n p) * exp (sumScore n (fun j => s j*θ j) X) := by
  have eq : ‖inside I θ (point Y a s X) v‖ =
      exp (∑ j, θ j * point Y a s X j) := by simp [inside,Uniform.Cubic.pair,Complex.norm_exp]
  rw [eq,←exp_add,exp_le_exp]
  simp only [point,mul_sub,sum_sub_distrib,popWave_numerator]
  rw [popWave_score (θ:=fun j => s j*θ j) (fun _ => rfl)]
  unfold sumScore
  have h := (neg_le_abs _).trans (region_projection norm hf ha rn ln ht tp room hx)
  simp only [mul_sub,sum_sub_distrib] at h
  linarith only [h]

theorem region_transform (norm : ∀ j,(F j).Normalized n P A)
    (hf : ∀ j,Y j = (F j).face) (ha : ∀ j,(F j).const = a j) (rn : 0 ≤ R) (ln : 0 ≤ L)
    (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (upper : Z (P:Measure (Vec p)) (score n (fun j => s j*θ j)) ^ n ≤ exp (N*I.card*Dsize n p))
    (room : (L+1)*A*R^3 ≤ Dsize n p) (v : I → ℝ) :
    ‖transform P Y a (region n F R) s θ I v‖ ≤ exp ((N+1)*((I.card:ℝ)*Dsize n p)) := by
  let W := (I.card:ℝ)*Dsize n p
  let d : Vec p := fun j => s j*θ j
  have maj := ((sumScore_bdd n d).ex.int (sample P n)).const_mul (exp W)
  have meas : MeasurableSet (region n F R) := fullBase_meas ..
  unfold transform
  refine (norm_integral_le_of_norm_le maj.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem meas] with X hx
    exact region_inside norm hf ha rn ln ht tp room hx s v
  · refine (setIntegral_le_integral maj (ae_of_all _ (fun _ =>
      mul_nonneg (exp_nonneg _) (exp_nonneg _)))).trans ?_
    rw [integral_const_mul]
    change exp W * Z (sample P n) (sumScore n d) ≤ _
    rw [sumScore_Z]
    refine (mul_le_mul_of_nonneg_left upper (exp_nonneg W)).trans_eq ?_
    rw [←exp_add]
    unfold W
    congr 1; ring

end HD44.Six.Osc.Retain
