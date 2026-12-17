import HD44.XRNormalize
import HD44.XRRawDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


theorem exp_bound {x y z w : ℂ}
    (hx : ‖x‖ ≤ 2 * H * K) (hy : ‖y‖ ≤ 2 * H * K)
    (hz : ‖z‖ ≤ 2 * H * K) (hw : ‖w‖ ≤ 2 * H * K) :
    ‖x+y+z+w‖ ≤ 8 * H * K := by
  linarith only [norm_add_le x y,norm_add_le (x+y) z,norm_add_le (x+y+z) w,hx,hy,hz,hw]

theorem both_graded (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (hp : 1 ≤ H) (ha : ∑ j, ‖a j‖ ≤ H) (hb : ∑ s, ‖b s‖ ≤ H)
    (hu : rowCost M * H * mu n p ≤ 1/2) :
    ∃ t, RawGraded (P:Measure (Vec p)) (raw n a) (mark P n b 2) (mark P n b 3) (mark P n b 4)
      t (rowCost M * H * mu n p) (8 * H * cap n p) ∧
      Graded (P:Measure (Vec p)) (num P n a) (mark P n b 2) (mark P n b 3) (mark P n b 4)
      t (rowCost M * H * mu n p) (8 * H * cap n p) := by
  have hn := zero_lt_one.trans_le hp
  have rn := zero_lt_one.trans_le (rowCost_one mn)
  have mp := mu_pos (n:=n) (p:=p)
  have cp := cap_pos n p
  obtain ⟨α,ah,ae⟩ := coefficient_units hn.le ha
  obtain ⟨β,bh,be⟩ := coefficient_units hn.le hb
  let t (x : Vec p) := H * mu n p * rootBound M α β x
  obtain ⟨ci,cw⟩ := rootBound_moment mn mom ah bh
  have te (x) : t x^6 = (H * mu n p)^6 * rootBound M α β x^6 := mul_pow ..
  have ti : Integrable (fun x => t x^6) (P : Measure (Vec p)) := by
    simp_rw [te]
    exact ci.const_mul _
  have tw : (∫ x, t x^6 ∂(P : Measure (Vec p))) ≤ (rowCost M * H * mu n p)^6 := by
    simp_rw [te]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left cw (by positivity : 0 ≤ (H * mu n p)^6)).trans_eq (by ring)
  have tn (x) : 0 ≤ t x := mul_nonneg (by positivity) (zero_le_one.trans (rootBound_one mn _ _ x))
  have mv (x) {d : ℕ} (dl : 1 ≤ d) (du : d ≤ 6) : ‖mark P n b d x‖ ≤ t x^d := by
    rw [mark_scale be,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left (normalized_mark n mn mom ah bh dl du x) hn.le).trans ?_
    unfold t
    rw [mul_assoc,mul_pow H]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hp (by omega))
      (pow_nonneg (mul_nonneg mp.le (zero_le_one.trans (rootBound_one mn ..))) d)
  have rp : 0 < rowCost M * H * mu n p := by positivity
  refine ⟨t,⟨raw_meas n a,mark_meas ..,mark_meas ..,mark_meas ..,rp,hu,ti,tw,?_⟩,
    ⟨num_meas ..,mark_meas ..,mark_meas ..,mark_meas ..,num_mean ..,rp,hu,ti,tw,?_⟩⟩
  · filter_upwards with x
    refine ⟨tn x,?_,mv x (by decide) (by decide),mv x (by decide) (by decide),
      mv x (by decide) (by decide),exp_bound ?_ (mark_cap P n hb 2 x) (mark_cap P n hb 3 x)
        (mark_cap P n hb 4 x)⟩
    · rw [raw_scale ae,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
      unfold t
      rw [mul_assoc H]
      exact mul_le_mul_of_nonneg_left (normalized_raw n mn mom ah bh x).1 hn.le
    · exact (comp_norm n ha x).trans (by rw [mul_assoc,two_mul]; exact le_add_of_nonneg_right (by positivity))
  · filter_upwards with x
    refine ⟨tn x,?_,mv x (by decide) (by decide),mv x (by decide) (by decide),
      mv x (by decide) (by decide),exp_bound (num_cap P n ha x) (mark_cap P n hb 2 x)
        (mark_cap P n hb 3 x) (mark_cap P n hb 4 x)⟩
    rw [num_scale ae,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    unfold t
    rw [mul_assoc H]
    exact mul_le_mul_of_nonneg_left (normalized_raw n mn mom ah bh x).2 hn.le

theorem graded (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (hp : 1 ≤ H) (ha : ∑ j, ‖a j‖ ≤ H) (hb : ∑ s, ‖b s‖ ≤ H)
    (hu : rowCost M * H * mu n p ≤ 1/2) :
    ∃ t, Graded (P:Measure (Vec p)) (num P n a) (mark P n b 2) (mark P n b 3) (mark P n b 4)
      t (rowCost M * H * mu n p) (8 * H * cap n p) ∧
      ∀ x, ‖-num P n a x + mark P n b 2 x + -mark P n b 3 x + mark P n b 4 x‖ ≤ 8 * H * cap n p := by
  obtain ⟨t,_,gr⟩ := both_graded n mn mom hp ha hb hu
  exact ⟨t,gr,fun x => exp_bound (by rw [norm_neg];exact num_cap P n ha x)
    (mark_cap P n hb 2 x) (by rw [norm_neg];exact mark_cap P n hb 3 x) (mark_cap P n hb 4 x)⟩

theorem raw_graded (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (hp : 1 ≤ H) (ha : ∑ j, ‖a j‖ ≤ H) (hb : ∑ s, ‖b s‖ ≤ H)
    (hu : rowCost M * H * mu n p ≤ 1/2) :
    ∃ t, RawGraded (P:Measure (Vec p)) (raw n a) (mark P n b 2) (mark P n b 3) (mark P n b 4)
      t (rowCost M * H * mu n p) (8 * H * cap n p) ∧
      ∀ x, ‖-raw n a x + mark P n b 2 x + -mark P n b 3 x + mark P n b 4 x‖ ≤ 8 * H * cap n p := by
  obtain ⟨t,gr,_⟩ := both_graded n mn mom hp ha hb hu
  have cp := cap_pos n p
  have hn := zero_lt_one.trans_le hp
  refine ⟨t,gr,fun x => exp_bound ?_ (mark_cap P n hb 2 x)
    (by rw [norm_neg];exact mark_cap P n hb 3 x) (mark_cap P n hb 4 x)⟩
  rw [norm_neg]
  exact (comp_norm n ha x).trans (by rw [mul_assoc,two_mul]; exact le_add_of_nonneg_right (by positivity))

end HD44.Six.Counts.SparseRank.Pop
