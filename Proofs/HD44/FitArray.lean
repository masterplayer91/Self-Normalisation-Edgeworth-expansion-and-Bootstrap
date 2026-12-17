import HD44.RegularColumn
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

open Wild45 (Weight)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p}
def weightedX (B s : ℝ) (x : Rows n p) (j : Fin p) (i : Fin n) (z : ℝ) :=
  mult s x j i * core B z
def wc (M A B : ℝ) := A+A*B+2*A*(4+2*M)+2*B^4*A^2*(4+2*M)

theorem support_id (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B) :
    core B =ᵐ[(ν:Measure ℝ)] id := by
  filter_upwards [bn] with w hw
  exact if_neg (not_lt.mpr hw)

theorem support_sample (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B) :
    ∀ᵐ w ∂sample ν n,∀ i, core B (w i) = w i :=
  ae_all_iff.mpr fun i => (sample_row_preserving ν i).quasiMeasurePreserving.ae (support_id bn)

theorem scal_raw (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (r : ℝ) :
    (∫ z,r*core B z ∂(ν:Measure ℝ)) = 0 ∧
    (∫ z,(r*core B z)^2 ∂(ν:Measure ℝ)) = r^2 ∧
    (∫ z,(r*core B z)^4 ∂(ν:Measure ℝ)) ≤ r^4*B^4 := by
  have e : (∫ z,core B z ∂(ν:Measure ℝ)) = 0 :=
    (integral_congr_ae (support_id bn)).trans wt.mean
  have f : (∫ z,core B z^2 ∂(ν:Measure ℝ)) = 1 :=
    (integral_congr_ae ((support_id bn).mono (fun z hz => congrArg (·^2) hz))).trans wt.square
  have b (z) : (core B z)^4 ≤ B^4 := by
    rw [←Even.pow_abs (by decide : Even 4) (core B z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (cap_core bp.le _) _
  have t : Integrable (fun z => core B z^4) (ν:Measure ℝ) :=
    int_bdd _ ((core_meas B).pow_const 4) (V:=B^4) (fun z => by
      rw [abs_of_nonneg (by positivity)];exact b z)
  have u : (∫ z,core B z^4 ∂(ν:Measure ℝ)) ≤ B^4 := by
    simpa using integral_mono t (integrable_const (B^4)) b
  simp only [mul_pow,integral_const_mul,e,f,mul_zero,mul_one,true_and]
  exact mul_le_mul_of_nonneg_left u (by positivity)

theorem fitted_array (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (h : Location n p s A) (std : standardRows P) (g : design P M x)
    (mn : 0 ≤ M) (l : 1 ≤ logInv n p) (rs : goalRate n p < 1) (j : Fin p) :
    ArrayBound (rep n ν) (weightedX B s x j) (fun _ _ => 0)
      (Dsize n p) s (wc M A B) := by
  have an := zero_le_one.trans h.Ap
  have m := scal_raw wt bp bn
  have w : A ≤ wc M A B := by unfold wc; linarith only [mul_nonneg an bp.le,show 0 ≤ 2*A*(4+2*M) by positivity,show 0 ≤ 2*B^4*A^2*(4+2*M) by positivity]
  have cap (i : Fin n) (z : ℝ) : |weightedX B s x j i z| ≤ wc M A B := by
    unfold weightedX;rw [abs_mul]
    apply (mul_le_mul (show |mult s x j i| ≤ A from kept_cap h j (x i))
      (cap_core bp.le z) (abs_nonneg _) an).trans
    unfold wc; linarith only [an,show 0 ≤ 2*A*(4+2*M) by positivity,
      show 0 ≤ 2*B^4*A^2*(4+2*M) by positivity]
  refine ⟨h.Ap.trans w,size_lb,h.up.trans (mul_le_mul_of_nonneg_right w
    (zero_le_one.trans size_lb)),fun i => ⟨measurable_const.mul (core_meas _),_,an.trans w,cap i⟩,
      fun _ => BD.const _, fun i => cap i, fun _ _ => Or.inl rfl,?_,?_,?_⟩
  · simp only [Erow,weightedX,rep,fun r => (m r).1,abs_zero,integral_zero,add_zero,sum_const_zero]
    exact an.trans w
  · simp only [moment,Erow,power,weightedX,rep,fun r => (m r).2.1]
    apply (energy_scaled h std g mn l rs j).trans
    unfold wc;linarith only [an,mul_nonneg an bp.le,show 0 ≤ 2*B^4*A^2*(4+2*M) by positivity]
  · have u := sum_le_sum (s:=univ) fun i _ => (m (mult s x j i)).2.2
    rw [←sum_mul] at u
    apply (mul_le_mul_of_nonneg_left u (zero_le_one.trans size_lb)).trans
    unfold wc
    linarith only [an,mul_nonneg an bp.le,show 0 ≤ 2*A*(4+2*M) by positivity,
      mul_le_mul_of_nonneg_right (fourth_scaled h g l rs j) (pow_nonneg bp.le 4)]
end Mill

end HD44.Six
