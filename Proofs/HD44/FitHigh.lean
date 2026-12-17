import HD44.FitArray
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

theorem changed_lower (x : Rows n p) {j : Fin p} (hj : j ∈ changed x) :
    1 ≤ number (cutoff n p) j x := by
  obtain ⟨i,hi⟩ : ∃ i,0 < marked (cutoff n p) j (x i) := by
    by_contra! z
    exact (not_le_of_gt (mem_filter.mp hj).2) (sum_nonpos fun i _ => z i)
  have e := single_le_sum (f:=fun i => marked (cutoff n p) j (x i))
    (fun _ _ => mark_nn _ _) (mem_univ i)
  exact le_trans (le_of_eq ((mark_bit _ _).resolve_left hi.ne').symm) e

theorem penalty_ge (x : Rows n p) (kn : 1 ≤ K) {j : Fin p} (hj : j ∈ changed x) :
    exp (number (cutoff n p) j x) ≤ penalty K j x := by
  have h := changed_lower x hj
  have z := exp_le_exp.mpr (le_mul_of_one_le_left (zero_le_one.trans h) kn)
  unfold penalty excess;linarith only [h,z]

theorem real_ae {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {S T : Set E} (e : ∀ᵐ x ∂μ,x ∈ S → x ∈ T) : μ.real S ≤ μ.real T :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae e)

theorem high_fitted (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (h : Location n p s A) (std : standardRows P) (g : design P M x)
    (mn : 0 ≤ M) (l : 1 ≤ logInv n p) (rs : goalRate n p < 1)
    (kn : 1 ≤ K) (j : Fin p) :
    (sample ν n).real {w | retained x (weighted (trim x) w) s j} ≤
      millsPrice (wc M A B) A * penalty K j x / p := by
  have z := fitted_array wt bp bn h std g mn l rs j
  have an := zero_le_one.trans h.Ap
  have cp := mills_pos (zero_le_one.trans z.big) an
  have pn : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  by_cases hj : j ∈ changed x
  · let m := number (cutoff n p) j x
    have m0 : 0 ≤ m := num_nn _ _
    have q := risk z h.sp an pdim h.price m0
    rw [le_div_iff₀ pn,mul_comm]
    refine (mul_le_mul_of_nonneg_left (real_ae ?_) pn.le).trans
      (q.trans (mul_le_mul_of_nonneg_left (penalty_ge x kn hj) cp.le))
    filter_upwards [support_sample (n:=n) bn] with w hw
    intro r
    apply alarm_plain z m0
    have eq (i) : weightedX B s x j i (w i) = amp n s * weighted (trim x) w i j := by
      unfold weightedX mult weighted;rw [hw];ring
    rw [scaled_score (X:=weightedX B s x j) (x:=w) (z:=weighted (trim x) w) (j:=j) (ap h).ne' eq]
    exact r.2
  · have e : {w | retained x (weighted (trim x) w) s j} = ∅ :=
      Set.ext fun w => iff_of_false (fun h => hj h.1) (fun h => h)
    rw [e,measureReal_empty]
    exact div_nonneg (mul_nonneg cp.le (add_nonneg (extra_nn _ _)
      (mul_nonneg (exp_nonneg _) (num_nn _ _)))) pn.le

end Mill

end HD44.Six
