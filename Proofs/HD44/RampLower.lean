import HD44.TiltScore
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
open Wild45 (setAt)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {f : E → ℝ} {Q : Fin n → ProbabilityMeasure E} {Y : Fin n → E → ℝ}
  {g : (Fin n → E) → ℝ} {i : Fin n}

def tail (Y : Fin n → E → ℝ) (T : ℝ) := {x | T ≤ total Y x}

theorem row_lower (Q : Fin n → ProbabilityMeasure E) (m : ∀ i,BD (Y i))
    (hb : ∀ j x, |Y j x| ≤ B) (i : Fin n) (T : ℝ) :
    exp (T-4*B) * ((∫ z,restY Q Y i z^2 ∂(Q i:Measure E)) * (indRows Q).real (tail Y T)) ≤
    ∫ x,exp (total Y x)*restY Q Y i (x i)*ramp B T (total Y x) ∂indRows Q := by
  let a := drift Q Y i
  let H := fun x => ramp B T (rest Y i x+a)
  let V := fun x : Fin n → E => restY Q Y i (x i)
  let G := {x | T-B ≤ rest Y i x}
  let I := fun x => if T-B ≤ rest Y i x then (1:ℝ) else 0
  have hm : BD H := ((bd_rest m i).add (BD.const _)).ramp_of B T
  have vm : BD V := (bdY Q m i).comp (measurable_pi_apply i)
  have gm : MeasurableSet G := measurableSet_le measurable_const (bd_rest m i).m
  have im : BD I := by
    refine ⟨Measurable.ite gm measurable_const measurable_const,1,zero_le_one,?_⟩
    intro x; unfold I;split <;> norm_num
  have ig : (indRows Q).real (tail Y T) ≤ ∫ x,I x ∂indRows Q := by
    have ie : I = G.indicator (fun _ => (1:ℝ)) := by rfl
    rw [ie,integral_indicator gm,setIntegral_const,smul_eq_mul,mul_one]
    refine measureReal_mono ?_
    intro x hx
    change T ≤ total Y x at hx
    rw [sum_rest Y i] at hx
    change T-B ≤ rest Y i x
    linarith [(abs_le.mp (hb i (x i))).2]
  have cp := (center_bounds (Q i:Measure E) (m i) (hb i)).1
  have h := (bd_total m).ex.mul vm
  have j : (∫ x, exp (total Y x)*V x*H x ∂indRows Q) = 0 :=
    remove_center Q m hb i hm (by intro x y;unfold H;rw [rest_fix])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ig
    (integral_nonneg (fun z => sq_nonneg (restY Q Y i z)))) (exp_nonneg _)).trans ?_
  rw [← extract Q i (bdY Q m i).sq im (by intro x y;unfold I;rw [rest_fix]),
    ← integral_const_mul]
  have ie := (h.mul ((bd_total m).ramp_of B T)).int (indRows Q)
  have z := (h.mul hm).int (indRows Q)
  have u := integral_mono (((vm.sq.mul im).int (indRows Q)).const_mul (exp (T-4*B)))
    (ie.sub z) (show (fun x => exp (T-4*B)*(V x^2*I x)) ≤ _ from by
      intro x
      have k := ramp_gain cp (hb i (x i)) (rest Y i x) T
      rw [←sum_rest Y i] at k
      change exp (T-4*B)*(V x^2*I x) ≤ exp (total Y x)*V x*ramp B T (total Y x) -
          exp (total Y x)*V x*H x
      rw [←mul_assoc,←mul_sub];exact k)
  simp only [Pi.sub_apply] at u
  rw [integral_sub ie z,j,sub_zero] at u
  exact u

theorem score_bounds (Q : Fin n → ProbabilityMeasure E) (m : ∀ i,BD (Y i))
    (hb : ∀ j x, |Y j x| ≤ B) (T : ℝ) :
    exp (T-4*B) * (∑ i,∫ z,restY Q Y i z^2 ∂(Q i:Measure E)) * (indRows Q).real (tail Y T) ≤
      (∫ x,exp (total Y x)*total (restY Q Y) x*ramp B T (total Y x) ∂indRows Q) ∧
    (∫ x,exp (total Y x)*total (restY Q Y) x^2 ∂indRows Q) ≤
      exp (2*B)*(∑ i,∫ z,Y i z^2 ∂(Q i:Measure E))*Z (indRows Q) (total Y) := by
  constructor
  · rw [sum_center Q m ((bd_total m).ramp_of B T),mul_assoc,sum_mul,mul_sum]
    exact sum_le_sum fun i _ => row_lower Q m hb i T
  · simp_rw [sq (total (restY Q Y) _),←mul_assoc]
    rw [sum_center Q m (bd_total (bdY Q m)),mul_sum,sum_mul]
    exact sum_le_sum fun i _ => row_upper Q m hb i
end Mill

end HD44.Six
