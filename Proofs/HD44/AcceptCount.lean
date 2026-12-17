import HD44.SwapRows
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Accept
open Mill Window
open Wild45 (phi)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {Q : Fin n → ProbabilityMeasure E} {G : Fin n → Set E} {S : Finset (Fin n)}
open scoped Classical

def charge (G : Fin n → Set E) (d : ℝ) (i : Fin n) (x : E) :=
  if x ∈ G i then -d else 0

theorem charge_bd (m : ∀ i, MeasurableSet (G i)) (d : ℝ) (i : Fin n) :
    BD (charge G d i) := by
  refine ⟨Measurable.ite (m i) measurable_const measurable_const,|d|,abs_nonneg _,?_⟩
  intro x
  unfold charge;split <;> simp

theorem active_exp (G : Fin n → Set E) (x : Fin n → E) (d : ℝ) :
    Mill.total (charge G d) x = -d * (active G x).card := by
  rw [Mill.total,active]
  simp only [charge,←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem accept_bill (m : ∀ i, MeasurableSet (G i)) (i : Fin n)
    (dn : 0 ≤ d) (du : d ≤ 1) (pr : 1/2 ≤ μ.real (G i)) :
    Z μ (charge G d i) ≤ exp (-d/4) := by
  have e : exp (-d) ≤ 1-d/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp d)
      (show 0 ≤ 1-d/2 by linarith)]
  have u (x : E) : exp (charge G d i x) = 1+(G i).indicator (fun _ => exp (-d)-1) x := by
    by_cases h : x ∈ G i
    · simp [charge,h]
    · simp [charge,h]
  unfold Z
  simp_rw [u]
  rw [integral_add (integrable_const _)
    ((integrable_const _).indicator (m i)),integral_indicator (m i),
    integral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,measureReal_univ_eq_one,one_mul]
  linarith only [mul_le_mul_of_nonneg_right e (measureReal_nonneg (μ:=μ) (s:=G i)),
    mul_le_mul_of_nonneg_right pr dn,add_one_le_exp (-d/4)]

theorem count_cost (m : ∀ i,MeasurableSet (G i)) (dn : 0 ≤ d) (du : d ≤ 1)
    (pr : ∀ i ∈ S, 1/2 ≤ (Q i:Measure E).real (G i)) :
    Z (indRows Q) (Mill.total (charge G d)) ≤ exp (-d/4 * S.card) := by
  have h (i : Fin n) :
      Z (Q i:Measure E) (charge G d i) ≤ exp (if i ∈ S then -d/4 else 0) := by
    by_cases z : i ∈ S
    · rw [if_pos z];exact accept_bill m i dn du (pr i z)
    rw [if_neg z,exp_zero]
    have v := integral_mono ((charge_bd m d i).ex.int (Q i:Measure E))
      (integrable_const (1:ℝ)) (by
        intro x;apply Real.exp_le_one_iff.mpr;unfold charge;split <;> linarith)
    simpa [Z] using v
  rw [productZ]
  apply (prod_le_prod (fun i _ => integral_nonneg (fun _ => (exp_pos _).le)) (fun i _ => h i)).trans
  rw [←exp_sum,←sum_filter]
  simp [mul_comm]
end Accept
end HD44.Six
