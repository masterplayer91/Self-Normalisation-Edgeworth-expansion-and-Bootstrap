import HD44.GJetTensor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


def single4 (t : Tuple p 4) : Term p := .single (t 0) (t 1) (t 2) (t 3)
def paired6 (t : Tuple p 6) : Term p := .paired (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)

theorem sum_single (Y : Rows n p) (t : Tuple p 4) :
    ∑ i,mon4 (trim Y i) t = value Y (single4 t)/mu n p^4 := by
  have mp := mu_pos (n:=n) (p:=p)
  rw [eq_div_iff (by positivity),sum_mul,single4,value,v4]
  apply sum_congr rfl
  intro i _
  unfold mon4 Correction.z
  ring

theorem sum_paired (Y : Rows n p) (t : Tuple p 6) :
    ∑ i,∑ j,mon6 (trim Y i) (trim Y j) t = value Y (paired6 t)/mu n p^6 := by
  have mp := mu_pos (n:=n) (p:=p)
  rw [eq_div_iff (by positivity),sum_mul,paired6,value,v3,v3,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold mon6 Correction.z
  ring

def fit4 (Y : Rows n p) (q α r : ℝ) (I : Finset (Fin p)) (t : Tuple p 4) :=
  (r*coef4 n (trim Y) q α I t - coef22 (trim Y) q α I t)/mu n p^4

def fit6 (Y : Rows n p) (q α : ℝ) (I : Finset (Fin p)) (t : Tuple p 6) :=
  coef33 n (trim Y) q α I t / (2*mu n p^6)

/-- Exact contraction in the dimensionless empirical slots. The logarithm
correction is part of the degree-four tensor. -/
theorem fit_tensor (h : Central n (trim Y) q η T α) (hi : I.card ≤ order n p) (r : ℝ) :
    fitJet Y q α r I =
      (∑ t,fit4 Y q α r I t * value Y (single4 t)) +
        ∑ t,fit6 Y q α I t * value Y (paired6 t) := by
  rw [fitted_derivatives h r hi,fittedDeriv]
  simp only [fourth_tensor h hi,paired_tensor h hi,diag_tensor h hi]
  rw [add_sub_right_comm]
  congr 1
  · rw [sum_comm, sum_comm (f:=fun i t => coef22 (trim Y) q α I t * mon4 (trim Y i) t),
        mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    rw [←mul_sum,←mul_sum,sum_single,fit4]
    ring
  · have swap (i : Fin n) : ∑ j, ∑ t, coef33 n (trim Y) q α I t * mon6 (trim Y i) (trim Y j) t =
        ∑ t, ∑ j, coef33 n (trim Y) q α I t * mon6 (trim Y i) (trim Y j) t := sum_comm
    simp_rw [swap]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro t _
    simp_rw [←mul_sum,sum_paired,fit6]
    ring

end HD44.Six.Counts.SparseRank.Tilt.Jet
