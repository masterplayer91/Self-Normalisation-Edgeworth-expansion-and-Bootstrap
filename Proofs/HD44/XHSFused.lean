import HD44.XHSum
import HD44.XHRaw
import HD44.XRHigh
import HD44.XLowJets
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
variable {l N : ℕ} [NeZero p]
namespace HighSum
variable [NeZero n] {P : RowLaw p} {θ d : Vec p} {I : Finset (Fin p)}
    {M K D u : ℝ}

def fused (P : RowLaw p) (n : ℕ) (θ d : Vec p)
    (ι : Type) [Fintype ι] (j : ι → Slot p) :=
  (marked P n θ d j + marked P n (-θ) (-d) j)/2

theorem fused_sum (P : RowLaw p) (n : ℕ) (θ d : Vec p) (f : Tuple p → ℂ) (N : ℕ) :
    (∑ l ∈ range N,(∑ w : Fin l → Tuple p,(∏ i,f (w i))*fused P n θ d _ (place w)) /
      (l.factorial:ℂ)) = (finiteWave P n θ d f N + finiteWave P n (-θ) (-d) f N)/2 := by
  unfold finiteWave
  rw [←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro l _
  unfold polyPower fused
  simp_rw [mul_div_assoc',mul_add,←sum_div,sum_add_distrib]
  ring

theorem factor_model (c r : ℂ) (L : Slot p → ℂ) (Q : Slot p → Slot p → ℂ)
    (g : Slot p → ℂ) (h : Slot p → Slot p → ℂ) :
    contraction (r*c) (fun i => r * L i) (fun i j => r*Q i j) g h =
      r*contraction c L Q g h := by
  simp only [contraction,mul_add,mul_sum,mul_left_comm r (g _),mul_left_comm r (g _ * g _),
    mul_left_comm r (h _ _)]

theorem fused_le {ι : Type} [Fintype ι] {j : ι → Slot p}
    (hp : ‖marked P n θ d j‖ ≤ R) (hm : ‖marked P n (-θ) (-d) j‖ ≤ R) :
    ‖fused P n θ d ι j‖ ≤ R := by
  rw [fused,norm_div]
  norm_num
  linarith [norm_add_le (marked P n θ d j) (marked P n (-θ) (-d) j)]

def charge (C B : ℝ) := C + 1 + scalarCost*B^4

theorem charge_ge (C B : ℝ) : C ≤ charge C B := by
  have h := mul_nonneg scalarCost_nonneg (show 0 ≤ B^4 by positivity)
  unfold charge
  linarith

theorem low_cost (B : ℝ) (cn : 0 ≤ C) (kp : 1 ≤ K) (an : 0 ≤ A) (rn : 0 ≤ R) :
    R*scalarCost*(B*exp (K/4)*eps n p)^4 ≤
      R*exp (charge C B*K)*goalRate n p*exp (C*A) := by
  have ep := eps_pos (n:=n) (p:=p)
  have sn := scalarCost_nonneg
  have h₁ : scalarCost*B^4 ≤ exp (scalarCost*B^4) := by
    linarith [Real.add_one_le_exp (scalarCost*B^4)]
  have h₂ : exp (scalarCost*B^4) * exp K ≤ exp (charge C B*K) := by
    rw [←exp_add, exp_le_exp]
    unfold charge
    have h := le_mul_of_one_le_right (show 0 ≤ scalarCost*B^4 by positivity) kp
    linarith [mul_nonneg cn (zero_le_one.trans kp)]
  have eq : exp (K/4)^4 = exp K := by
    rw [←exp_nat_mul]; congr 1; norm_num; ring
  rw [mul_pow,mul_pow,eq,←rate_eq]
  calc
    _ = R*((scalarCost*B^4)*exp K)*eps n p^4 := by ring
    _ ≤ R*exp (charge C B*K)*eps n p^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans h₂) rn) (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg cn an))
end HighSum

end HD44.Six.Counts.SparseRank.Pop
