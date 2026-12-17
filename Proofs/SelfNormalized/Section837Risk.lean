import SelfNormalized.Section837Trial
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {v : Fin n → ℝ} {s β : ℝ}

theorem risk_total [NeZero n] (dd : 1 ≤ D) (kn : 0 ≤ K)
    (ow : ∀ j,tensorWeight w j ≤ ω j)
    (paid : bill (D^3/n) K (D^3/(n:ℝ)^2) ω x ≤ b) (rb : D^3/n ≤ b) :
    (∑ j,tensorWeight w j * colRisk D x j) ≤ 7*b := by
  have dn := zero_le_one.trans dd
  have z := (tensor_limit w dn kn ow paid).1
  rw [tensor_rows,mul_sum] at z
  simp only [colRisk,mul_add,sum_add_distrib,← Finset.sum_mul]
  have e := mul_le_mul_of_nonneg_right (tensor_total w) (by positivity : 0 ≤ D^3/(n:ℝ))
  simp_rw [mul_left_comm (D^3/(n:ℝ)^2)] at z
  linarith only [z,e,rb]

def squareTensor (y : Rows n p) :=
  ∑ j,tensorWeight w j * (rawTotal y j / n)^2

theorem center_mass (y : Rows n p) :
    w.forms.meanCost (vectorMean y) ≤ squareTensor w y := by
  unfold squareTensor
  rw [tensor_action]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (abs_nonneg (w.q a))) (by positivity)

theorem square_cost (cn : 0 ≤ C)
    (cost : (∑ j,tensorWeight w j*colRisk D x j) ≤ 7*b)
    (price : ∀ j,D*(rawTotal y j / n)^2 ≤ C*colRisk D x j) (ld : l ≤ D) :
    l*squareTensor w y ≤ C*(7*b) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left cost cn)
  unfold squareTensor
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right ld (sq_nonneg _)).trans (price j)) (tensor_nonneg w j)

theorem env_mean [NeZero n] (y : Rows n p) :
    (n:ℝ)*w.forms.envelope (vectorMean y) ≤ ∑ i,w.forms.envelope (y i) := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have e : w.forms.envelope (vectorMean y) =
      ∑ j,tensorWeight w j * (vectorMean y j)^4 := (tensor_action w (fun j => (vectorMean y j)^4)).symm
  rw [e,tensor_rows,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (tensor_nonneg w j)
  rw [mul_comm]
  exact (le_div_iff₀ np).mp (jensen y (fun row => row j))

theorem env_raw [NeZero n] (fit : admissibleFit x y D B) :
    ∑ i,w.forms.envelope (y i) ≤ fourthFactor B * ∑ i,w.forms.envelope (x i) := by
  rw [tensor_rows,tensor_rows,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (raw_four fit j) (tensor_nonneg w j)

#print axioms env_mean
end OrdinaryWildThreeHalves.Calibration.Endpoints
