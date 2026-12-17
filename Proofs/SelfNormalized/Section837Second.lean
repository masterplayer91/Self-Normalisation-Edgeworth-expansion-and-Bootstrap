import SelfNormalized.Section837Pairs
import SelfNormalized.Section837Risk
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

def quadraticError (l : ℝ) (x : Rows n p) (v : Fin n → ℝ) :=
  ∑ i,(markQuad w l (draw x v) i - v i^2*markQuad w l x i)

theorem quadratic_sum (l : ℝ) (x : Rows n p) (v : Fin n → ℝ) :
    quadraticError w l x v =
      l*∑ a,w.q a*pairError x v (w.i a) (w.j a) := by
  simp only [quadraticError,markQuad,Forms.quad,Weights.forms,applySum,
    pairError,mul_sum,sum_div,←sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  ring

theorem quadratic_translation [NeZero n] (x : Rows n p)
    (bv : ∀ i,|v i| ≤ B) (lo : 0 ≤ l) :
    |quadraticError w l x v| ≤
      (1+B^2)*(l*squareTensor w x) + l*squareTensor w (draw x (squaresNoise v)) := by
  let y := draw x (squaresNoise v)
  let d := fun i => (1+B^2)*(vectorMean x i)^2 + (vectorMean y i)^2
  have dn (i) : 0 ≤ d i := by unfold d;positivity
  rw [quadratic_sum,abs_mul,abs_of_nonneg lo]
  have a : |∑ i,w.q i*pairError x v (w.i i) (w.j i)| ≤ ∑ j,tensorWeight w j*d j := by
    rw [tensor_action]
    apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
      ((pair_bound bv x (w.i i) (w.j i)).trans (le_add_of_nonneg_right (dn _)))
      (abs_nonneg _) (by unfold absCoef;positivity)
  apply (mul_le_mul_of_nonneg_left a lo).trans
  change _ ≤ (1+B^2)*(l*squareTensor w x) + l*squareTensor w y
  unfold squareTensor
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold d vectorMean empirical rawTotal
  exact le_of_eq (by ring)
#print axioms quadratic_translation
end OrdinaryWildThreeHalves.Calibration.Endpoints
