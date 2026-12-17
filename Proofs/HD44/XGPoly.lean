import HD44.XGSigmaDef
import HD44.WYProbeGrowth
import HD44.JetIntegrability
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

namespace Poly
def node : Fin 6 → ℝ := ![1/6,2/6,3/6,4/6,5/6,1]

def weight (d : ℝ) : Fin 6 → ℝ :=
  ![(6*d-0)*(6*d-2)*(6*d-3)*(6*d-4)*(6*d-5)*(6*d-6) / (-120),
    (6*d-0)*(6*d-1)*(6*d-3)*(6*d-4)*(6*d-5)*(6*d-6) / (48),
    (6*d-0)*(6*d-1)*(6*d-2)*(6*d-4)*(6*d-5)*(6*d-6) / (-36),
    (6*d-0)*(6*d-1)*(6*d-2)*(6*d-3)*(6*d-5)*(6*d-6) / (48),
    (6*d-0)*(6*d-1)*(6*d-2)*(6*d-3)*(6*d-4)*(6*d-6) / (-120),
    (6*d-0)*(6*d-1)*(6*d-2)*(6*d-3)*(6*d-4)*(6*d-5) / (720)]

def Formula (f : ℝ → ℂ) :=
  ∀ d : ℝ, f d = ∑ i, (weight d i : ℂ) * f (node i)

theorem basis (k : ℕ) (hk : k ≤ 6) (hp : 0 < k) : Formula (fun t => (t:ℂ)^k) := by
  intro d
  simp [Fin.sum_univ_succ,weight,node]
  interval_cases k <;> ring

theorem node_bound (i : Fin 6) : 0 ≤ node i ∧ node i ≤ 1 := by
  fin_cases i <;> norm_num [node]

private theorem weight_aux {d i j k l m h : ℝ} (hd : 1 ≤ d)
    (hi : 0 ≤ i ∧ i ≤ 6) (hj : 0 ≤ j ∧ j ≤ 6) (hk : 0 ≤ k ∧ k ≤ 6)
    (hl : 0 ≤ l ∧ l ≤ 6) (hm : 0 ≤ m ∧ m ≤ 6) (hh : 1 ≤ |h|) :
    |(6*d-0)*(6*d-i)*(6*d-j)*(6*d-k)*(6*d-l)*(6*d-m)/h| ≤ (6*d)^6 := by
  have dn : 0 ≤ d := by linarith
  have b (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 6) : |6*d-a| ≤ 6*d := abs_le.mpr (by constructor <;> linarith)
  simp only [abs_div,abs_mul]
  apply le_trans (div_le_self (by positivity) hh)
  rw [show (6*d)^6 = 6*d*(6*d)*(6*d)*(6*d)*(6*d)*(6*d) by ring]
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
    (b 0 (by norm_num)) (b i hi) (abs_nonneg _) (by linarith)) (b j hj) (by positivity) (by nlinarith))
    (b k hk) (by positivity) (by positivity))
    (b l hl) (by positivity) (by positivity))
    (b m hm) (by positivity) (by positivity)

theorem weight_bound {d : ℝ} (hd : 1 ≤ d) (i : Fin 6) : |weight d i| ≤ (6*d)^6 := by
  fin_cases i <;> simp only [weight,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ]
    <;> apply weight_aux hd <;> norm_num
end Poly

end HD44.Six.Counts.SparseRank.Pop
