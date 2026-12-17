import HD44.XRSupport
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


open TrialPoly (Coord covar)
variable {α β : Type} [Fintype α] [Fintype β] {k : ℕ} {R e : ℝ}
variable {c : ℂ} {L g : Slot p → ℂ} {Q h : Slot p → Slot p → ℂ}
variable {g₀ : Coord p → ℂ} {h₀ : Coord p → Coord p → ℂ}

namespace Row

def quadWeight (g : α → ℂ) (h : α → α → ℂ) (s : α × α) :=
  g s.1 * g s.2 / 2 + h s.1 s.2

def sym (Q : α → α → ℂ) (s : α × α) := Q s.1 s.2 + Q s.2 s.1

theorem contract_sym (c : ℂ) (L : α → ℂ) (Q : α → α → ℂ)
    (g : α → ℂ) (h : α → α → ℂ) :
    contraction c L Q g h = c + (∑ i,g i * L i) + ∑ s,quadWeight g h s * sym Q s := by
  unfold contraction
  have sw : (∑ i, ∑ j,g i*g j*Q i j) = ∑ i, ∑ j,g i*g j*Q j i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [Fintype.sum_prod_type]
  generalize hv : ∑ i, ∑ j,g i*g j*Q i j = v
  rw [show v = ((∑ i, ∑ j,g i*g j*Q i j) + ∑ i, ∑ j,g i*g j*Q j i)/2
    by rw [←sw,hv]; ring]
  rw [add_assoc (c + ∑ i,g i * L i)]
  congr 1
  rw [←sum_add_distrib,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold quadWeight sym
  ring

theorem quad_norm (g : α → ℂ) (h : α → α → ℂ) (i j : α) :
    ‖quadWeight g h (i,j)‖ ≤ ‖g i‖*‖g j‖ + ‖h i j‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_div,Complex.norm_ofNat,norm_mul]
  exact div_le_self (by positivity) (by norm_num)

theorem quad_norm_diff (g y : α → ℂ) (h z : α → α → ℂ) (i j : α) :
    ‖quadWeight g h (i,j) - quadWeight y z (i,j)‖ ≤
      (‖g i - y i‖*‖g j‖ + ‖y i‖*‖g j - y j‖) + ‖h i j - z i j‖ := by
  have eq : quadWeight g h (i,j) - quadWeight y z (i,j) =
      ((g i - y i)*g j + y i*(g j-y j))/2 + (h i j-z i j) := by unfold quadWeight;ring
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_div,Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (by norm_num)).trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_mul,norm_mul]

theorem quad_mass {g : α → ℂ} {h : α → α → ℂ} (ho : 1 ≤ H)
    (gm : ∑ i, ‖g i‖ ≤ H) (hm : ∑ i, ∑ j, ‖h i j‖ ≤ H) :
    ∑ s, ‖quadWeight g h s‖ ≤ 4*H^2 := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => quad_norm g h i j).trans ?_
  simp only [sum_add_distrib,←mul_sum,←sum_mul]
  have t := mul_le_mul gm gm (by positivity) (zero_le_one.trans ho)
  nlinarith only [ho, hm, t]

theorem quad_dist {g y : α → ℂ} {h z : α → α → ℂ} (ho : 1 ≤ H) (ep : 0 ≤ e) (eu : e ≤ 1)
    (gm : ∑ i, ‖g i‖ ≤ H)
    (ga : ∑ i, ‖g i - y i‖ ≤ H*e^2) (ha : ∑ i, ∑ j, ‖h i j - z i j‖ ≤ H*e^2) :
    ∑ s, ‖quadWeight g h s - quadWeight y z s‖ ≤ 4*H^2*e^2 := by
  have hn := zero_le_one.trans ho
  have ym := l1_close hn ep eu gm ga
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => quad_norm_diff g y h z i j).trans ?_
  simp only [sum_add_distrib,←mul_sum,←sum_mul]
  have gh : H ≤ H^2 := by nlinarith only [ho]
  linarith only [mul_le_mul ga gm (by positivity) (by positivity),
    mul_le_mul ym ga (by positivity) (by positivity),ha,mul_le_mul_of_nonneg_right gh (sq_nonneg e)]
end Row

end HD44.Six.Counts.SparseRank.Pop
