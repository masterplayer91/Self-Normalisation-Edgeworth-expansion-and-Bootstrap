import HD44.WZDCT
import HD44.WZScalarDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}


variable {A B H C : ℝ} {f : (I → ℝ) → (I → ℝ) → ℂ}
variable {jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}


/-- Joint measurability and an integrable two-variable exponential bound. -/
def GoodMass (n : ℕ) (g : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ) :=
  (∀ u, Measurable (Function.uncurry (g u))) ∧ (∃ A, ∀ u, Inversion.Decay n A (g u))

namespace StencilMass

def node4 (h : ℝ) : Fin 5 → ℝ := ![2*h, -(2*h), h, -h, 0]
def node3 (h : ℝ) : Fin 4 → ℝ := ![2*h, -(2*h), h, -h]
def node2 (h : ℝ) : Fin 3 → ℝ := ![2*h, h, 0]

def coef4 (h : ℝ) (i : Fin 5) := ![1,1,-4,-4,6] i / (24*h^4)
def coef3 (h : ℝ) (i : Fin 4) := ![1,-1,-2,2] i / (12*h^3)
def coef2 (h : ℝ) (i : Fin 3) := ![1,-2,1] i / (2*h^2)

theorem mem4 (h : ℝ) (i : Fin 5) : node4 h i ∈ ({2*h, -(2*h),h,-h,0} : Finset ℝ) := by
  fin_cases i <;> simp [node4]

theorem mem3 (h : ℝ) (i : Fin 4) : node3 h i ∈ ({2*h, -(2*h),h,-h} : Finset ℝ) := by
  fin_cases i <;> simp [node3]

theorem mem2 (h : ℝ) (i : Fin 3) : node2 h i ∈ ({2*h,h,0} : Finset ℝ) := by
  fin_cases i <;> simp [node2]

theorem four (f : ℝ → ℂ) (h : ℝ) :
    stencil4 f h = ∑ i, (coef4 h i:ℂ) * f (node4 h i) := by
  simp [Fin.sum_univ_succ,coef4,node4,stencil4,div_eq_mul_inv]
  ring

theorem three (f : ℝ → ℂ) (h : ℝ) :
    stencil3 f h = ∑ i, (coef3 h i:ℂ) * f (node3 h i) := by
  simp [Fin.sum_univ_succ,coef3,node3,stencil3,div_eq_mul_inv]
  ring

theorem two (f : ℝ → ℂ) (h : ℝ) :
    stencil22 f h = ∑ i, (coef2 h i:ℂ) * f (node2 h i) := by
  simp [Fin.sum_univ_succ,coef2,node2,stencil22,div_eq_mul_inv]
  ring

theorem four_real (f : ℝ → ℝ) (h : ℝ) :
    delta4 f h = ∑ i, coef4 h i * f (node4 h i) := by
  simp [Fin.sum_univ_succ,coef4,node4,delta4,div_eq_mul_inv]
  ring

theorem three_real (f : ℝ → ℝ) (h : ℝ) :
    delta3 f h = ∑ i, coef3 h i * f (node3 h i) := by
  simp [Fin.sum_univ_succ,coef3,node3,delta3,div_eq_mul_inv]
  ring

theorem two_real (f : ℝ → ℝ) (h : ℝ) :
    (2*h^2)⁻¹ * (f (2*h) - 2*f h + f 0) = ∑ i, coef2 h i * f (node2 h i) := by
  simp [Fin.sum_univ_succ,coef2,node2,div_eq_mul_inv]
  ring

theorem paired (f : ℝ → ℝ → ℂ) (h : ℝ) :
    stencil33 f h = ∑ i : Fin 4 × Fin 4, ((coef3 h i.1 * coef3 h i.2 : ℝ):ℂ) *
      f (node3 h i.1) (node3 h i.2) := by
  rw [stencil33, Fintype.sum_prod_type]
  simp only [three,Complex.ofReal_mul,mul_sum,mul_assoc]

theorem paired_real (f : ℝ → ℝ → ℝ) (h : ℝ) :
    delta33 f h = ∑ i : Fin 4 × Fin 4, coef3 h i.1 * coef3 h i.2 *
      f (node3 h i.1) (node3 h i.2) := by
  rw [delta33, Fintype.sum_prod_type]
  simp only [three_real,mul_sum,mul_assoc]

end StencilMass
end HD44.Six.Counts.SparseRank.Tiles
