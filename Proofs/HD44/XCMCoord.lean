import HD44.XModel
import HD44.XGSigmaDef
import HD44.XRAtom
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}

open Uniform.Cubic (On extendI selectSigns signDir)
open TrialPoly (entryD basisVec covar)
open Tiles (c4 c33 c22)
open MarkLF (Bdd)
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {s θ : Vec p} {v : I → ℝ}

def contract1 (g y : ι → ℂ) := ∑ i,g i*y i
def contract2 (h : ι → ι → ℂ) (y z : ι → ℂ) := ∑ i,∑ j,h i j * (y i*z j)

theorem coord_decomp (d : Arr p) : d = ∑ i,d i • basisVec i := by
  funext j
  simp [sum_apply,basisVec,mul_ite]

theorem first_decomp (f : Arr p → ℝ) (d : Arr p) :
    fderiv ℝ f 0 d = ∑ i,entryD f 0 1 ![i] * d i := by
  conv_lhs => arg 2;rw [coord_decomp d]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply sum_congr rfl;intro i _
  rw [entryD,iteratedFDeriv_one_apply,mul_comm]
  rfl

theorem second_decomp (f : Arr p → ℝ) (d e : Arr p) :
    iteratedFDeriv ℝ 2 f 0 ![d,e] =
      ∑ i,∑ j,entryD f 0 2 ![i,j] * (d i * e j) := by
  simp only [entryD,iteratedFDeriv_two_apply, Matrix.cons_val_zero,Matrix.cons_val_one]
  conv_lhs => arg 1;arg 2;rw [coord_decomp d]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl;intro i _
  conv_lhs => arg 2;arg 2;rw [coord_decomp e]
  simp only [map_sum,map_smul,smul_eq_mul,mul_sum]
  apply sum_congr rfl;intro j _
  ring

theorem shiftP_decomp (n : ℕ) (F : Mat p) (q a : ℝ) (I : Finset (Fin p)) (θ : Vec p)
    (v : I → ℝ) (d : Vec p) :
    shiftP n F q a I θ v d = contract1 (baseOne n F q a θ (extendI I v))
      (fun i => (shiftArr n d i : ℂ)) := by
  simp only [shiftP,contract1,baseOne,first_decomp,Complex.ofReal_sum,Complex.ofReal_mul,
    neg_mul,←sum_neg_distrib,mul_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

theorem shiftQ_decomp (n : ℕ) (F : Mat p) (q a : ℝ) (I : Finset (Fin p)) (θ : Vec p)
    (v : I → ℝ) (d e : Vec p) :
    shiftQ n F q a I θ v d e = contract2 (baseTwo n F q a θ (extendI I v))
      (fun i => (shiftArr n d i : ℂ)) (fun i => (shiftArr n e i : ℂ)) := by
  simp only [shiftQ,contract2,baseTwo,second_decomp,Complex.ofReal_sum,Complex.ofReal_mul,
    neg_div,neg_mul,←sum_neg_distrib,mul_sum,div_mul_eq_mul_div,sum_mul,←Finset.sum_div]
  rw [sum_comm]
  congr 2
  funext i
  rw [sum_comm]
  simp only [mul_assoc]

end HD44.Six.Counts.SparseRank.Pop
