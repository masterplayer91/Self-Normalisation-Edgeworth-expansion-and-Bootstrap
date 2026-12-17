import HD44.XCMCoord
import HD44.XGRadial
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

def numCoeff (n : ℕ) (I : Finset (Fin p)) (s θ : Vec p) (v : I → ℝ) :=
  numArg n (signDir s θ) (signDir s (extendI I v))
def rowY (n : ℕ) (i : Coord p) (x : Vec p) := pureY n (covar i) x
def rowSigma (P : RowLaw p) (n : ℕ) (i : Coord p) := pureSigma P n (covar i)

theorem amp_coord (n : ℕ) [NeZero n] (ht : On θ I) (s : Vec p) (v : I → ℝ) (z : Vec p) :
    amp I s θ v z = (√(Dsize n p) : ℂ) * ∑ j,numCoeff n I s θ v j * (z j : ℂ) := by
  have dp := sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have ne : (√(Dsize n p) : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have hz (j : Fin p) (hj : j ∉ I) : numCoeff n I s θ v j * (z j : ℂ) = 0 := by
    simp [numCoeff,numArg,signDir,Uniform.Cubic.pair,extendI,hj,ht j hj]
  rw [restrictComplex _ _ hz,mul_sum]
  apply sum_congr rfl; intro j _
  simp only [numCoeff,numArg,signDir,extendI,dif_pos j.property,Uniform.Cubic.pair,
    Complex.ofReal_mul]
  field_simp
  ring

theorem amp_pop (n : ℕ) [NeZero n] (ht : On θ I) (s : Vec p) (v : I → ℝ) (z : Vec p) :
    amp I s θ v (popDirection n z) = raw n (numCoeff n I s θ v) z := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ne : (√(n:ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr np).ne'
  have eq : √(Dsize n p) = √(n:ℝ) * mu n p := by
    rw [←mu_sq,sqrt_mul np.le,sqrt_sq mu_pos.le]
  rw [amp_coord n ht,eq,mul_sum,raw]
  apply sum_congr rfl;intro i _
  simp only [comp,popDirection,Complex.ofReal_div,Complex.ofReal_mul]
  field_simp
  ring

theorem shift_pop (n : ℕ) [NeZero n] (z : Vec p) (i : Coord p) :
    (shiftArr n (popDirection n z) i : ℂ) = rowY n i z := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  simp only [rowY,pureY,covar,isCov,if_true,rawSlot,comp,shiftArr,popDirection]
  congr 1
  rw [←mu_sq,div_mul_div_comm,Real.mul_self_sqrt np.le]
  field_simp
  ring

theorem rowY_bdd (n : ℕ) [NeZero n] (i : Coord p) : Bdd (rowY n i) := by
  change Bdd (fun x => rowY n i x)
  simp only [rowY,pureY,covar,isCov,if_true]
  refine ⟨Complex.measurable_ofReal.comp (rawSlot_meas n _),_,pow_nonneg (cap_pos n p).le (degree (covar i)),?_⟩
  intro x
  simpa only [Complex.norm_real,Real.norm_eq_abs] using rawSlot_cap n (covar i) x

theorem amp_bdd (n : ℕ) [NeZero n] (α : Fin p → ℂ) : Bdd (raw n α) := by
  apply Bdd.sum
  intro j
  apply (Bdd.const (α j)).mul
  refine ⟨Complex.measurable_ofReal.comp (comp_meas n j),_,(cap_pos n p).le,?_⟩
  intro x
  simpa only [Complex.norm_real,Real.norm_eq_abs] using comp_cap n j x

end HD44.Six.Counts.SparseRank.Pop
