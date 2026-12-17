import HD44.XCMData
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

theorem sigma_quad (n : ℕ) [NeZero n] (fac : Factor P F) (ht : On θ I) (s : Vec p)
    (v : I → ℝ) :
    (∑ l, amp I s θ v (rowsOf F l)^2) / 2 =
      (n:ℂ)*quadSigma P n (numCoeff n I s θ v) := by
  let a := numCoeff n I s θ v
  have d : (√(Dsize n p) : ℂ)^2 = (n:ℂ)*(mu n p : ℂ)^2 := by
    exact_mod_cast (sq_sqrt (zero_le_one.trans (size_lb (n:=n) (p:=p)))).trans mu_sq.symm
  have h (l : Fin p) : amp I s θ v (rowsOf F l)^2 =
      (n:ℂ)*(mu n p : ℂ)^2 * (∑ i,∑ j, a i*a j*((rowsOf F l i:ℂ)*rowsOf F l j)) := by
    rw [amp_coord n ht,mul_pow,d]
    congr 1
    rw [sq,sum_mul]
    apply sum_congr rfl;intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold a;ring
  have e : (∑ l,∑ i,∑ j, a i*a j*((rowsOf F l i:ℂ)*rowsOf F l j)) =
      ∑ i,∑ j, a i*a j*(correl P i j:ℂ) := by
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    rw [←mul_sum,←fac i j,Complex.ofReal_sum]
    simp only [rowsOf,Complex.ofReal_mul]
  simp_rw [h]
  rw [←mul_sum,e,quadSigma]
  unfold a
  ring

theorem sigma_y (n : ℕ) [NeZero n] (fac : Factor P F) (i : Coord p) :
    (∑ l, (shiftArr n (rowsOf F l) i:ℂ)) = (n:ℂ) * rowSigma P n i := by
  simp only [rowSigma,pureSigma,covar,shiftArr,rowsOf,Complex.ofReal_mul,←mul_sum,←fac i.1 i.2,
    Complex.ofReal_sum]
  rw [←mu_sq,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,mul_assoc]

theorem sigma_first (n : ℕ) [NeZero n] (fac : Factor P F) (q a : ℝ) (I : Finset (Fin p))
    (θ : Vec p) (v : I → ℝ) :
    (∑ l, shiftP n F q a I θ v (rowsOf F l)) =
      (n:ℂ)*contract1 (baseOne n F q a θ (extendI I v)) (rowSigma P n) := by
  simp only [shiftP_decomp,contract1]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro i _
  rw [←mul_sum,sigma_y n fac,mul_left_comm]

theorem sigma_second (n : ℕ) [NeZero n] (fac : Factor P F) (q a : ℝ) (I : Finset (Fin p))
    (θ : Vec p) (v : I → ℝ) :
    (∑ l, ∑ m, shiftQ n F q a I θ v (rowsOf F l) (rowsOf F m)) =
      (n:ℂ)^2*contract2 (baseTwo n F q a θ (extendI I v)) (rowSigma P n) (rowSigma P n) := by
  simp only [shiftQ_decomp,contract2]
  conv_lhs =>
    arg 2;ext l;rw [sum_comm];arg 2;ext i;rw [sum_comm]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl;intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl;intro j _
  simp only [←mul_sum,sigma_y n fac]
  rw [←sum_mul,sigma_y n fac]
  ring

end HD44.Six.Counts.SparseRank.Pop
