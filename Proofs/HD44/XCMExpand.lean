import HD44.XCMPair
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

theorem model_expand (n : ℕ) [NeZero n] (P : RowLaw p) (F : Mat p) (q a : ℝ)
    (θ d : Vec p) (α : Fin p → ℂ) :
    let μ := (P:Measure (Vec p))
    let g := baseOne n F q a θ d
    let h := baseTwo n F q a θ d
    let X := raw n α
    let Y := rowY (p:=p) n
    let σ := rowSigma P n
    baseModel P n F q a θ d α = 1 +
      ((n:ℂ) * (∫ x,c4 (X x) (push1 g Y x) (push2 h Y x x) ∂μ) +
      (n:ℂ)^2/2 *
      (∫ z : Vec p × Vec p,c33 (X z.1) (X z.2) (push1 g Y z.1) (push1 g Y z.2)
        (push2 h Y z.1 z.2 + push2 h Y z.2 z.1) ∂μ.prod μ) -
      (n:ℂ)*((quadSigma P n α + contract1 g σ)^2/2 + contract2 h σ σ)) := by
  intro μ g h X Y σ
  let r := fun i j => expect μ (fun x => Y i x * Y j x)
  have symm (i j : Coord p) : r i j = r j i := by
    unfold r
    simp only [mul_comm (Y i _)]
  rw [mean_four μ (amp_bdd n α) (rowY_bdd n) g h,mean_pair μ (amp_bdd n α) (rowY_bdd n) g h]
  exact model_distrib g (fun i => expect μ (fun x => X x * Y i x))
    (fun i => expect μ (fun x => X x ^ 2 * Y i x / 2)) σ h r (n:ℂ) (quadSigma P n α)
    (expect μ (fun x => X x ^ 3 / 6)) (expect μ (fun x => X x ^ 4 / 24)) symm

end HD44.Six.Counts.SparseRank.Pop
