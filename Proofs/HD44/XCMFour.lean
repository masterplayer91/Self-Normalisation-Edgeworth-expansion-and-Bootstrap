import HD44.XCMAlgebra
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

variable {X : Ω → ℂ} {Y : ι → Ω → ℂ} {g : ι → ℂ} {h : ι → ι → ℂ}

def push1 (g : ι → ℂ) (Y : ι → Ω → ℂ) (x : Ω) :=
  contract1 g (fun i => Y i x)

def push2 (h : ι → ι → ℂ) (Y : ι → Ω → ℂ) (x y : Ω) :=
  contract2 h (fun i => Y i x) (fun i => Y i y)

theorem pow_bdd_model (b : Bdd X) (m : ℕ) : Bdd (fun x => X x ^ m) := by
  induction m with
  | zero => simpa using (Bdd.const (Ω:=Ω) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul b

theorem div_bdd_model (b : Bdd X) (c : ℂ) : Bdd (fun x => X x / c) := by
  simpa only [div_eq_mul_inv] using b.mul (Bdd.const c⁻¹)

theorem push1_bdd (g : ι → ℂ) (b : ∀ i, Bdd (Y i)) : Bdd (push1 g Y) :=
  Bdd.sum (fun i => (Bdd.const (g i)).mul (b i)) univ

theorem push2_bdd (h : ι → ι → ℂ) (b : ∀ i, Bdd (Y i)) :
    Bdd (fun x => push2 h Y x x) :=
  Bdd.sum (fun i => Bdd.sum (fun j => (Bdd.const (h i j)).mul ((b i).mul (b j))) univ) univ

theorem mean_four (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bx : Bdd X) (by' : ∀ i, Bdd (Y i)) (g : ι → ℂ) (h : ι → ι → ℂ) :
    (∫ x,c4 (X x) (push1 g Y x) (push2 h Y x x) ∂μ) =
      expect μ (fun x => X x^4/24) +
      contract1 g (fun i => expect μ (fun x => X x^2 * Y i x / 2)) +
      bil g h (fun i j => expect μ (fun x => Y i x * Y j x)) := by
  have b := push1_bdd g by'
  have z := ((div_bdd_model (pow_bdd_model bx 4) 24).add
    ((div_bdd_model (pow_bdd_model bx 2) 2).mul b)).add (push2_bdd h by')
  have d := z.add (div_bdd_model (pow_bdd_model b 2) 2)
  have e (x : Ω) : c4 (X x) (push1 g Y x) (push2 h Y x x) =
      X x^4/24 + contract1 g (fun i => X x^2*Y i x/2) +
        bil g h (fun i j => Y i x * Y j x) := by
    rw [c4,bil_diag,add_comm (_^2/2) (contract2 ..)]
    have t : contract1 g (fun i => X x^2*Y i x/2) = X x^2/2 * push1 g Y x := by
      rw [push1,contract1,contract1,mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    rw [t,push1,push2]
    ring
  rw [←expect_eq (f:=fun x => c4 (X x) (push1 g Y x) (push2 h Y x x)) (d.int μ)]
  simp only [e,E_add,contract1,bil,E_sum,E_mul]

end HD44.Six.Counts.SparseRank.Pop
