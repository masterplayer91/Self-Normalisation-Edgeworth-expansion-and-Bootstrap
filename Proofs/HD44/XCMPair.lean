import HD44.XCMFour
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

variable {X : Ω → ℂ} {Y : ι → Ω → ℂ}

def mix3 (g : ι → ℂ) (X : Ω → ℂ) (Y : ι → Ω → ℂ) (x : Ω) :=
  X x^3/6 + X x * push1 g Y x

theorem mean_mix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ι → ℂ) (X : Ω → ℂ) (Y : ι → Ω → ℂ) :
    expect μ (mix3 g X Y) = expect μ (fun x => X x^3/6) +
      contract1 g (fun i => expect μ (fun x => X x * Y i x)) := by
  have e : mix3 g X Y = fun x => X x^3/6 + ∑ i, g i*(X x*Y i x) := by
    funext x
    rw [mix3,push1,contract1,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => by ring)
  simp only [e,E_add,E_sum,E_mul,contract1]

theorem expect_pair (μ : Measure Ω) [IsProbabilityMeasure μ] {X Z : Ω → ℂ}
    (bx : Bdd X) (bz : Bdd Z) :
    expect (μ.prod μ) (fun z => X z.1 * Z z.2) = expect μ X * expect μ Z := by
  rw [expect_eq ((bx.int μ).mul_prod (bz.int μ)),integral_prod_mul,
    expect_eq (bx.int μ),expect_eq (bz.int μ)]

theorem mean_pair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bx : Bdd X) (by' : ∀ i, Bdd (Y i)) (g : ι → ℂ) (h : ι → ι → ℂ) :
    (∫ z : Ω × Ω,c33 (X z.1) (X z.2) (push1 g Y z.1) (push1 g Y z.2)
      (push2 h Y z.1 z.2 + push2 h Y z.2 z.1) ∂μ.prod μ) =
      (expect μ (fun x => X x^3/6) + contract1 g (fun i => expect μ (fun x => X x * Y i x)))^2 +
      2 * contract2 h (fun i => expect μ (fun x => X x * Y i x))
        (fun i => expect μ (fun x => X x * Y i x)) := by
  let Z := fun i x => X x * Y i x
  have bz (i : ι) : Bdd (Z i) := bx.mul (by' i)
  have bm : Bdd (mix3 g X Y) := (div_bdd_model (pow_bdd_model bx 3) 6).add
    (bx.mul (push1_bdd g by'))
  let L := fun (z : Ω × Ω) =>
    mix3 g X Y z.1 * mix3 g X Y z.2 +
      ∑ i, ∑ j,h i j*(Z i z.1 * Z j z.2 + Z j z.1 * Z i z.2)
  have eq (x y : Ω) : c33 (X x) (X y) (push1 g Y x) (push1 g Y y)
      (push2 h Y x y + push2 h Y y x) = L (x,y) := by
    simp only [L,mix3,c33,push2,contract2,←sum_add_distrib,mul_sum]
    congr 1
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    unfold Z
    ring
  have bl : Bdd L := by
    refine ((bm.comp measurable_fst).mul (bm.comp measurable_snd)).add ?_
    refine Bdd.sum (fun i => Bdd.sum (fun j => (Bdd.const (h i j)).mul ?_) univ) univ
    exact (((bz i).comp measurable_fst).mul ((bz j).comp measurable_snd)).add
      (((bz j).comp measurable_fst).mul ((bz i).comp measurable_snd))
  simp_rw [eq]
  rw [←expect_eq (bl.int (μ.prod μ))]
  simp only [L,E_add,E_sum,E_mul,expect_pair μ bm bm,expect_pair μ (bz _) (bz _),
    mean_mix,contract2,mul_sum]
  rw [sq]
  congr 1
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  unfold Z
  ring

end HD44.Six.Counts.SparseRank.Pop
