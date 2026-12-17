import HD44.XEven
import HD44.XDef
import HD44.XCBounds
import HD44.XRSigma
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
open Uniform.Cubic (On selectSigns select_abs signDir extendI len pair)
open TrialPoly (Coord Arr entryD innerBall ball_meas)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {n p m k l : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C H G B Z E J : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {X : Rows n p} {s θ d z : Vec p} {x v : I → ℝ}
variable {ι : Type} [Fintype ι]


open TrialPoly (covar)
def numArg (n : ℕ) (θ d : Vec p) (i : Fin p) :=
  Uniform.Cubic.pair (θ i) (d i) / (√(Dsize n p) : ℂ)
def baseOne (n : ℕ) (F : Mat p) (q a : ℝ) (θ d : Vec p) (i : Coord p) :=
  -(∑ j,Uniform.Cubic.pair (θ j) (d j) * (entryD (chart n F q a j) 0 1 ![i] : ℂ))
def baseTwo (n : ℕ) (F : Mat p) (q a : ℝ) (θ d : Vec p) (i l : Coord p) :=
  -(∑ j,Uniform.Cubic.pair (θ j) (d j) * (entryD (chart n F q a j) 0 2 ![i,l] : ℂ))/2

section
variable {Ω : Type} [MeasurableSpace Ω]
def modelZero (n : ℕ) (μ : Measure Ω) (X : Ω → ℂ) (A : ℂ) :=
  1 + (n:ℂ)*(expect μ (fun x => X x^4/24) - A^2/2) +
    ((n:ℂ)*expect μ (fun x => X x^3/6))^2/2
def modelOne (n : ℕ) (μ : Measure Ω) (X : Ω → ℂ) (A : ℂ) (Y : Ω → ℂ) (σ : ℂ) :=
  (n:ℂ)*(expect μ (fun x => X x^2 * Y x/2) - A*σ) +
   (n:ℂ)^2 * expect μ (fun x => X x^3/6) * expect μ (fun x => X x*Y x)
def modelTwo (n : ℕ) (μ : Measure Ω) (X Y Y' : Ω → ℂ) (σ σ' : ℂ) :=
  (n:ℂ)/2*(expect μ (fun x => Y x*Y' x) - σ*σ') +
   (n:ℂ)^2/2 * (expect μ (fun x => X x*Y x) * expect μ (fun x => X x*Y' x))
end
def pureY (n : ℕ) (s : Slot p) (x : Vec p) : ℂ :=
  if isCov s then (rawSlot n s x:ℂ) else 0
def pureSigma (P : RowLaw p) (n : ℕ) : Slot p → ℂ
  | .cov i j => (mu n p : ℂ)^2 * (correl P i j:ℂ)
  | _ => 0
def row0 (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) :=
  modelZero n (P:Measure (Vec p)) (raw n α) (quadSigma P n α)
def row1 (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (s : Slot p) :=
  modelOne n (P:Measure (Vec p)) (raw n α) (quadSigma P n α) (pureY n s) (pureSigma P n s)
def row2 (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (s l : Slot p) :=
  modelTwo n (P:Measure (Vec p)) (raw n α) (pureY n s) (pureY n l) (pureSigma P n s) (pureSigma P n l)
def contraction {δ : Type} [Fintype δ] (c : ℂ) (L : δ → ℂ) (Q : δ → δ → ℂ)
    (g : δ → ℂ) (h : δ → δ → ℂ) :=
  c + (∑ i, g i*L i) + (∑ i, ∑ j, g i*g j*Q i j) +
    ∑ i, ∑ j, h i j * (Q i j + Q j i)
def baseModel (P : RowLaw p) (n : ℕ) (F : Mat p) (q a : ℝ) (θ d : Vec p) (α : Fin p → ℂ) :=
  contraction (row0 P n α) (fun i => row1 P n α (covar i))
    (fun i j => row2 P n α (covar i) (covar j)) (baseOne n F q a θ d) (baseTwo n F q a θ d)

end HD44.Six.Counts.SparseRank.Pop
