import HD44.WXPolynomial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}


def scatter1 (Y : Rows n p) (z : TrialPoly.Term p → ℂ) (i : Fin n) :=
  ∑ f : Fin 1 → Coord p, z (.inl f) * quadMark Y (f 0) i

def scatter2 (Y : Rows n p) (z : TrialPoly.Term p → ℂ) (i j : Fin n) :=
  ∑ f : Fin 2 → Coord p, z (.inr (.inl f)) * quadMark Y (f 0) i * quadMark Y (f 1) j

def c4 (a p q : ℂ) := a^4/24 + a^2/2*p + q + p^2/2
def c33 (a b p t q : ℂ) := (a^3/6+a*p)*(b^3/6+b*t)+a*b*q
def c22 (a p q : ℂ) := (a^2/2+p)^2/2 + q

end HD44.Six.Counts.SparseRank.Tiles
