import HD44.WYRowsFirst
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

namespace RowSum
variable {r : ℂ} {a P : Fin n → ℂ} {Q : Fin n → Fin n → ℂ} {z : TrialPoly.Term p → ℂ}


theorem diagonal (r : ℂ) (a P : Fin n → ℂ) (Q : Fin n → Fin n → ℂ) :
    r*(∑ i,c4 (a i) (P i) (Q i i)) - (∑ i,c22 (a i) (P i) (Q i i)) =
      (∑ i,(r-3)*a i^4/24) +
      (∑ i,(r-1)*a i^2*P i/2) +
      (∑ i,(r-1)*Q i i) +
      (1/2)*(∑ i,(r-1)*P i*P i) := by
  simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold c4 c22
  ring

theorem cross (a P : Fin n → ℂ) (Q : Fin n → Fin n → ℂ) :
    (1/2:ℂ)*(∑ i,∑ j,c33 (a i) (a j) (P i) (P j) (Q i j+Q j i)) =
      (∑ i,a i^3/6)^2/2 + (∑ i,a i^3/6)*(∑ i,a i*P i) +
      (∑ i,∑ j,a i*a j*Q i j) + (1/2)*(∑ i,a i*P i)^2 := by
  let b i := a i^3/6 + a i*P i
  have pair : (∑ i,∑ j,b i*b j) = (∑ i,b i)^2 := by
    simp only [←mul_sum,←sum_mul,pow_two]
  have sym : (∑ i,∑ j,a i*a j*Q j i) = (∑ i,∑ j,a i*a j*Q i j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have g (i j : Fin n) : c33 (a i) (a j) (P i) (P j) (Q i j+Q j i) =
      b i*b j + (a i*a j*Q i j + a i*a j*Q j i) := by unfold c33 b;ring
  simp only [g,sum_add_distrib,pair,sym]
  unfold b
  rw [sum_add_distrib]
  ring

theorem assemble (r : ℂ) (a P : Fin n → ℂ) (Q : Fin n → Fin n → ℂ) :
    1 + symbol0 r a +
      ((∑ i,(r-1)*a i^2*P i/2)+(∑ i,a i^3/6)*(∑ i,a i*P i)) +
      ((∑ i,(r-1)*Q i i)+(∑ i,∑ j,a i*a j*Q i j)) +
      (1/2)*((∑ i,(r-1)*P i*P i)+(∑ i,a i*P i)^2) - 1 =
    r*(∑ i,c4 (a i) (P i) (Q i i)) +
      (1/2)*(∑ i,∑ j,c33 (a i) (a j) (P i) (P j) (Q i j+Q j i)) -
      ∑ i,c22 (a i) (P i) (Q i i) := by
  rw [symbol0,cross]
  conv_rhs => rw [add_comm,add_sub_assoc,diagonal]
  ring

end RowSum
end HD44.Six.Counts.SparseRank.Tiles
