import HD44.WYRowsDef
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


theorem one (Y : Rows n p) (r : ℂ) (a : Fin n → ℂ) (z : TrialPoly.Term p → ℂ) :
    ∑ b : Fin 1 → Coord p,z (.inl b)*symbol1 r a (quadMark Y (b 0)) =
      (∑ i,(r-1)*a i^2*scatter1 Y z i/2) +
      (∑ i,a i^3/6)*(∑ i,a i*scatter1 Y z i) := by
  unfold symbol1 scatter1
  simp only [mul_add,sum_add_distrib]
  apply congrArg₂ (·+·)
  · simp only [mul_sum,sum_div]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  · simp_rw [mul_left_comm (z (.inl _)) (∑ i,a i^3/6)]
    rw [←mul_sum]
    apply congrArg (fun b => (∑ i,a i^3/6)*b)
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring

theorem two (Y : Rows n p) (r : ℂ) (a : Fin n → ℂ) (z : TrialPoly.Term p → ℂ) :
    ∑ b : Fin 2 → Coord p,z (.inr (.inl b))*symbol2 r a (quadMark Y (b 0)) (quadMark Y (b 1)) =
      (∑ i,(r-1)*scatter2 Y z i i) +
      (∑ i,∑ j,a i*a j*scatter2 Y z i j) := by
  unfold symbol2 scatter2
  simp only [mul_add,sum_add_distrib]
  apply congrArg₂ (·+·)
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  · simp only [sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring

theorem pair_first (Y : Rows n p) (r : ℂ) (a w : Fin n → ℂ) (z : TrialPoly.Term p → ℂ) :
    ∑ b : Fin 1 → Coord p,z (.inl b)*symbol2 r a (quadMark Y (b 0)) w =
      symbol2 r a (scatter1 Y z) w := by
  unfold symbol2 scatter1
  simp only [mul_add,sum_add_distrib]
  apply congrArg₂ (·+·)
  · simp only [mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  · simp_rw [←mul_assoc,←sum_mul]
    apply congrArg (fun c => c*(∑ i,a i*w i))
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring

theorem pair (Y : Rows n p) (r : ℂ) (a : Fin n → ℂ) (z : TrialPoly.Term p → ℂ) :
    ∑ b : Fin 1 → Coord p,∑ c : Fin 1 → Coord p,
        z (.inl b)*z (.inl c)*symbol2 r a (quadMark Y (b 0)) (quadMark Y (c 0)) =
      (∑ i,(r-1)*scatter1 Y z i*scatter1 Y z i) +
      (∑ i,a i*scatter1 Y z i)^2 := by
  have e (b : Fin 1 → Coord p) :
      (∑ c : Fin 1 → Coord p,
        z (.inl b)*z (.inl c)*symbol2 r a (quadMark Y (b 0)) (quadMark Y (c 0))) =
      z (.inl b)*symbol2 r a (quadMark Y (b 0)) (scatter1 Y z) := by
    simp_rw [mul_assoc,symbol2_symm _ _ (quadMark Y (b 0)),←mul_sum,pair_first]
  simp_rw [e,pair_first]
  rw [symbol2,pow_two]

end RowSum
end HD44.Six.Counts.SparseRank.Tiles
