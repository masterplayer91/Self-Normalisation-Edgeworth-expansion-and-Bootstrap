import HD44.WXPolynomialSlots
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

namespace WavePoly
variable {r : ℂ} {a : Fin n → ℂ} {z : TrialPoly.Term p → ℂ}


theorem sum_one :
    ∑ f,word Y r a z 1 f =
      (∑ b : Fin 1 → Coord p,z (.inl b)*symbol1 r a (quadMark Y (b 0))) +
      (∑ b : Fin 2 → Coord p,z (.inr (.inl b))*symbol2 r a
        (quadMark Y (b 0)) (quadMark Y (b 1))) := by
  have e : ∑ f,word Y r a z 1 f =
      ∑ b : TrialPoly.Term p,word Y r a z 1 (fun _ => b) := by
    symm
    exact (Equiv.funUnique (Fin 1) _).symm.sum_comp (word Y r a z 1)
  have g (b : Fin 3 → Coord p) : word Y r a z 1 (fun _ => .inr (.inr b)) = 0 :=
    long_zero _ (by rw [slots_one];exact le_rfl)
  rw [e,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [word_one,word_two,g,sum_const_zero,add_zero]

theorem two_zero_left (b : (Fin 2 → Coord p) ⊕ (Fin 3 → Coord p)) (c : TrialPoly.Term p) :
    word Y r a z 2 ![.inr b,c] = 0 := by
  apply long_zero
  rw [slots_two]
  have g := faceDegree_pos c
  have h : 2 ≤ faceDegree (Sum.inr b) := by cases b <;> norm_num [faceDegree]
  exact add_le_add h g

theorem two_zero_right (b : TrialPoly.Term p) (c : (Fin 2 → Coord p) ⊕ (Fin 3 → Coord p)) :
    word Y r a z 2 ![b,.inr c] = 0 := by
  apply long_zero
  rw [slots_two]
  have g := faceDegree_pos b
  have h : 2 ≤ faceDegree (Sum.inr c) := by cases c <;> norm_num [faceDegree]
  exact add_le_add g h

theorem sum_two :
    ∑ f,word Y r a z 2 f =
      ∑ b : Fin 1 → Coord p,∑ c : Fin 1 → Coord p,
        z (.inl b)*z (.inl c)*symbol2 r a (quadMark Y (b 0)) (quadMark Y (c 0)) := by
  have e : ∑ f,word Y r a z 2 f =
      ∑ b : TrialPoly.Term p,∑ c : TrialPoly.Term p,word Y r a z 2 ![b,c] := by
    have h := (finTwoArrowEquiv (TrialPoly.Term p)).symm.sum_comp (word Y r a z 2)
    rw [Fintype.sum_prod_type] at h
    exact h.symm
  rw [e,Fintype.sum_sum_type]
  simp only [two_zero_left,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_sum_type]
  simp only [word_pair,two_zero_right,sum_const_zero,add_zero]

theorem total :
    (∑ l ∈ range 4,(∑ f,word Y r a z l f)/(l.factorial:ℂ)) =
      1 + symbol0 r a +
      (∑ b : Fin 1 → Coord p,z (.inl b)*symbol1 r a (quadMark Y (b 0))) +
      (∑ b : Fin 2 → Coord p,z (.inr (.inl b))*symbol2 r a
        (quadMark Y (b 0)) (quadMark Y (b 1))) +
      (1/2)*(∑ b : Fin 1 → Coord p,∑ c : Fin 1 → Coord p,
        z (.inl b)*z (.inl c)*symbol2 r a (quadMark Y (b 0)) (quadMark Y (c 0))) := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  simp only [range_zero,sum_empty,empty_word,sum_one,sum_two,word_three,sum_const_zero]
  norm_num [Nat.factorial]
  ring

end WavePoly
end HD44.Six.Counts.SparseRank.Tiles
