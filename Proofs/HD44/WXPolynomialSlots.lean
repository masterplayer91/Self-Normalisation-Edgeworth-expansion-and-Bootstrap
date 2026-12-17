import HD44.WXPolynomialPerm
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


def word (Y : Rows n p) (r : ℂ) (a : Fin n → ℂ) (z : TrialPoly.Term p → ℂ)
    (k : ℕ) (f : Fin k → TrialPoly.Term p) :=
  contractedWord z (fun _ w => symbolValue r a (markList Y (MarkLF.place faceLabels w))) k f

theorem long_zero (f : Fin k → TrialPoly.Term p)
    (hf : 3 ≤ Fintype.card (MarkLF.wordSlots faceDegree f)) :
    word Y r a z k f = 0 := by
  have h : 3 ≤ (markList Y (MarkLF.place faceLabels f)).length := by
    simpa only [markList,List.length_ofFn] using hf
  unfold word contractedWord
  simp only [zero_long h,mul_zero,ite_self]

theorem empty_word (Y : Rows n p) (r : ℂ) (a : Fin n → ℂ) (z : TrialPoly.Term p → ℂ) :
    ∑ f,word Y r a z 0 f = 1 + symbol0 r a := by
  rw [Fintype.sum_unique]
  have e (f : Fin 0 → TrialPoly.Term p) :
      Fintype.card (MarkLF.wordSlots faceDegree f) = 0 := by
    simp [MarkLF.wordSlots,Fintype.card_sigma]
  have q (f : Fin 0 → TrialPoly.Term p) : markList Y (MarkLF.place faceLabels f) = [] := by
    rw [←List.length_eq_zero_iff,markList,List.length_ofFn,e]
  simp [word,contractedWord,e,q,symbolValue]

theorem word_one (b : Fin 1 → Coord p) :
    word Y r a z 1 (fun _ => .inl b) =
      z (.inl b) * symbol1 r a (quadMark Y (b 0)) := by
  rw [word,contractedWord,slots_one,if_pos (by norm_num [faceDegree]),Fintype.prod_unique]
  dsimp only
  rw [mark_equiv _ _ (oneSlot (.inl b))]
  change z (.inl b) * symbolValue r a (List.ofFn fun i : Fin 1 => quadMark Y (b i)) = _
  rw [List.ofFn_succ,List.ofFn_zero]
  rfl

theorem word_two (b : Fin 2 → Coord p) :
    word Y r a z 1 (fun _ => .inr (.inl b)) =
      z (.inr (.inl b)) * symbol2 r a (quadMark Y (b 0)) (quadMark Y (b 1)) := by
  rw [word,contractedWord,slots_one,if_pos (by norm_num [faceDegree]),Fintype.prod_unique]
  dsimp only
  rw [mark_equiv _ _ (oneSlot (.inr (.inl b)))]
  change z (.inr (.inl b)) * symbolValue r a (List.ofFn fun i : Fin 2 => quadMark Y (b i)) = _
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem word_pair (b c : Fin 1 → Coord p) :
    word Y r a z 2 ![.inl b,.inl c] =
      z (.inl b)*z (.inl c) * symbol2 r a (quadMark Y (b 0)) (quadMark Y (c 0)) := by
  rw [word,contractedWord,slots_two,if_pos (by norm_num [faceDegree]),Fin.prod_univ_two]
  rw [mark_equiv _ _ (twoSlots b c)]
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem word_three (f : Fin 3 → TrialPoly.Term p) :
    word Y r a z 3 f = 0 :=
  long_zero _ (MarkLF.word_min faceDegree_pos f)

end WavePoly
end HD44.Six.Counts.SparseRank.Tiles
