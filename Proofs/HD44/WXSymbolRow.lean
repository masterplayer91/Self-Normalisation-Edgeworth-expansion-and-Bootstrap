import HD44.WXSymbol
import HD44.WXRow
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}


/-- Derivatives in the covariance variables after removing the Gaussian
factor. Two distinct marks are kept in their original list order. -/
def symbolValue (r : ℂ) (a : Fin n → ℂ) : List (Fin n → ℂ) → ℂ
  | [] => 1 + symbol0 r a
  | [v] => symbol1 r a v
  | [v,w] => symbol2 r a v w
  | _ => 0

theorem fittedCumulant_differentiable (r : ℂ) (a : Fin n → ℂ) :
    Differentiable ℂ (fittedCumulant r a) := by
  unfold fittedCumulant
  fun_prop

theorem fittedCumulant_higher (r : ℂ) (a : Fin n → ℂ) (vs : List (Fin n → ℂ))
    (hl : 3 ≤ vs.length) :
    vs.foldr symbolD (fittedCumulant r a) = 0 := by
  induction vs with
  | nil => simp at hl
  | cons x vs ih =>
    by_cases k : 3 ≤ vs.length
    · rw [List.foldr_cons,ih k]
      funext b
      simp [symbolD]
    · match vs with
      | [] => simp at hl
      | [_] => simp at hl
      | [w,v] => exact funext (fittedCumulant_DDD r a v w x)
      | _ :: _ :: _ :: _ => simp at k

theorem fittedCumulant_fold (r : ℂ) (a : Fin n → ℂ) (vs : List (Fin n → ℂ)) :
    vs.foldr symbolD (fittedCumulant r a) 0 =
      Complex.exp (∑ i,a i^2/2) * symbolValue r a vs := by
  match vs with
  | [] => exact fittedCumulant_zero r a
  | [v] => exact fittedCumulant_first r a v
  | [v,w] =>
    rw [List.foldr_cons,List.foldr_cons,List.foldr_nil,fittedCumulant_second,symbol2_symm]
    rfl
  | v :: w :: x :: ys =>
    rw [fittedCumulant_higher r a _ (by simp)]
    simp [symbolValue]

/-- The derivatives of the original symmetrized multiplier array coincide
with the degree-two polynomial, for every list of noise directions. -/
theorem fitted_even_fold (hv : ν = W₁ ∨ ν = W₂) (a : Fin n → ℂ)
    (vs : List (Fin n → ℂ)) :
    vs.foldr symbolD (fun v => evenJet
      (fun i => a2 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i)))
      (fun i => a3 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i)) 0)
      (fun i => a4 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i)) 0 0)) 0 =
      Complex.exp (∑ i,a i^2/2) * symbolValue (Wild45.raw ν 4) a vs := by
  simp_rw [fitted_even_array hv]
  exact fittedCumulant_fold _ _ _

end HD44.Six.Counts.SparseRank.Tiles
