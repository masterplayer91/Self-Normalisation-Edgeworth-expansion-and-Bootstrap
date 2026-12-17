import HD44.WXRowMoment
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
theorem fitted_row_h2 (hv : ν = W₁ ∨ ν = W₂) (a v : ℂ) :
    h2 (a2 (ν:Measure ℝ) (fittedX a) (fittedY v)) (a4 (ν:Measure ℝ) (fittedX a) (fittedY v) 0 0) =
      ((Wild45.raw ν 4:ℂ)-3)*a^4/24 + ((Wild45.raw ν 4:ℂ)-1)*(a^2*v/2+v^2/2) := by
  obtain ⟨h,_,e⟩ := fitted_row_coeff hv a v
  rw [h,e,h2]
  ring

/-- The even multiplier expansion with the quadratic log correction and
the square of the third-order term both retained. -/
theorem fitted_even_array (hv : ν = W₁ ∨ ν = W₂) (a v : Fin n → ℂ) :
    evenJet
      (fun i => a2 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i)))
      (fun i => a3 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i)) 0)
      (fun i => a4 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i)) 0 0) =
      fittedCumulant (Wild45.raw ν 4) a v := by
  unfold evenJet k2 fittedCumulant
  simp_rw [fitted_row_h2 hv,fun i => (fitted_row_coeff hv (a i) (v i)).1,
    fun i => (fitted_row_coeff hv (a i) (v i)).2.1]

theorem fitted_pair_cancel (hv : ν = W₁ ∨ ν = W₂) (a v D : Fin n → ℂ) :
    let A := fun i => a2 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i))
    let B := fun i => a3 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i)) 0
    let C := fun i => a4 (ν:Measure ℝ) (fittedX (a i)) (fittedY (v i)) 0 0
    (approx A B C D + approx A (-B) C (-D))/2 = fittedCumulant (Wild45.raw ν 4) a v := by
  intro A B C
  exact (pair_cancel A B C D).trans (fitted_even_array hv a v)

end HD44.Six.Counts.SparseRank.Tiles
